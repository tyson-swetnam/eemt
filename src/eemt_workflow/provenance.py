# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""EEMT workflow: provenance sidecar of an output tree.

Every output directory carries ``eemt-provenance.json`` (:data:`layout.PROVENANCE`)
recording the code version, the run parameters and the sha256 of every input. A run
into a directory that already holds outputs is allowed only when the sidecar there
matches the new run exactly; otherwise it is refused, so rasters computed with
different code or parameters (for example before and after the r.sun step-unit fix,
SDR-017) are never mixed in one tree (CONTRACT-W2 "Caches and existing outputs").

The code version is the package version plus a sha256 over the package's own source
files (``eemt_core``, ``eemt_workflow`` and the task scripts), so it changes with any
code change even when the version string does not, plus the sha256 of the image's
conda lock (the GRASS, GDAL and CCTools builds), so a tree is not resumed with
another toolchain. Outside the image there is no lock and that component is
``"none"`` on every host, so two hosts with different GRASS, GDAL or CCTools builds
get the same code version; only the eemt sources tell them apart.

The rasters are computed by ``eemt-task`` wherever Makeflow runs it (a Work Queue
worker may run another image or host). So the manager passes
:func:`code_digest` of the code version it records to every task
(``eemt-task TASK --expect-code DIGEST``) and a task whose own code version differs
exits non-zero before computing anything (F-C-546): the sidecar's code version is
then the code of every task that wrote into the tree. Inside the image that includes
the toolchain; outside it, the eemt sources only (``eemt-workflow`` warns when a Work
Queue run has no lock).
"""

from __future__ import annotations

import hashlib
import json
import os
from collections.abc import Mapping
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

from eemt_workflow import __version__
from eemt_workflow.layout import JOB_LOG, PROVENANCE, WORK

__all__ = [
    "SCHEMA",
    "Provenance",
    "ProvenanceMismatch",
    "check_reuse",
    "code_digest",
    "code_version",
    "toolchain_lock",
    "read",
    "sha256_file",
    "write",
]

SCHEMA = 1
_PACKAGES = ("eemt_core", "eemt_workflow")


class ProvenanceMismatch(RuntimeError):
    """The output directory holds results of a different run."""


@dataclass(frozen=True)
class Provenance:
    """What determines the content of an output tree.

    ``parameters`` and ``inputs`` (name -> sha256) are compared on reuse; ``job_id``
    and ``status`` are informational and never compared.
    """

    workflow: str
    parameters: Mapping[str, Any]
    inputs: Mapping[str, str]
    code: Mapping[str, str] = field(default_factory=lambda: code_version())
    job_id: str | None = None
    status: str = "started"

    def key(self) -> dict[str, Any]:
        """The part that must match for an output tree to be reused."""
        return {
            "schema": SCHEMA,
            "workflow": self.workflow,
            "code": dict(self.code),
            "parameters": _plain(self.parameters),
            "inputs": dict(sorted(self.inputs.items())),
        }

    def to_json(self) -> dict[str, Any]:
        return {**self.key(), "job_id": self.job_id, "status": self.status}


def _plain(value: Any) -> Any:
    """JSON round-trip, so that tuples and lists compare equal after a reload."""
    return json.loads(json.dumps(value, sort_keys=True))


def sha256_file(path: Path, *, chunk: int = 1 << 20) -> str:
    """Hex sha256 of a file's bytes."""
    h = hashlib.sha256()
    with open(path, "rb") as fh:
        while block := fh.read(chunk):
            h.update(block)
    return h.hexdigest()


def toolchain_lock() -> Path:
    """The conda lock the workflow image was built from: GRASS, GDAL, PROJ and CCTools
    builds (``$EEMT_PREFIX/../share/eemt/conda-lock.yml``; docker/workflow/Dockerfile
    copies it there)."""
    prefix = Path(os.environ.get("EEMT_PREFIX", "/opt/eemt/env"))
    return prefix.parent / "share" / "eemt" / "conda-lock.yml"


def code_version() -> dict[str, str]:
    """Package version, a sha256 over the installed package sources and the sha256
    of the image's conda lock (``"none"`` outside the image).

    Hashes every ``*.py`` and ``*.sh`` file of ``eemt_core`` and ``eemt_workflow``
    by relative path and content, in sorted order (bytecode caches are ignored). The
    lock pins the GRASS and CCTools builds that compute the rasters, so a tree is
    not resumed in an image with another toolchain. Without the lock (a host
    install) the toolchain is not identified: ``"none"`` matches any other host's
    ``"none"``.
    """
    import eemt_core
    import eemt_workflow

    h = hashlib.sha256()
    for module in (eemt_core, eemt_workflow):
        root = Path(module.__file__).resolve().parent
        files = sorted(
            p
            for p in root.rglob("*")
            if p.suffix in (".py", ".sh") and "__pycache__" not in p.parts
        )
        for p in files:
            rel = f"{root.name}/{p.relative_to(root).as_posix()}"
            h.update(rel.encode() + b"\0")
            h.update(hashlib.sha256(p.read_bytes()).digest())
    lock = toolchain_lock()
    return {
        "version": __version__,
        "source_sha256": h.hexdigest(),
        "toolchain_lock_sha256": sha256_file(lock) if lock.is_file() else "none",
    }


def code_digest(code: Mapping[str, str]) -> str:
    """Hex sha256 of a code-version mapping (canonical JSON, keys sorted): the value
    every Makeflow task is given with ``--expect-code`` and compares with its own
    :func:`code_version`."""
    text = json.dumps(dict(code), sort_keys=True, separators=(",", ":"))
    return hashlib.sha256(text.encode()).hexdigest()


def read(out_dir: Path) -> dict[str, Any] | None:
    """The sidecar in ``out_dir`` as a dict, or ``None`` when there is none."""
    path = out_dir / PROVENANCE
    if not path.exists():
        return None
    return json.loads(path.read_text())


def write(out_dir: Path, prov: Provenance) -> Path:
    """Write the sidecar atomically (temporary file, then rename)."""
    path = out_dir / PROVENANCE
    tmp = path.with_name(f".{path.name}.{os.getpid()}.tmp")
    tmp.write_text(json.dumps(prov.to_json(), indent=1, sort_keys=True) + "\n")
    os.replace(tmp, path)
    return path


def _has_results(out_dir: Path) -> bool:
    """True when ``out_dir`` holds anything other than an empty working dir and the
    web app's job log (:data:`layout.JOB_LOG`, a regular file the web app opens
    before the workflow container starts)."""
    for entry in out_dir.iterdir():
        if entry.name == WORK and entry.is_dir() and not any(entry.iterdir()):
            continue
        if entry.name == JOB_LOG and entry.is_file() and not entry.is_symlink():
            continue
        return True
    return False


def check_reuse(out_dir: Path, prov: Provenance) -> bool:
    """Decide whether a run described by ``prov`` may use ``out_dir``.

    Returns ``False`` for a new or empty directory (a fresh run) and ``True`` when the
    directory holds a tree whose sidecar matches ``prov`` (Makeflow resumes it).
    Raises :class:`ProvenanceMismatch` when the directory holds files but no sidecar,
    or a sidecar that differs; the message names the differing fields.
    """
    if not out_dir.exists() or not _has_results(out_dir):
        return False
    old = read(out_dir)
    if old is None:
        raise ProvenanceMismatch(
            f"{out_dir} is not empty and has no {PROVENANCE}: refusing to write EEMT "
            "outputs next to files of unknown origin; use a new output directory"
        )
    new = prov.key()
    differing = sorted(k for k in new if old.get(k) != new[k])
    if differing:
        details = "; ".join(
            f"{k}: existing {json.dumps(old.get(k), sort_keys=True)} "
            f"!= requested {json.dumps(new[k], sort_keys=True)}"
            for k in differing
        )
        raise ProvenanceMismatch(
            f"{out_dir} holds results of a different run ({details}); refusing to "
            "mix them; use a new output directory"
        )
    return True
