# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""Tier-3 tests: run inside the built workflow image, against the installed package.

Run them in the image with the repository mounted read-only and nothing on
PYTHONPATH, for example::

    docker run --rm --network none --user "$(id -u):$(id -g)" -e HOME=/tmp \
      -v "$PWD:/repo:ro" -w /repo eemt-work/c-pipeline-eemt:3.0.0 \
      python -m pytest -p no:cacheprovider -m container tests/integration

The ``installed`` check refuses to run when ``eemt_workflow`` is imported from the
checkout instead of from the image, and when the installed sources differ from the
checkout's ``src/`` (the image was built from another revision).
"""

from __future__ import annotations

import hashlib
import os
import shutil
from pathlib import Path

import pytest

REPO = Path(__file__).resolve().parents[2]
DEM = REPO / "sol" / "examples" / "mcn_10m.tif"


def _in_image() -> bool:
    return shutil.which("grass") is not None and shutil.which("makeflow") is not None


def pytest_collection_modifyitems(config, items) -> None:
    if _in_image():
        return
    skip = pytest.mark.skip(reason="needs the workflow image (grass and makeflow)")
    for item in items:
        if "container" in item.keywords:
            item.add_marker(skip)


def _source_digest(root: Path) -> str:
    """The digest eemt_workflow.provenance.code_version computes, over a checkout."""
    h = hashlib.sha256()
    for name in ("eemt_core", "eemt_workflow"):
        pkg = root / name
        files = sorted(
            p
            for p in pkg.rglob("*")
            if p.suffix in (".py", ".sh") and "__pycache__" not in p.parts
        )
        for p in files:
            h.update(f"{name}/{p.relative_to(pkg).as_posix()}".encode() + b"\0")
            h.update(hashlib.sha256(p.read_bytes()).digest())
    return h.hexdigest()


@pytest.fixture(scope="session")
def installed() -> None:
    """The code under test is the image's installed package, built from this
    checkout."""
    import eemt_workflow
    from eemt_workflow.provenance import code_version

    where = Path(eemt_workflow.__file__).resolve()
    assert REPO not in where.parents, (
        f"eemt_workflow imported from the checkout ({where}); unset PYTHONPATH"
    )
    assert shutil.which("eemt-workflow") and shutil.which("eemt-task")
    if (REPO / "src").is_dir() and not os.environ.get("EEMT_SKIP_SOURCE_CHECK"):
        assert code_version()["source_sha256"] == _source_digest(REPO / "src"), (
            "the image's eemt package differs from this checkout's src/; rebuild it"
        )


@pytest.fixture(scope="session")
def dem() -> Path:
    assert DEM.is_file(), DEM
    return DEM
