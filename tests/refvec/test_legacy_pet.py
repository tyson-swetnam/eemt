# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""Characterisation of the legacy PET code against the ``pet_legacy`` reference vectors.

The vectors in ``equations/refvec/pet_legacy.json`` come from hand transcriptions of
legacy code (``EEMT.Legacy.*`` in ``lean4-verification/EEMTKernel/PetLegacy.lean``). The
fixture ``legacy/pet_legacy_outputs.json`` holds what the real code returns at the same
inputs:

* the ``r.mapcalc`` lines of ``eemt/eemt/reemt.sh`` (legacy commit 1bc6e9d), run in the
  legacy workflow image ``eemt:legacy-e7637f45c202`` (GRASS 8.3.2), which exists on one
  host only, so its outputs are committed;
* the PET statements of the three legacy Python scripts, run on 1x1 NumPy arrays.

Regenerate with ``legacy/capture_pet_legacy.py`` (its docstring gives the commands). A
transcription error in a ``Legacy.*`` kernel makes ``test_fixture_matches_vectors``
fail. ``test_python_capture_reproduces`` re-runs the Python part in process when NumPy
is present and the legacy scripts in this tree are still the characterised files, and
requires each output within the vector tolerance of the committed one.
"""

from __future__ import annotations

import importlib.util
import json
import struct
from pathlib import Path
from typing import Any

import pytest

REPO = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve().parent
FIXTURE = HERE / "legacy" / "pet_legacy_outputs.json"
VECTORS = {
    name: REPO / "equations" / "refvec" / name
    for name in ("pet.json", "pet_legacy.json")
}


def _load_tool() -> Any:
    spec = importlib.util.spec_from_file_location(
        "capture_pet_legacy", HERE / "legacy" / "capture_pet_legacy.py"
    )
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def _f(bits: str) -> float:
    return struct.unpack(">d", bytes.fromhex(bits[2:]))[0]


@pytest.fixture(scope="module")
def fixture() -> dict[str, Any]:
    return json.loads(FIXTURE.read_text())


@pytest.fixture(scope="module")
def vectors() -> dict[str, dict[str, dict[str, Any]]]:
    return {
        name: {e["lean_decl"]: e for e in json.loads(p.read_text())["equations"]}
        for name, p in VECTORS.items()
    }


def _case(entry: dict[str, Any], name: str) -> dict[str, Any]:
    return next(c for c in entry["cases"] if c["name"] == name)


def test_fixture_matches_vectors(
    fixture: dict[str, Any], vectors: dict[str, dict[str, dict[str, Any]]]
) -> None:
    """Every captured output agrees with its vector within the entry's tolerance, at
    exactly the vector's inputs."""
    assert fixture["results"], "empty fixture"
    failures = []
    for r in fixture["results"]:
        entry = vectors[r["vectors"]][r["lean_decl"]]
        case = _case(entry, r["case"])
        tol = entry["tolerance"]
        for name, got in r["outputs"].items():
            y, z = _f(got["bits"]), _f(case["out"][name]["bits"])
            if not abs(y - z) <= tol["abs"] + tol["rel"] * abs(z):
                failures.append(
                    f"{r['runner']} {r['lean_decl']}/{r['case']}: code {y!r}, "
                    f"vector {z!r}"
                )
    assert not failures, "\n".join(failures)


def test_every_legacy_vector_is_characterised(
    fixture: dict[str, Any], vectors: dict[str, dict[str, dict[str, Any]]]
) -> None:
    """Each pet_legacy case is run by at least one runner or listed as not run with a
    reason; entries whose mapping says 'not run' are documentation code."""
    seen = {(r["lean_decl"], r["case"]) for r in fixture["results"]}
    skipped = {
        (r["lean_decl"], r["case"]) for r in fixture["not_run"] if r.get("reason")
    }
    missing = []
    for decl, entry in vectors["pet_legacy.json"].items():
        if entry["code_mapping"].startswith("not run:"):
            continue
        for c in entry["cases"]:
            if (decl, c["name"]) not in seen | skipped:
                missing.append(f"{decl}/{c['name']}")
    assert not missing, f"cases with no captured output: {missing}"


def test_reemt_lines_cover_every_reemt_kernel(
    fixture: dict[str, Any], vectors: dict[str, dict[str, dict[str, Any]]]
) -> None:
    """Every Legacy.Reemt kernel has GRASS-run outputs from the legacy image."""
    grass = {
        r["lean_decl"] for r in fixture["results"] if r["runner"].startswith("grass:")
    }
    reemt = {
        d for d in vectors["pet_legacy.json"] if d.startswith("EEMT.Legacy.Reemt.")
    }
    assert reemt <= grass, sorted(reemt - grass)
    assert fixture["grass"]["image_id"].startswith("sha256:")
    assert fixture["grass"]["grass_version"].startswith("GRASS 8.3.2")


def test_code_mapping_agrees(
    fixture: dict[str, Any], vectors: dict[str, dict[str, dict[str, Any]]]
) -> None:
    """The mapping the capture tool implements is the one the vector entry (and the
    registry's lean.legacy_refvec entry) states."""
    tool = _load_tool()
    entries = vectors["pet_legacy.json"]
    assert set(tool.MAPPINGS) == set(entries)
    for decl, entry in entries.items():
        assert entry.get("code_mapping") == tool.MAPPINGS[decl], decl
        assert fixture["mappings"][decl] == tool.MAPPINGS[decl], decl


def test_python_capture_reproduces(fixture: dict[str, Any], tmp_path: Path) -> None:
    """Re-run the Python runner on the scripts in this tree and require the committed
    bits."""
    pytest.importorskip("numpy")
    tool = _load_tool()
    for path, src in fixture["python"]["sources"].items():
        f = REPO / path
        if not f.exists() or tool.sha256(f) != src["sha256"]:
            pytest.skip(f"{path} is not the characterised legacy file any more")
    out = tmp_path / "capture.json"
    out.write_text(
        json.dumps(
            {k: v for k, v in fixture.items() if k != "python"}
            | {
                "results": [
                    r
                    for r in fixture["results"]
                    if not r["runner"].startswith("python:")
                ]
            }
        )
    )
    tool.main(["python", "--out", str(out)])
    again = json.loads(out.read_text())

    def py(d: dict[str, Any]) -> list[dict[str, Any]]:
        return [r for r in d["results"] if r["runner"].startswith("python:")]

    # Same results; each output within the vector entry's tolerance of the committed
    # bits (NumPy picks SIMD kernels by CPU, so another machine may differ by a few
    # ulp).
    key = ("vectors", "lean_decl", "case", "runner")
    assert [tuple(r[k] for k in key) for r in py(again)] == [
        tuple(r[k] for k in key) for r in py(fixture)
    ]
    entries = {
        name: {e["lean_decl"]: e for e in json.loads(p.read_text())["equations"]}
        for name, p in VECTORS.items()
    }
    bad = []
    for new, old in zip(py(again), py(fixture), strict=True):
        tol = entries[old["vectors"]][old["lean_decl"]]["tolerance"]
        for name, v in old["outputs"].items():
            y, z = _f(new["outputs"][name]["bits"]), _f(v["bits"])
            if not abs(y - z) <= tol["abs"] + tol["rel"] * abs(z):
                bad.append(
                    f"{old['lean_decl']}/{old['case']}/{name}: now {y!r}, committed "
                    f"{z!r}"
                )
    assert not bad, "\n".join(bad)
