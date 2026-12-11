# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""Characterisation of the legacy Python code against the ``Legacy.*`` reference
vectors.

The ``*_legacy.json`` vectors are computed from hand transcriptions of legacy code (Lean
``Legacy.*`` kernels). These tests run the real code of ``scripts/eemt_smoke_test.py``,
``scripts/seaz_eemt_streaming.py`` and ``pinaleno/scripts/eemt_pinaleno_year.py`` at the
vectors' inputs, so a mis-transcribed legacy kernel fails here:

* ``test_fixture_matches_vectors`` compares the committed capture
  (``legacy/python_legacy_outputs.json``, written by ``legacy/python_legacy.py``) with
  the vectors. It needs no NumPy and keeps working after the legacy scripts are
  replaced.
* ``test_live_capture_reproduces`` re-runs the capture on the scripts in this tree
  (NumPy needed) and requires the committed bits; it is skipped, naming the file, once a
  script is no longer the characterised file.
* ``test_compute_eemt_month_called_whole`` imports ``eemt_smoke_test.py`` and calls the
  whole function ``compute_eemt_month`` on 1x1 arrays.
* ``test_every_python_oracle_is_accounted`` keeps the scope honest: every registry
  legacy oracle whose ``source`` cites one of the three scripts is run here, is in
  ``python_legacy.NOT_RUN`` with a reason, or belongs to the pet family
  (``test_legacy_pet.py``).

The pet family's oracles (including the GRASS ``r.mapcalc`` lines) are characterised by
``test_legacy_pet.py``.
"""

from __future__ import annotations

import importlib.util
import json
import math
import sys
from pathlib import Path
from types import ModuleType
from typing import Any

import pytest
import refvec_data as rv

HERE = Path(__file__).resolve().parent
FIXTURE = HERE / "legacy" / "python_legacy_outputs.json"


def _load(path: Path, name: str) -> ModuleType:
    spec = importlib.util.spec_from_file_location(name, path)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod  # dataclasses resolve annotations through sys.modules
    spec.loader.exec_module(mod)
    return mod


tool = _load(HERE / "legacy" / "python_legacy.py", "python_legacy")


@pytest.fixture(scope="module")
def fixture() -> dict[str, Any]:
    return json.loads(FIXTURE.read_text())


def _entry(
    legacy_entries: dict[tuple[str, str], dict[str, Any]], vectors: str, decl: str
) -> dict[str, Any]:
    return legacy_entries[(vectors, decl)]


def test_fixture_matches_vectors(
    fixture: dict[str, Any], legacy_entries: dict[tuple[str, str], dict[str, Any]]
) -> None:
    """Every captured output agrees with its vector within the entry's tolerance
    (bit-equal for ``exact`` entries), at exactly the vector's inputs."""
    assert fixture["results"], "empty fixture"
    failures = []
    for r in fixture["results"]:
        e = _entry(legacy_entries, r["vectors"], r["lean_decl"])
        case = next(c for c in e["cases"] if c["name"] == r["case"])
        want = rv.case_outputs(case)
        assert set(r["outputs"]) == set(want), (r["lean_decl"], r["case"])
        for name, got in r["outputs"].items():
            y, z = rv.f64(got["bits"]), want[name]
            if not rv.within(y, z, e["tolerance"], e["exact"]):
                failures.append(
                    f"{r['runner']} {r['lean_decl']}/{r['case']}/{name}: "
                    f"code {y!r}, vector {z!r}, tolerance {e['tolerance']}"
                )
    assert not failures, "\n".join(failures)


def test_comparison_detects_a_changed_vector(
    fixture: dict[str, Any], legacy_entries: dict[tuple[str, str], dict[str, Any]]
) -> None:
    """Self-check of the comparison: moving one vector output by 100x its tolerance (as
    a mis-transcribed kernel would) is reported."""
    r = fixture["results"][0]
    e = _entry(legacy_entries, r["vectors"], r["lean_decl"])
    case = next(c for c in e["cases"] if c["name"] == r["case"])
    name, got = next(iter(r["outputs"].items()))
    z = rv.case_outputs(case)[name]
    tol = e["tolerance"]
    moved = z + 100.0 * (tol["abs"] + tol["rel"] * abs(z)) + 1e-300
    assert rv.within(rv.f64(got["bits"]), z, tol, e["exact"])
    assert not rv.within(rv.f64(got["bits"]), moved, tol, e["exact"])


def test_every_case_is_run_or_listed(
    fixture: dict[str, Any], legacy_entries: dict[tuple[str, str], dict[str, Any]]
) -> None:
    """Each case of every kernel in ``python_legacy.KERNELS`` has an output from every
    site, or is listed as not run with a reason."""
    seen = {(r["lean_decl"], r["case"], r["runner"]) for r in fixture["results"]}
    skipped = {
        (r["lean_decl"], r["case"], r["runner"])
        for r in fixture["not_run"]
        if r.get("reason")
    }
    missing = []
    for k in tool.KERNELS:
        e = _entry(legacy_entries, k.vectors, k.lean_decl)
        for site in k.sites:
            runner = f"python:{site.script}:{site.func}"
            for c in e["cases"]:
                if (k.lean_decl, c["name"], runner) not in seen | skipped:
                    missing.append(f"{runner} {k.lean_decl}/{c['name']}")
    assert not missing, missing


def test_mappings_agree(fixture: dict[str, Any]) -> None:
    """The fixture was written by this version of the capture tool (same mappings and
    list of kernels not run)."""
    assert fixture["mappings"] == {k.lean_decl: k.mapping for k in tool.KERNELS}
    assert fixture["not_run_kernels"] == tool.NOT_RUN


def test_every_python_oracle_is_accounted(
    registry: dict[str, dict[str, Any]],
    legacy_entries: dict[tuple[str, str], dict[str, Any]],
) -> None:
    """Every ``lean.legacy_refvec`` entry citing one of the three legacy Python scripts
    is run here, listed in ``NOT_RUN`` or characterised by ``test_legacy_pet.py`` (pet
    family)."""
    pet = {d for (f, d) in legacy_entries if f == tool.PET_FAMILY_FILE}
    covered = {k.lean_decl for k in tool.KERNELS} | set(tool.NOT_RUN) | pet
    cited = set()
    for row in registry.values():
        for x in (row.get("lean") or {}).get("legacy_refvec", []):
            if any(s in str(x.get("source", "")) for s in tool.SCRIPTS):
                cited.add(x["kernel"])
    assert cited, "no registry legacy oracle cites the legacy Python scripts"
    assert not cited - covered, sorted(cited - covered)


def test_live_capture_reproduces(
    fixture: dict[str, Any], legacy_entries: dict[tuple[str, str], dict[str, Any]]
) -> None:
    """Re-run the capture on the scripts in this tree: the same results, each output
    within the vector entry's tolerance of the committed one (bit-equal for ``exact``
    entries). NumPy picks SIMD kernels by CPU, so another machine may differ by a few
    ulp."""
    pytest.importorskip("numpy")
    for path, src in fixture["python"]["sources"].items():
        f = tool.REPO / path
        if not f.exists():
            pytest.skip(
                f"{path} no longer exists; the committed capture still pins the oracles"
            )
        if tool.sha256(f) != src["sha256"]:
            pytest.skip(
                f"{path} is not the characterised legacy file any more "
                f"(sha256 {src['sha256'][:12]}...); re-run legacy/python_legacy.py if "
                "the legacy code is still meant to be characterised"
            )
    again = tool.capture(tool.REPO)
    assert again["not_run"] == fixture["not_run"]
    key = ("vectors", "lean_decl", "case", "runner")
    assert [tuple(r[k] for k in key) for r in again["results"]] == [
        tuple(r[k] for k in key) for r in fixture["results"]
    ]
    bad = []
    for new, old in zip(again["results"], fixture["results"], strict=True):
        e = _entry(legacy_entries, old["vectors"], old["lean_decl"])
        for name, v in old["outputs"].items():
            got, want = rv.f64(new["outputs"][name]["bits"]), rv.f64(v["bits"])
            if not rv.within(got, want, e["tolerance"], e["exact"]):
                bad.append(
                    f"{old['runner']} {old['lean_decl']}/{old['case']}/{name}: "
                    f"now {got!r}, committed {want!r}"
                )
    assert not bad, "\n".join(bad)


@pytest.fixture(scope="module")
def smoke() -> ModuleType:
    pytest.importorskip("numpy")
    # The script itself became a thin CLI; its frozen copy (same sha256) is kept in
    # tests/legacy_oracles/.
    path = tool.REPO / "tests" / "legacy_oracles" / Path(tool.SMOKE).name
    if not path.exists():
        pytest.skip(f"{path} no longer exists")
    return _load(path, "legacy_eemt_smoke_test")


def _month(smoke: ModuleType, **kw: float) -> dict[str, Any]:
    """Call the real ``compute_eemt_month`` on 1x1 arrays (all inputs given, valid
    cell)."""
    import numpy as np

    a = {k: np.full((1, 1), v, dtype=np.float64) for k, v in kw.items()}
    with np.errstate(all="ignore"):
        return smoke.compute_eemt_month(
            a["dem"],
            a["dem_1km"],
            a["tmin"],
            a["tmax"],
            a["vp"],
            a["prcp"],
            a["total_sun"],
            a["hours_sun"],
            a["flat_sun_mean"],
            a["slope_rad"],
            a["aspect_rad"],
            a["twi"],
            np.ones((1, 1), dtype=bool),
        )


def test_compute_eemt_month_called_whole(
    smoke: ModuleType, legacy_entries: dict[tuple[str, str], dict[str, Any]]
) -> None:
    """The whole legacy month function, called with 1x1 arrays:

    * ``tmean_topo`` at ``dem = dem_1km`` (no lapse), ``total_sun = S_i``,
      ``flat_sun_mean = 1`` against ``Legacy.tmeanTopoSeaz`` (the smoke test forms
      ``tmax_topo`` first, the streaming script does not; the two are equal over the
      reals and must agree within the vector tolerance);
    * ``E_bio_topo / (H_BIO / 1000)`` at ``slope_rad = 0``, ``aspect_rad =
      acos(northness)`` against ``Legacy.nppTopoReemt`` (``cos(acos n)`` is within 2 ulp
      of ``n``, i.e. at most ``346 * 2**-51`` in NPP, far inside the vector's ``abs =
      1e-9``).
    """
    e = _entry(
        legacy_entries, "climate_legacy.json", "EEMT.Climate.Legacy.tmeanTopoSeaz"
    )
    checked = 0
    for name, (tmin, tmax, s), (want,) in rv.iter_cases(e):
        if not (0.01 <= s <= 100.0):
            continue
        out = _month(
            smoke,
            dem=0.0,
            dem_1km=0.0,
            tmin=tmin,
            tmax=tmax,
            vp=0.0,
            prcp=0.0,
            total_sun=s,
            hours_sun=0.0,
            flat_sun_mean=1.0,
            slope_rad=0.0,
            aspect_rad=0.0,
            twi=1.0,
        )
        got = float(out["tmean_topo"].reshape(-1)[0])
        assert rv.within(got, want, e["tolerance"]), (name, got, want)
        checked += 1
    e = _entry(legacy_entries, "npp_eemt_legacy.json", "EEMT.Legacy.nppTopoReemt")
    h_bio = smoke.H_BIO
    for name, (z, n), (want,) in rv.iter_cases(e):
        out = _month(
            smoke,
            dem=z,
            dem_1km=z,
            tmin=10.0,
            tmax=20.0,
            vp=0.0,
            prcp=0.0,
            total_sun=1.0,
            hours_sun=0.0,
            flat_sun_mean=1.0,
            slope_rad=0.0,
            aspect_rad=math.acos(n),
            twi=1.0,
        )
        got = float(out["E_bio_topo"].reshape(-1)[0]) / (h_bio / 1000.0)
        assert rv.within(got, want, e["tolerance"]), (name, got, want)
        checked += 1
    assert checked >= 10
