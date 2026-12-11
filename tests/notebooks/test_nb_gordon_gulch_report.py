# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""notebooks/gordon_gulch_eemt_report.ipynb, executed on the fixed synthetic per-year
CSVs of tests/reports/test_multiyear_report.py (expectations derived there by hand)."""

from __future__ import annotations

import importlib.util
import json
import re
from pathlib import Path

import pytest
from nbcheck import NB_DIR, ROOT, run, static_problems

NB = NB_DIR / "gordon_gulch_eemt_report.ipynb"


def test_static() -> None:
    """F-C-513 (absolute paths), F-C-514 (PASS table), F-C-517, F-C-519, F-C-520."""
    assert static_problems(NB) == []


def test_no_fabricated_component_split_or_lean_claims() -> None:
    """F-C-515, F-C-514, F-C-538: no fixed 5 % E_PPT share, no 'Lean 4 verified'
    figure, the product is named EEMT_TRAD."""
    text = NB.read_text()
    assert "ppt_frac" not in text and "0.05" not in text
    assert "Lean 4 Verification" not in text and "8/8" not in text
    assert "A100" not in text and "EEMT_TRAD" in text


def test_npp_panel_names_both_series_and_units() -> None:
    """Review: the y label 'npp_trad_mean / NPP_T' read as a ratio while the axis
    plots the CSV column and the Lieth curve; each series is now labelled with its
    unit."""
    code = "".join("".join(c["source"]) for c in json.loads(NB.read_text())["cells"])
    assert 'set_ylabel("npp_trad_mean / NPP_T")' not in code
    assert "Lieth NPP_T(T), eemt_core (g m$^{-2}$ yr$^{-1}$)" in code
    assert 'label=f"NPP column of the CSVs ({NPP_UNIT})"' in code


def _fixture_module():
    spec = importlib.util.spec_from_file_location(
        "mreport_fixture", ROOT / "tests" / "reports" / "test_multiyear_report.py"
    )
    assert spec and spec.loader
    fx = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(fx)
    return fx


def _run_on(tmp_path: Path) -> str:
    return run(
        NB,
        env={
            "EEMT_GG_RUN_DIR": str(tmp_path / "run"),
            "EEMT_GG_RUN_DIR_2": str(tmp_path / "none"),
            "EEMT_GG_DEM": str(tmp_path / "none.tif"),
        },
    )


def test_execution_on_canonical_fixture(tmp_path: Path) -> None:
    """The drivers' SDR-040 per-year CSVs (with provenance records) are read."""
    fx = _fixture_module()
    for y, a in fx.ANNUAL.items():
        fx._write_year_canonical(tmp_path / "run", y, a)
    out = _run_on(tmp_path)
    assert "Complete years: 12 (1980-1991)" in out
    assert "Schema canonical: 12 years (1980-1991)" in out
    assert "el_nino vs la_nina: t = 3.67, df = 4.0, p = 0.021" in out


def test_execution_on_fixture(tmp_path: Path) -> None:
    fx = _fixture_module()
    for y, a in fx.ANNUAL.items():
        fx._write_year(tmp_path / "run", y, a)
    out = _run_on(tmp_path)
    assert "Complete years: 12 (1980-1991)" in out
    assert "Schema legacy: 12 years (1980-1991)" in out
    # F-C-519 / SDR-062: El Nino (60, 70, 80) vs La Nina (40, 50, 30): t = 3.674,
    # Welch df = 4, p = 0.0213 from Student t (the normal formula gave 0.0002)
    assert "el_nino vs la_nina: t = 3.67, df = 4.0, p = 0.021" in out
    # F-C-516: the narrative numbers are computed from the data
    assert "Highest annual EEMT_TRAD: 1988 (80.00); lowest: 1989 (30.00)" in out
    # SDR-063: the decadal SD is the sample SD. 1980-1989 of the fixture: 60, 50,
    # 70, 60, 40, 50, 40, 70, 80, 30 -> mean 55, sum of squares 2250, sample SD
    # sqrt(2250 / 9) = 15.81 (the population SD would be sqrt(225) = 15.00)
    assert re.search(r"1980s\s+10\s+55\.00\s+15\.81\n", out)


def _cell(cell_id: str) -> str:
    for c in json.loads(NB.read_text())["cells"]:
        if c["id"] == cell_id:
            return "".join(c["source"])
    raise KeyError(cell_id)


def test_heatmap_undefined_z_is_not_white() -> None:
    """F-C-579: months with no z were masked on RdBu_r with the default transparent
    'bad' colour, so they looked like z = 0 (near-white). They are dark grey now
    (report_animation.UNDEFINED_RGBA, as in the animation) with a legend entry."""
    code = _cell("gg-08")
    assert "with_extremes(bad=UNDEFINED_RGBA)" in code
    assert "cmap=cmap_z" in code and 'cmap="RdBu_r"' not in code
    assert "z undefined (s ≤ 0.001" in code
    assert "(white)" not in _cell("gg-07") and "dark grey" in _cell("gg-07")
    pytest.importorskip("matplotlib")
    from matplotlib import colormaps

    from eemt_workflow.report_animation import UNDEFINED_RGBA

    cmap = colormaps["RdBu_r"].with_extremes(bad=UNDEFINED_RGBA)
    centre = cmap(0.5)
    bad = cmap.get_bad()
    assert min(centre[:3]) > 0.9 and max(bad[:3]) < 0.4 and bad[3] == 1.0


def test_heatmap_counts_undefined_months(tmp_path: Path) -> None:
    """The fixture has EEMT_TRAD = 0 in Jan, Feb, Nov and Dec of every year: those
    48 of 144 year-months have no z."""
    fx = _fixture_module()
    for y, a in fx.ANNUAL.items():
        fx._write_year(tmp_path / "run", y, a)
    out = _run_on(tmp_path)
    assert "Months without z (dark grey): 48 of 144" in out
