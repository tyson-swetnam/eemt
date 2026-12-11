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


#: Monthly means of the F-C-576 fixture: temperature from -6 to 15 degC, PPT 60 mm,
#: PET_Hamon below it except in June and August (dry months).
NPP_T = [-6.0 + 21.0 * m / 11.0 for m in range(12)]
NPP_PPT = [60.0] * 12
NPP_PET = [10.0, 10.0, 20.0, 30.0, 40.0, 70.0, 50.0, 90.0, 40.0, 20.0, 10.0, 10.0]


def _write_npp_fixture(base: Path) -> None:
    """Canonical per-year CSVs whose NPP column is the drivers' monthly amount
    (SDR-002 A: npp_trad_annual over one month, g m-2 month-1) of the row's means."""
    import csv

    from eemt_core import equations as eq
    from eemt_core.calendar import daymet_calendar, month_days

    fx = _fixture_module()
    for y, a in fx.ANNUAL.items():
        path = fx._write_year_canonical(base, y, a)
        rows = list(csv.DictReader(path.read_text().splitlines()))
        cal = int(daymet_calendar(y))
        for m, row in enumerate(rows):
            d = float(month_days(cal, m + 1))
            npp = float(eq.npp_trad_annual(NPP_T[m], NPP_PPT[m], NPP_PET[m], d))
            row.update(
                t_mean_loc_degC=f"{NPP_T[m]:.4f}",
                npp_trad_mean_g_m2=f"{npp:.4f}",
                ppt_mean_mm=f"{NPP_PPT[m]:.4f}",
                pet_hamon_mean_mm=f"{NPP_PET[m]:.4f}",
            )
        with open(path, "w", newline="") as f:
            w = csv.DictWriter(f, fieldnames=list(rows[0]))
            w.writeheader()
            w.writerows(rows)


def test_npp_diagnostic_compares_like_with_like(tmp_path: Path) -> None:
    """F-C-576 (SDR-002 A, SDR-023 A): the canonical NPP column is a monthly amount
    (g m-2 month-1); the panel compared it with the annual Lieth rate, so every
    ratio was D_m/365 (0.085 for January and July) whatever the data. It now compares
    the column with the SDR-002 A model of the month's means: 1.000 on this fixture,
    whose column is exactly that model."""
    _write_npp_fixture(tmp_path / "run")
    out = _run_on(tmp_path)
    assert "Schema canonical: 12 years (1980-1991)" in out
    assert "NPP_T(T_month) = 0.085" not in out
    assert (
        "Jan: median NPP column / SDR-002 A model of the month's means = 1.000 "
        "(12 of 12 years with PPT > PET)"
    ) in out
    assert (
        "Jul: median NPP column / SDR-002 A model of the month's means = 1.000" in out
    )
    assert "Months with PPT <= PET: 24 of 144; their NPP column: max 0.00" in out


def test_npp_diagnostic_text_names_the_comparison() -> None:
    md = _cell("gg-15")
    assert (
        "They need not coincide: the column is a spatial and temporal average" not in md
    )
    assert "SDR-002 A" in md and "D_m / 365" in md and "Legacy" in md
    code = _cell("gg-16")
    assert "eq.npp_trad_annual(tmean_m, ppt_m, pet_m, d_m)" in code
