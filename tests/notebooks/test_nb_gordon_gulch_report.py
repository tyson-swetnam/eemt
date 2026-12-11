# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""notebooks/gordon_gulch_eemt_report.ipynb, executed on the fixed synthetic per-year
CSVs of tests/reports/test_multiyear_report.py (expectations derived there by hand)."""

from __future__ import annotations

import importlib.util
import re
from pathlib import Path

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


def test_execution_on_fixture(tmp_path: Path) -> None:
    spec = importlib.util.spec_from_file_location(
        "mreport_fixture", ROOT / "tests" / "reports" / "test_multiyear_report.py"
    )
    assert spec and spec.loader
    fx = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(fx)
    for y, a in fx.ANNUAL.items():
        fx._write_year(tmp_path / "run", y, a)
    out = run(
        NB,
        env={
            "EEMT_GG_RUN_DIR": str(tmp_path / "run"),
            "EEMT_GG_RUN_DIR_2": str(tmp_path / "none"),
            "EEMT_GG_DEM": str(tmp_path / "none.tif"),
        },
    )
    assert "Complete years: 12 (1980-1991)" in out
    # F-C-519 / SDR-062: El Nino (60, 70, 80) vs La Nina (40, 50, 30): t = 3.674,
    # Welch df = 4, p = 0.0213 from Student t (the normal formula gave 0.0002)
    assert "el_nino vs la_nina: t = 3.67, df = 4.0, p = 0.021" in out
    # F-C-516: the narrative numbers are computed from the data
    assert "Highest annual EEMT_TRAD: 1988 (80.00); lowest: 1989 (30.00)" in out
    # SDR-063: the decadal SD is the sample SD. 1980-1989 of the fixture: 60, 50,
    # 70, 60, 40, 50, 40, 70, 80, 30 -> mean 55, sum of squares 2250, sample SD
    # sqrt(2250 / 9) = 15.81 (the population SD would be sqrt(225) = 15.00)
    assert re.search(r"1980s\s+10\s+55\.00\s+15\.81\n", out)
