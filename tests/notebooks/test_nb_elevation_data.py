# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""notebooks/02_data_sources/01_elevation_data.ipynb."""

from __future__ import annotations

import re
import shutil

from nbcheck import NB_DIR, num, run, static_problems

NB = NB_DIR / "02_data_sources" / "01_elevation_data.ipynb"


def test_static() -> None:
    """F-B-032, F-B-033, F-C-499, F-C-501, F-C-503 and the legacy forms."""
    assert static_problems(NB) == []


def test_execution() -> None:
    out = run(NB)
    # F-C-500: the cell size comes from the raster (10 m), not a constant
    assert "cell size 10 x 10" in out
    # F-C-505 / F-C-503: coverage honours nodata; the check can fail
    assert "Valid cells: 48016 of 48108 (99.8%)" in out
    # F-C-502: the five slope classes add up to 100 %
    assert re.search(r"extreme \(45-90\)\s+\d+ cells", out)
    assert re.search(r"total\s+\d+ cells\s+100\.0%", out)
    # F-C-504: no silent substitution when the download is not possible
    assert "no other data is substituted" in out
    if shutil.which("grass"):
        # F-C-499 / SDR-035 / SDR-036: core Horn aspect and slope equal GRASS's
        assert num(out, r"aspect: max \|core - GRASS\| = (\S+) deg") < 1e-3
        assert num(out, r"slope:  max \|core - GRASS\| = (\S+) deg") < 1e-3
