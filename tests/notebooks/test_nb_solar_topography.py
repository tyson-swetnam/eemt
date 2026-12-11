# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""notebooks/01_background/02_solar_topography.ipynb (execution needs GRASS GIS 8.5)."""

from __future__ import annotations

import shutil

import pytest
from nbcheck import NB_DIR, num, run, static_problems

NB = NB_DIR / "01_background" / "02_solar_topography.ipynb"


def test_static() -> None:
    """F-C-487, F-C-490, F-C-491, F-C-493, F-C-537 and the legacy forms."""
    assert static_problems(NB) == []


@pytest.mark.slow
def test_execution() -> None:
    if shutil.which("grass") is None:
        pytest.skip("GRASS GIS is not installed")
    out = run(NB)
    # F-C-489 / SDR-036: planes descending to E/N/S/W face 90/0/180/270 (compass)
    for name, c in (("East", 90.0), ("North", 0.0), ("South", 180.0), ("West", 270.0)):
        assert num(out, rf"descends to {name}\s+(\S+)") == c
    # F-C-488 / F-B-030 / SDR-028: day length at 36 N on 21 June ~ 14.4 h, 60 N ~ 18.3 h
    # (FAO-56: 24/pi arccos(-tan 36 tan 23.44) = 14.45 h); the old window gave 13 h
    assert 14.3 <= num(out, r"21 Jun \(day 172\): (\S+) h at 36 N") <= 14.5
    assert (
        18.2 <= num(out, r"21 Jun \(day 172\): \S+ h at 36 N, (\S+) h at 60 N") <= 18.5
    )
    # F-C-486 / F-B-028 / SDR-026: at 35.8 N the south face gets the most energy over
    # the year, the north face the least
    s = num(out, r"S face\s+(\d+)\s")
    n = num(out, r"N face\s+(\d+)\s")
    flat = num(out, r"flat\s+(\d+)\s+1\.000")
    assert n < flat < s
    # F-C-487: a clear-sky flat-surface total (r.sun), not beam-normal radiation
    assert 8000 < flat < 10000
