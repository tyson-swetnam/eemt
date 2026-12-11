# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""notebooks/01_background/02_solar_topography.ipynb (execution needs GRASS GIS 8.5)."""

from __future__ import annotations

import math
import re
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
    # F-C-488 / F-B-030 / SDR-028 A: D is the clamp form from eemt_core, with the
    # declination r.sun prints; FAO-56 Eq. 34 by hand with delta = +23.44 deg (21 Jun):
    # 24/pi arccos(-tan 36 tan 23.44) = 14.45 h, at 60 N 18.48 h; the old toy model's
    # 06:00-18:45 window gave 13 h. r.sun insol_time (step 0.01 h) is a comparison.
    jun = (
        r"21 Jun \(day 172\): declination ([+-]\S+) deg; "
        r"D = (\S+) h at 36 N, (\S+) h at 60 N"
    )
    # F-B-030 / F-C-488: the declination comes from eemt_core (row solar.declination),
    # not from r.sun's map history; the history value is printed as a check.
    pairs = re.findall(
        r"declination (\S+) rad \(eemt_core\), r\.sun history (\S+) rad", out
    )
    assert len(pairs) == 3
    for core, rsun in pairs:
        assert abs(float(core) - float(rsun)) <= 2e-6
    d = math.radians(num(out, jun))
    for i, lat in ((2, 36.0), (3, 60.0)):
        by_hand = 24.0 / math.pi * math.acos(-math.tan(math.radians(lat)) * math.tan(d))
        assert abs(num(out, jun, group=i) - by_hand) <= 0.006
    assert 14.44 <= num(out, jun, group=2) <= 14.46
    assert 18.45 <= num(out, jun, group=3) <= 18.51
    # equinox: D = 12 h everywhere to within the declination of day 79
    assert abs(num(out, r"20 Mar \(day 79\): .*D = (\S+) h at 36 N") - 12.0) < 0.02
    # r.sun's insol_time on flat ground (a comparison, not D) is close to D at 36 N;
    # towards the polar circle it departs (about 0.65 h at 66 N at the solstices).
    gaps = re.findall(r"\|D - r\.sun insol_time\| = (\S+) h at 36 N", out)
    assert len(gaps) == 3 and all(float(g) <= 0.06 for g in gaps)
    # F-C-486 / F-B-028 / SDR-026: at 35.8 N the south face gets the most energy over
    # the year, the north face the least
    s = num(out, r"S face\s+(\d+)\s")
    n = num(out, r"N face\s+(\d+)\s")
    flat = num(out, r"flat\s+(\d+)\s+1\.000")
    assert n < flat < s
    # F-C-487: a clear-sky flat-surface total (r.sun), not beam-normal radiation
    assert 8000 < flat < 10000
