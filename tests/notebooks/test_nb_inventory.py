# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""Every notebook in notebooks/ has its test file (and passes the static checks)."""

from __future__ import annotations

from nbcheck import NB_DIR, static_problems


def test_every_notebook_is_covered() -> None:
    names = {p.relative_to(NB_DIR).as_posix() for p in NB_DIR.rglob("*.ipynb")}
    assert names == {
        "01_background/01_critical_zone_thermodynamics.ipynb",
        "01_background/02_solar_topography.ipynb",
        "02_data_sources/01_elevation_data.ipynb",
        "energetics.ipynb",
        "gordon_gulch_eemt_report.ipynb",
    }
    for n in sorted(names):
        assert static_problems(NB_DIR / n) == [], n
