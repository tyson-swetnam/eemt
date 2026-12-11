# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""The output layout table (src/eemt_workflow/layout.py) matches CONTRACT-W2."""

from __future__ import annotations

import pytest

from eemt_workflow import layout

pytestmark = pytest.mark.workflow


def test_contract_paths() -> None:
    """The literal paths the drivers lane reads (CONTRACT-W2 'Interfaces')."""
    assert layout.daily_total(1) == "global/daily/total_sun_day_1.tif"
    assert layout.daily_hours(151) == "global/daily/hours_sun_day_151.tif"
    assert layout.daily_flat(365) == "flat/daily/flat_total_sun_day_365.tif"
    assert layout.daily_beam(172) == "global/daily/beam_sun_day_172.tif"
    assert layout.daily_diffuse(172) == "global/daily/diff_sun_day_172.tif"
    assert layout.monthly_beam(6) == "global/monthly/beam_sun_jun_sum.tif"
    assert (
        layout.monthly_diffuse(2, leap=True)
        == "global/monthly_leap/diff_sun_feb_sum.tif"
    )
    assert layout.monthly_total(5) == "global/monthly/total_sun_may_sum.tif"
    assert layout.monthly_hours(12) == "global/monthly/hours_sun_dec_sum.tif"
    assert layout.monthly_flat(1) == "flat/monthly/flat_total_sun_jan_sum.tif"
    assert (
        layout.monthly_total(2, leap=True)
        == "global/monthly_leap/total_sun_feb_sum.tif"
    )
    assert (
        layout.monthly_flat(2, leap=True)
        == "flat/monthly_leap/flat_total_sun_feb_sum.tif"
    )
    assert layout.daymet_file("tmax", 2020) == "daymet/tmax_2020.nc"
    assert layout.daymet_elevation() == "daymet/elevation.nc"
    assert layout.eemt_month("EEMT_Topo", 6, 2020) == "eemt/EEMT_Topo_jun_2020.tif"


def test_months_and_days() -> None:
    assert layout.MONTHS == (
        "jan", "feb", "mar", "apr", "may", "jun",
        "jul", "aug", "sep", "oct", "nov", "dec",
    )  # fmt: skip
    assert list(layout.DAYS) == list(range(1, 366))


@pytest.mark.parametrize("day", [0, 366, -1])
def test_day_out_of_range(day: int) -> None:
    with pytest.raises(ValueError):
        layout.daily_total(day)


@pytest.mark.parametrize("month", [0, 13])
def test_month_out_of_range(month: int) -> None:
    with pytest.raises(ValueError):
        layout.monthly_total(month)


def test_unknown_names_are_refused() -> None:
    with pytest.raises(ValueError):
        layout.daymet_file("srad", 2020)
    with pytest.raises(ValueError):
        layout.eemt_month("EEMT_Veg", 1, 2020)


def test_solar_outputs_are_unique_and_complete() -> None:
    paths = list(layout.solar_outputs(months=range(1, 13), leap_months=range(1, 13)))
    assert len(paths) == len(set(paths)) == 365 * 5 + 12 * 5 * 2
    assert all(not p.startswith("/") and ".." not in p for p in paths)


def test_output_dirs_cover_every_parent() -> None:
    dirs = set(layout.output_dirs(eemt=True, leap=True))
    paths = list(layout.solar_outputs(months=range(1, 13), leap_months=range(1, 13)))
    paths += [
        layout.twi(),
        layout.daymet_file("vp", 2020),
        layout.eemt_month("EEMT_Trad", 1, 2020),
    ]
    paths += [
        layout.WORK_DEM,
        layout.WORK_SLOPE,
        layout.WORK_ASPECT,
        layout.WORK_MAKEFLOW,
    ]
    assert {p.rsplit("/", 1)[0] for p in paths} <= dirs
