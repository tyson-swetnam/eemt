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


# --- one table for the package (wave 3): the drivers' former copies -----------------

#: eemt_workflow/drivers.py before wave 3 (its own copies of the layout table).
_OLD_MONTHS = (
    "jan", "feb", "mar", "apr", "may", "jun",
    "jul", "aug", "sep", "oct", "nov", "dec",
)  # fmt: skip
_OLD_SOLAR_MONTH = {
    "total": ("global", "total_sun_{mon}_sum.tif"),
    "hours": ("global", "hours_sun_{mon}_sum.tif"),
    "beam": ("global", "beam_sun_{mon}_sum.tif"),
    "diffuse": ("global", "diff_sun_{mon}_sum.tif"),
    "flat": ("flat", "flat_total_sun_{mon}_sum.tif"),
}
_OLD_SOLAR_DAY = {
    "total": ("global", "total_sun_day_{d}.tif"),
    "hours": ("global", "hours_sun_day_{d}.tif"),
    "beam": ("global", "beam_sun_day_{d}.tif"),
    "diffuse": ("global", "diff_sun_day_{d}.tif"),
    "flat": ("flat", "flat_total_sun_day_{d}.tif"),
}


def test_drivers_paths_are_identical_to_their_former_tables() -> None:
    """Every solar, Daymet and product path the drivers build is the path their own
    table built before they switched to eemt_workflow.layout."""
    from pathlib import Path

    from eemt_workflow import drivers as DR

    root = Path("/r")
    assert layout.MONTHS == _OLD_MONTHS
    assert set(layout.SOLAR_KINDS) == set(_OLD_SOLAR_MONTH) == set(_OLD_SOLAR_DAY)
    for kind, (top, name) in _OLD_SOLAR_MONTH.items():
        for year, sub in ((2019, "monthly"), (2020, "monthly_leap")):
            for m in range(1, 13):
                old = root / top / sub / name.format(mon=_OLD_MONTHS[m - 1])
                assert DR._solar_month_file(root, kind, year, m) == old
    for kind, (top, name) in _OLD_SOLAR_DAY.items():
        for d in layout.DAYS:
            old = root / top / "daily" / name.format(d=d)
            assert DR._solar_day_file(root, kind, d) == old
    for var in layout.DAYMET_VARS:
        assert DR._daymet_file(root, var, 2020) == root / f"{var}_2020.nc"
    for product in DR.PRODUCTS:
        for m in range(1, 13):
            old = root / f"{product}_{_OLD_MONTHS[m - 1]}_2020.tif"
            assert DR._product_file(root, product, 2020, m) == old
    # the pipeline's declared EEMT outputs are the drivers' files under eemt/
    for p in ("EEMT_Trad", "EEMT_Topo"):
        assert (
            layout.eemt_month(p, 6, 2020) == f"eemt/{layout.product_file(p, 6, 2020)}"
        )


def test_kind_dispatch_and_names() -> None:
    for d in (1, 172, 365):
        assert layout.solar_daily("beam", d) == layout.daily_beam(d)
        assert layout.solar_daily("flat", d) == layout.daily_flat(d)
    assert layout.solar_monthly("hours", 3, leap=True) == layout.monthly_hours(
        3, leap=True
    )
    assert layout.daymet_file("vp", 2020) == "daymet/" + layout.daymet_name("vp", 2020)
    assert layout.daymet_elevation() == "daymet/" + layout.DAYMET_ELEVATION_NAME
    assert layout.month_name(12) == "dec"
    with pytest.raises(ValueError):
        layout.solar_daily("topo", 1)  # S_topo is formed, not a file
    with pytest.raises(ValueError):
        layout.solar_monthly("glob", 1)
    with pytest.raises(ValueError):
        layout.product_file("EEMT_Veg", 1, 2020)
