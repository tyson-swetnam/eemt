# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""EEMT workflow: the one table of output paths (relative to an output directory).

The Makeflow generator (:mod:`eemt_workflow.makeflow`) declares exactly these paths as
rule outputs and passes them on each task's command line; the tasks write to the paths
they are given and never build a path of their own, so declared and written outputs
cannot diverge. The EEMT driver (``eemt_workflow.drivers.monthly``) reads a solar
output tree laid out by this table (CONTRACT-W2 "Interfaces between lanes").

Layout (``{d}`` = r.sun day 1..365, no zero padding; ``{mon}`` = ``jan`` .. ``dec``)::

    global/daily/total_sun_day_{d}.tif       r.sun glob_rad, shaded [Wh m-2 d-1]
    global/daily/hours_sun_day_{d}.tif       r.sun insol_time [h]
    global/daily/beam_sun_day_{d}.tif        r.sun beam_rad, shaded [Wh m-2 d-1]
    global/daily/diff_sun_day_{d}.tif        r.sun diff_rad [Wh m-2 d-1]
    flat/daily/flat_total_sun_day_{d}.tif    r.sun glob_rad, horizontal, -p
    global/monthly/total_sun_{mon}_sum.tif   sums over the non-leap month table
    global/monthly/hours_sun_{mon}_sum.tif
    global/monthly/beam_sun_{mon}_sum.tif
    global/monthly/diff_sun_{mon}_sum.tif
    flat/monthly/flat_total_sun_{mon}_sum.tif
    global/monthly_leap/..., flat/monthly_leap/...   over the Daymet leap table
    terrain/twi.tif                          wetness index (eemt only)
    daymet/{var}_{year}.nc                   Daymet V4 R1 daily NetCDF (eemt only)
    daymet/elevation.nc                      Daymet cell elevations, the reference
                                             elevation of SDR-046 A (eemt only)
    eemt/EEMT_{Trad,Topo}_{mon}_{year}.tif   EEMT per month (eemt only)
    eemt-provenance.json                     provenance sidecar
    eemt-job.log                             the web app's job log (not written here)
    _workflow/                               Makeflow file and logs, DEM copy,
                                             slope and aspect for r.sun

S_topo, the numerator of the solar index S_i, is beam + diffuse on the terrain with
cast shadows (SDR-009 A), i.e. ``beam_sun + diff_sun``, not ``total_sun``: r.sun's
glob_rad also holds the ground-reflected part. The consumer adds the two sums. S_flat,
the denominator, is ``flat_total_sun``: on a horizontal surface r.sun's reflected part
is 0, so its glob_rad is beam + diffuse.

All paths are POSIX strings relative to the output directory, because that directory is
Makeflow's working directory and, under Work Queue, the names under which files are
staged to and from workers.
"""

from __future__ import annotations

from collections.abc import Iterable, Iterator
from typing import Final

__all__ = [
    "DAYMET_VARS",
    "DAYS",
    "JOB_LOG",
    "MONTHS",
    "PROVENANCE",
    "WORK",
    "WORK_ASPECT",
    "WORK_DEM",
    "WORK_MAKEFLOW",
    "WORK_SLOPE",
    "daily_beam",
    "daily_diffuse",
    "daily_flat",
    "daily_hours",
    "daily_total",
    "daymet_elevation",
    "daymet_file",
    "eemt_month",
    "monthly_beam",
    "monthly_diffuse",
    "monthly_flat",
    "monthly_hours",
    "monthly_total",
    "output_dirs",
    "solar_outputs",
    "twi",
]

#: Three-letter lower-case English month names, index 0 = January.
MONTHS: Final = (
    "jan",
    "feb",
    "mar",
    "apr",
    "may",
    "jun",
    "jul",
    "aug",
    "sep",
    "oct",
    "nov",
    "dec",
)
#: r.sun day numbers (r.sun accepts 1..365; in every year r.sun day = Daymet yday,
#: SDR-018 A).
DAYS: Final = range(1, 366)
#: Daymet variables fetched for the EEMT pipeline (daily maximum and minimum air
#: temperature, precipitation, vapour pressure).
DAYMET_VARS: Final = ("prcp", "tmax", "tmin", "vp")

#: Provenance sidecar of the output tree.
PROVENANCE: Final = "eemt-provenance.json"
#: Job log the web app (web-interface/app.py ``JOB_LOG``) opens in the output
#: directory before the workflow container starts. The workflow never writes it;
#: the provenance check does not count it as a result.
JOB_LOG: Final = "eemt-job.log"
#: Internal working files: Makeflow file and logs, the DEM copy, slope and aspect.
WORK: Final = "_workflow"
WORK_MAKEFLOW: Final = f"{WORK}/workflow.mf"
WORK_DEM: Final = f"{WORK}/dem.tif"
#: r.slope.aspect output for r.sun: slope [deg], aspect [deg, CCW from East].
WORK_SLOPE: Final = f"{WORK}/slope_dec.tif"
WORK_ASPECT: Final = f"{WORK}/aspect_dec.tif"


def _month(month: int) -> str:
    if not 1 <= month <= 12:
        raise ValueError(f"month must be 1..12, got {month}")
    return MONTHS[month - 1]


def _day(day: int) -> int:
    if day not in DAYS:
        raise ValueError(f"r.sun day must be 1..365, got {day}")
    return day


def daily_total(day: int) -> str:
    """r.sun ``glob_rad`` on the terrain, shaded, for day ``day``."""
    return f"global/daily/total_sun_day_{_day(day)}.tif"


def daily_hours(day: int) -> str:
    """r.sun ``insol_time`` on the terrain for day ``day``."""
    return f"global/daily/hours_sun_day_{_day(day)}.tif"


def daily_beam(day: int) -> str:
    """r.sun ``beam_rad`` on the terrain, shaded, for day ``day`` (SDR-009 A)."""
    return f"global/daily/beam_sun_day_{_day(day)}.tif"


def daily_diffuse(day: int) -> str:
    """r.sun ``diff_rad`` on the terrain for day ``day`` (SDR-009 A)."""
    return f"global/daily/diff_sun_day_{_day(day)}.tif"


def daily_flat(day: int) -> str:
    """r.sun ``glob_rad`` on a horizontal, unshaded surface (SDR-009 A denominator)."""
    return f"flat/daily/flat_total_sun_day_{_day(day)}.tif"


def _monthly_dir(tree: str, leap: bool) -> str:
    return f"{tree}/monthly_leap" if leap else f"{tree}/monthly"


def monthly_total(month: int, *, leap: bool = False) -> str:
    """Sum of :func:`daily_total` over the days of ``month``."""
    return f"{_monthly_dir('global', leap)}/total_sun_{_month(month)}_sum.tif"


def monthly_hours(month: int, *, leap: bool = False) -> str:
    """Sum of :func:`daily_hours` over the days of ``month``."""
    return f"{_monthly_dir('global', leap)}/hours_sun_{_month(month)}_sum.tif"


def monthly_beam(month: int, *, leap: bool = False) -> str:
    """Sum of :func:`daily_beam` over the days of ``month``."""
    return f"{_monthly_dir('global', leap)}/beam_sun_{_month(month)}_sum.tif"


def monthly_diffuse(month: int, *, leap: bool = False) -> str:
    """Sum of :func:`daily_diffuse` over the days of ``month``."""
    return f"{_monthly_dir('global', leap)}/diff_sun_{_month(month)}_sum.tif"


def monthly_flat(month: int, *, leap: bool = False) -> str:
    """Sum of :func:`daily_flat` over the days of ``month``."""
    return f"{_monthly_dir('flat', leap)}/flat_total_sun_{_month(month)}_sum.tif"


def twi() -> str:
    """Topographic wetness index on the DEM grid."""
    return "terrain/twi.tif"


def daymet_file(var: str, year: int) -> str:
    """Daymet V4 R1 daily NetCDF of ``var`` for ``year`` (365 time steps, LCC)."""
    if var not in DAYMET_VARS:
        raise ValueError(f"unknown Daymet variable {var!r}; expected {DAYMET_VARS}")
    return f"daymet/{var}_{year}.nc"


def daymet_elevation() -> str:
    """Elevation Daymet assigns to each 1 km cell (``eemt_workflow.daymet``
    ``elevation.nc``): the reference elevation of the lapse-rate adjustment
    (SDR-046 A), read by ``eemt_workflow.drivers.monthly``."""
    return "daymet/elevation.nc"


def eemt_month(product: str, month: int, year: int) -> str:
    """EEMT product (``EEMT_Trad`` or ``EEMT_Topo``) for one month."""
    if product not in ("EEMT_Trad", "EEMT_Topo"):
        raise ValueError(f"unknown EEMT product {product!r}")
    return f"eemt/{product}_{_month(month)}_{year}.tif"


def solar_outputs(
    days: Iterable[int] = DAYS,
    *,
    months: Iterable[int] = (),
    leap_months: Iterable[int] = (),
) -> Iterator[str]:
    """Every solar output path for ``days`` and the monthly sums of ``months``
    (non-leap table) and ``leap_months`` (Daymet leap table)."""
    for d in days:
        yield daily_total(d)
        yield daily_hours(d)
        yield daily_beam(d)
        yield daily_diffuse(d)
        yield daily_flat(d)
    for leap, ms in ((False, months), (True, leap_months)):
        for m in ms:
            yield monthly_total(m, leap=leap)
            yield monthly_hours(m, leap=leap)
            yield monthly_beam(m, leap=leap)
            yield monthly_diffuse(m, leap=leap)
            yield monthly_flat(m, leap=leap)


def output_dirs(*, eemt: bool, leap: bool) -> tuple[str, ...]:
    """Directories to create before Makeflow runs (outputs are fetched back into
    them under Work Queue)."""
    dirs = [WORK, "global/daily", "global/monthly", "flat/daily", "flat/monthly"]
    if leap:
        dirs += ["global/monthly_leap", "flat/monthly_leap"]
    if eemt:
        dirs += ["terrain", "daymet", "eemt"]
    return tuple(dirs)
