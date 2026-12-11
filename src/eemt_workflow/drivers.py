# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""EEMT workflow drivers: EEMT_TRAD and EEMT_TOPO on the DEM grid, monthly or daily.

Two entry points (CONTRACT-W2):

* :func:`monthly` computes one ``(year, month)`` from monthly inputs (the published
  monthly basis, SDR-015 C default) and writes ``<out_dir>/<product>_<mon>_<year>.tif``;
  the pipeline's ``eemt-task eemt-month`` calls it.
* :func:`daily_streaming` computes day by day and folds the days into monthly totals
  (SDR-015 C, daily basis), holding one month's accumulators at a time; the SEAZ and
  Pinaleno scripts call it.

Both read the inputs through a :class:`Source` (files: :class:`FileSource`; arrays:
:class:`MemorySource`) and evaluate one *formula table* (:class:`Formulas`). The default
table, :data:`CANONICAL`, is the approved science composed entirely of ``eemt_core``
functions; no equation is written in this module. (The characterisation tests inject
tables that call the frozen legacy kernels, tests/legacy_oracles, to show that the
input, calendar, accumulation and masking layer here reproduces each legacy script when
given that script's formulas.)

Input layout (shared with the pipeline lane; ``{mon}`` = ``jan`` .. ``dec``,
``{d}`` = 1..365 without padding; leap years under ``*/monthly_leap/``):

* ``solar_dir/global/monthly[_leap]/beam_sun_{mon}_sum.tif`` and
  ``diff_sun_{mon}_sum.tif``: r.sun ``beam_rad`` and ``diff_rad`` with cast shadows on
  the real slope and aspect [Wh m-2 month-1]; S_topo is their sum (SDR-009 A). The
  layout's ``total_sun`` is r.sun ``glob_rad``, which also holds the ground-reflected
  part; it is NOT S_topo and the canonical formulas never read it;
* ``solar_dir/flat/monthly[_leap]/flat_total_sun_{mon}_sum.tif``: S_flat, the same on a
  flat surface (slope = aspect = 0, ``-p``; there r.sun's reflected part is 0);
* ``solar_dir/global/daily/{beam,diff}_sun_day_{d}.tif`` (daily driver);
* ``daymet_dir/{var}_{year}.nc`` (tmin, tmax, prcp, vp; eemt_workflow.daymet layout)
  and ``daymet_dir/elevation.nc`` (SDR-046 A reference elevation).

The canonical formulas, with the approved decision of each step:

* calendar: Daymet calendar of the year (SDR-018 A); monthly inputs are means (tmin,
  tmax, vp) and sums (prcp, radiation) over complete months (SDR-041 A);
* temperatures: ``T_loc = T_Daymet - Gamma (z - z_ref)`` for T_min and T_max, Gamma
  per run (default 0.00649 degC m-1, SDR-010 C), ``z_ref`` the Daymet cell elevation
  (SDR-046 A); ``T_max,topo = T_loc,max + C (S_i - 1/S_i)``, C = 1, LAI = 0 (EEMT_TOPO),
  ``S_i = S_topo / S_flat`` per pixel, no clip, NaN where S_flat = 0 (SDR-009 A);
  T_min,topo = T_min,loc;
* EEMT_TRAD: Hamon ``PET_H = n 2.1 H^2 e_s / (T + 273.2)`` with ``H`` the astronomical
  day length (monthly mean, SDR-028 A), ``e_s`` the unguarded mean of e0(T_max) and
  e0(T_min) (SDR-044 A, 17.27), PET_H = 0 when T_mean <= 0 (SDR-068 A), period scaling
  instead of the factor 10 (SDR-007 B); ``E_PPT = c_w max(0, P - PET_H) max(0, T)``,
  c_w = 4180 (SDR-005 A, SDR-006 A); NPP = Lieth temperature NPP times days/365 in
  periods with P > PET_H, no temperature guard, no precipitation branch (SDR-001 A,
  SDR-002 A, SDR-055 A); ``E_BIO = NPP / 1000 * 22e6`` (SDR-003 A, SDR-004 A);
* EEMT_TOPO: Penman combination with r_s = 0 per period in J m-2 with tau = 86400 n
  (SDR-008 A, -008f A), gamma = c_p P/(epsilon lambda) (SDR-008a S), P from FAO-56
  Eq. 7 (SDR-008g A), Delta = 0.04145 exp(0.06088 T) (SDR-045 S), rho_a from FAO-56
  (SDR-008d A), e_a = Daymet vp / 1000 (SDR-008i A), r_a with the squared logarithm
  and U = 5 m s-1 (SDR-008b A, SDR-048 A), R_n = max(0, (1 - alpha) S + L_n) with
  FAO-56 Eq. 39 longwave at R_s/R_so = 1 and G = 0 (SDR-008h S, SDR-051 S), PET = 0
  when T_mean,topo <= 0 (SDR-068 A); AET from the Fu/Zhang curve, omega = 2.63, AET = 0
  for P <= 0 (SDR-014 A); ``P_eff = P - AET`` (SDR-052 A; the AET temperature gate is
  implied by SDR-068 A); ``F = alpha_i P_eff`` with alpha_i the mass-conservative weight
  over the valid domain (SDR-011 A) of the SDR-016 A wetness index; ``E_PPT = c_w F
  max(0, T_mean,topo)``; NPP_topo = max(100, 0.39 z + 346 n - 187) with northness from
  the Horn gradient (SDR-012 A, SDR-013 A) times days/365; E_BIO as above;
* EEMT = (E_PPT + E_BIO) / 1e6 in MJ m-2 per period; components also in MJ
  (SDR-023 A, SDR-040 A).

Validity: cells with a non-finite DEM value or ``dem <= 0`` are nodata (the legacy
``dem > 0`` rule is kept: no approved decision replaces it; SDR-070 is proposed). Inside
the valid cells NaN propagates from any NaN input (the core contract; SDR-041 A for
incomplete periods). The outer ring of DEM cells has no Horn gradient, so EEMT_TOPO
(northness) and the TWI are NaN there.
"""

from __future__ import annotations

import os
from collections.abc import Callable, Iterable, Iterator, Sequence
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Protocol

import numpy as np
from numpy.typing import NDArray

from eemt_core._climate import LAPSE_RATE_DEFAULT
from eemt_core.aggregate import annual_rate_to_period, monthly_mean, monthly_sum
from eemt_core.calendar import (
    daymet_calendar,
    doy_to_month,
    is_leap_year,
    month_days,
    month_ranges,
)
from eemt_core.equations import (
    aero_resistance_open_water,
    aet_budyko,
    air_density,
    atmospheric_pressure,
    delta_t,
    e_bio,
    e_ppt,
    e_ppt_trad,
    eemt,
    hamon_haith_shoemaker,
    hamon_period,
    lapse_adjust,
    mcwi_alpha_field,
    mean_saturation_vapour_pressure,
    mean_temperature,
    npp_topo,
    npp_trad_annual,
    pa_to_kpa,
    peff_budyko,
    pet_topo_period,
    psychrometric_constant,
    redistributed_flux,
    s_topo,
    solar_index,
    svp_slope_exp_fit,
    topo_temperature,
    vapour_pressure_deficit,
)
from eemt_core.terrain import horn_gradient, northness
from eemt_core.units import celsius_to_kelvin, j_to_mj, wh_to_mj
from eemt_workflow import layout
from eemt_workflow.stats import variance

Array = NDArray[np.float64]

__all__ = [
    "CANONICAL",
    "EXIT_BAD_INPUT",
    "EXIT_FAILED_CHECKS",
    "EXIT_OK",
    "EXIT_PROVENANCE",
    "PRODUCTS",
    "Canonical",
    "FileSource",
    "Formulas",
    "InputError",
    "MemorySource",
    "Params",
    "ProvenanceMismatch",
    "RunConfig",
    "Source",
    "add_cli_arguments",
    "check_coverage",
    "cli_main",
    "config_from_args",
    "daily_arrays",
    "daily_streaming",
    "monthly",
    "monthly_arrays",
    "provenance",
    "run_year",
    "S_TOPO_KINDS",
]

#: Days per year of the Daymet calendar (SDR-023 A: every Daymet year has 365 days).
DAYMET_YEAR_DAYS = 365.0

#: Products of the canonical table: name -> unit (per period of the output).
PRODUCTS = {
    "EEMT_Trad": "MJ m-2",
    "EEMT_Topo": "MJ m-2",
    "E_PPT_Trad": "MJ m-2",
    "E_BIO_Trad": "MJ m-2",
    "E_PPT_Topo": "MJ m-2",
    "E_BIO_Topo": "MJ m-2",
    "NPP_Trad": "g m-2",
    "NPP_Topo": "g m-2",
    "PET_Hamon": "mm",
    "PET_Penman": "mm",
    "AET": "mm",
    "PPT": "mm",
    "T_mean_loc": "degC",
    "T_mean_topo": "degC",
}


# --------------------------------------------------------------------------- layout
# Every path comes from eemt_workflow.layout (the one table of the package): solar
# kinds total = r.sun glob_rad (beam + diffuse + ground-reflected), hours =
# insol_time, beam = beam_rad, diffuse = diff_rad (terrain, cast shadows), flat = the
# -p run on a horizontal surface. "topo" is not a file: S_topo = beam + diffuse
# (SDR-009 A), formed by the Source from the two files (``eemt_core.equations.s_topo``).

_mon = layout.month_name


def _solar_month_file(solar_dir: Path, kind: str, year: int, month: int) -> Path:
    """Monthly solar sum of ``kind``; leap years read ``monthly_leap`` (SDR-018 A)."""
    leap = bool(is_leap_year(int(year)))
    return Path(solar_dir) / layout.solar_monthly(kind, int(month), leap=leap)


def _solar_day_file(solar_dir: Path, kind: str, yday: int) -> Path:
    """Daily r.sun output of ``kind`` for r.sun day = Daymet yday (SDR-018 A)."""
    return Path(solar_dir) / layout.solar_daily(kind, int(yday))


def _daymet_file(daymet_dir: Path, var: str, year: int) -> Path:
    return Path(daymet_dir) / layout.daymet_name(var, int(year))


def _product_file(out_dir: Path, product: str, year: int, month: int) -> Path:
    return Path(out_dir) / layout.product_file(product, int(month), int(year))


#: The files S_topo is formed from (SDR-009 A: beam_rad + diff_rad, shadows on).
S_TOPO_KINDS = ("beam", "diffuse")


def _s_topo(beam_wh: Any, diffuse_wh: Any) -> Array:
    """``eemt_core.equations.s_topo`` on float64 copies of the two period sums (the
    drivers compute in float64 whatever dtype a Source returns)."""
    return np.asarray(
        s_topo(
            np.asarray(beam_wh, dtype=np.float64),
            np.asarray(diffuse_wh, dtype=np.float64),
        )
    )


# --------------------------------------------------------------------------- inputs


class Source(Protocol):
    """Inputs on the DEM grid (float64, NaN as nodata).

    Solar kinds are the layout's files (``total``, ``hours``, ``beam``, ``diffuse``,
    ``flat``) plus ``topo`` = S_topo = beam + diffuse (SDR-009 A).
    """

    shape: tuple[int, int]
    dx: float
    dy: float

    def dem(self) -> Array: ...
    def zref(self) -> Array: ...
    def latitude(self) -> Array: ...
    def twi(self) -> Array: ...
    def daymet_month(self, var: str, year: int, month: int) -> Array: ...
    def daymet_day(self, var: str, year: int, yday: int) -> Array: ...
    def solar_month(self, kind: str, year: int, month: int) -> Array: ...
    def solar_day(self, kind: str, yday: int) -> Array: ...


class FileSource:
    """Inputs from the file layout of the module docstring.

    Daymet is read once per variable and year on its native grid; monthly values are
    aggregated there (eemt_workflow.daymet.monthly) and then resampled to the DEM grid
    (bilinear, fill value as nodata), daily values are resampled day by day. Nothing is
    cached on disk.
    """

    def __init__(
        self,
        dem: Path,
        solar_dir: Path,
        daymet_dir: Path,
        *,
        twi: Path | None = None,
        zref_source: str = "daymet",
    ) -> None:
        from eemt_workflow import raster

        self.dem_path = Path(dem)
        self.solar_dir = Path(solar_dir)
        self.daymet_dir = Path(daymet_dir)
        self.twi_path = None if twi is None else Path(twi)
        self.zref_source = zref_source
        self._dem, self.grid = raster.read(self.dem_path)
        # The Horn gradient (northness, NPP_topo) takes the cell size as metres.
        raster.require_metre_crs(self.grid, f"DEM {self.dem_path}")
        self.shape = self.grid.shape
        self.dx, self.dy = self.grid.dx, self.grid.dy
        self._daymet: dict[tuple[str, int], Any] = {}

    def _read(self, path: Path) -> Array:
        from eemt_workflow import raster

        if not path.exists():
            raise FileNotFoundError(path)
        a, g = raster.read(path)
        if g.shape != self.grid.shape or not np.allclose(
            g.transform, self.grid.transform, rtol=0, atol=1e-6 * max(self.dx, 1.0)
        ):
            raise ValueError(f"{path} is not on the DEM grid")
        return a

    def dem(self) -> Array:
        return self._dem

    def zref(self) -> Array:
        from eemt_workflow import dem as demmod

        return demmod.reference_elevation(
            self.daymet_dir, self.grid, source=self.zref_source, dem=self._dem
        )

    def latitude(self) -> Array:
        from eemt_workflow import dem as demmod

        return demmod.pixel_latitude(self.grid)

    def twi(self) -> Array:
        if self.twi_path is None:
            raise ValueError("EEMT_TOPO needs a TWI raster (eemt_workflow.twi)")
        return self._read(self.twi_path)

    def _dm(self, var: str, year: int) -> Any:
        from eemt_workflow import daymet

        key = (var, int(year))
        if key not in self._daymet:
            self._daymet = {k: v for k, v in self._daymet.items() if k[1] == int(year)}
            self._daymet[key] = daymet.read(
                _daymet_file(self.daymet_dir, var, year), var
            )
        return self._daymet[key]

    def daymet_month(self, var: str, year: int, month: int) -> Array:
        from eemt_workflow import daymet

        d = self._dm(var, year)
        return daymet.to_grid(daymet.monthly(d, month), d.x, d.y, self.grid)

    def daymet_day(self, var: str, year: int, yday: int) -> Array:
        from eemt_workflow import daymet

        d = self._dm(var, year)
        return daymet.to_grid(d.values[int(yday) - 1], d.x, d.y, self.grid)

    def daymet_coverage(self, var: str, year: int) -> NDArray[np.bool_]:
        """DEM cells where the bilinear resampling of ``{var}_{year}.nc`` is finite on
        every day: the file's footprint (cells with all 365 days) warped exactly as
        the values are."""
        from eemt_workflow import daymet

        d = self._dm(var, year)
        foot = np.where(np.isfinite(d.values).all(axis=0), 1.0, np.nan)
        return np.isfinite(daymet.to_grid(foot, d.x, d.y, self.grid))

    def solar_month(self, kind: str, year: int, month: int) -> Array:
        if kind == "topo":
            return _s_topo(*(self.solar_month(k, year, month) for k in S_TOPO_KINDS))
        return self._read(_solar_month_file(self.solar_dir, kind, year, month))

    def solar_day(self, kind: str, yday: int) -> Array:
        if kind == "topo":
            return _s_topo(*(self.solar_day(k, yday) for k in S_TOPO_KINDS))
        return self._read(_solar_day_file(self.solar_dir, kind, yday))


@dataclass
class MemorySource:
    """Inputs given as arrays already on the DEM grid (tests, characterisation).

    ``daily[var]`` holds 365 days of each Daymet variable and ``solar_daily[kind]`` 365
    days of each solar kind (``topo`` may be given directly or as ``beam`` and
    ``diffuse``); monthly values are aggregated from them with
    ``eemt_core.aggregate`` on the Daymet calendar of the year (sum for prcp and the
    solar kinds, mean otherwise).
    """

    dem_values: Array
    zref_values: Array
    latitude_values: Array
    daily: dict[str, Array]
    solar_daily: dict[str, Array]
    twi_values: Array | None = None
    dx: float = 10.0
    dy: float = 10.0
    year: int | None = None
    solar_monthly: dict[tuple[str, int], Array] = field(default_factory=dict)
    shape: tuple[int, int] = (0, 0)

    def __post_init__(self) -> None:
        self.shape = tuple(np.shape(self.dem_values))  # type: ignore[assignment]

    def dem(self) -> Array:
        return np.asarray(self.dem_values, dtype=np.float64)

    def zref(self) -> Array:
        return np.asarray(self.zref_values, dtype=np.float64)

    def latitude(self) -> Array:
        return np.asarray(self.latitude_values, dtype=np.float64)

    def twi(self) -> Array:
        if self.twi_values is None:
            raise ValueError("no TWI given")
        return np.asarray(self.twi_values, dtype=np.float64)

    def daymet_month(self, var: str, year: int, month: int) -> Array:
        from eemt_workflow.daymet import AGGREGATION

        cal = int(daymet_calendar(int(year)))
        fn = monthly_sum if AGGREGATION[var] == "sum" else monthly_mean
        return np.asarray(fn(cal, self.daily[var], int(month)), dtype=np.float64)

    def daymet_day(self, var: str, year: int, yday: int) -> Array:
        return np.asarray(self.daily[var][int(yday) - 1], dtype=np.float64)

    def solar_month(self, kind: str, year: int, month: int) -> Array:
        if (kind, int(month)) in self.solar_monthly:
            return self.solar_monthly[(kind, int(month))]
        if kind == "topo" and "topo" not in self.solar_daily:
            return _s_topo(*(self.solar_month(k, year, month) for k in S_TOPO_KINDS))
        cal = int(daymet_calendar(int(year)))
        return np.asarray(monthly_sum(cal, self.solar_daily[kind], int(month)))

    def solar_day(self, kind: str, yday: int) -> Array:
        if kind == "topo" and "topo" not in self.solar_daily:
            return _s_topo(*(self.solar_day(k, yday) for k in S_TOPO_KINDS))
        return np.asarray(self.solar_daily[kind][int(yday) - 1], dtype=np.float64)


# ------------------------------------------------------------------------- formulas


@dataclass(frozen=True)
class Params:
    """Run parameters of the canonical formulas (defaults are the approved values)."""

    #: Lapse rate Gamma [degC m-1] (SDR-010 C: per run, default 0.00649).
    lapse_rate: float = LAPSE_RATE_DEFAULT
    #: Constant C of the solar temperature term [degC] (SDR-009 A: 1).
    c_solar: float = 1.0
    #: Leaf area index and its maximum (EEMT_TOPO: LAI = 0).
    lai: float = 0.0
    lai_max: float = 10.0
    #: Surface albedo in R_n (SDR-008h S names MODIS MCD43A3; a constant default until
    #: the owner chooses one, the r.sun albedo default).
    albedo: float = 0.2
    #: Wind speed [m s-1], measurement height and roughness [m] (SDR-008b A, SDR-048 A).
    wind_m_s: float = 5.0
    z_m: float = 2.0
    z_0: float = 0.00137
    #: R_s / R_so in FAO-56 Eq. 39 (SDR-008h S: 1, clear-sky r.sun input).
    rs_rso: float = 1.0
    #: Reference elevation source (SDR-046 A: "daymet").
    zref_source: str = "daymet"

    def as_dict(self) -> dict[str, Any]:
        return dict(self.__dict__)


class Formulas(Protocol):
    """A formula table: what the driver evaluates per period."""

    name: str
    #: Keys of :meth:`day` that are averaged over the month (the others are summed).
    daily_means: frozenset[str]

    def prepare(self, src: Source, p: Params) -> dict[str, Any]:
        """Period-independent fields (computed once per run)."""
        ...

    def month(
        self, src: Source, st: dict[str, Any], year: int, month: int, p: Params
    ) -> dict[str, Array]:
        """Products of one month from monthly inputs."""
        ...

    def day(
        self, src: Source, st: dict[str, Any], year: int, yday: int, p: Params
    ) -> dict[str, Array]:
        """Products of one day (summed into the month, or averaged for
        ``daily_means``)."""
        ...


class Canonical:
    """The approved formulas (module docstring), all from ``eemt_core``."""

    name = "canonical"
    daily_means = frozenset({"T_mean_loc", "T_mean_topo"})

    def prepare(self, src: Source, p: Params) -> dict[str, Any]:
        z = src.dem()
        valid = np.isfinite(z) & (z > 0.0)
        gp, gq = horn_gradient(z, src.dx, src.dy)
        st: dict[str, Any] = {
            "z": z,
            "valid": valid,
            "zref": src.zref(),
            "lat": src.latitude(),
            "npp_topo_annual": npp_topo(z, northness(gp, gq).n),
            "p_atm": atmospheric_pressure(z),
            "r_a": aero_resistance_open_water(p.z_m, p.z_0, p.wind_m_s),
        }
        st["gamma"] = psychrometric_constant(st["p_atm"])
        try:
            lam = src.twi()
        except ValueError:
            st["alpha"] = None
        else:
            st["alpha"] = mcwi_alpha_field(np.where(valid, lam, np.nan))
        st["_cache"] = {}
        return st

    # -- shared steps --------------------------------------------------------------

    def _h_month(self, st: dict[str, Any], year: int, month: int) -> Array:
        from eemt_workflow.dem import monthly_daylight_hours

        key = ("H", year, month)
        if key not in st["_cache"]:
            st["_cache"] = {k: v for k, v in st["_cache"].items() if k[0] != "H"}
            st["_cache"][key] = monthly_daylight_hours(st["lat"], year, month)
        return st["_cache"][key]

    def _s_i(self, src: Source, st: dict[str, Any], year: int, month: int) -> Array:
        key = ("S_i", year, month)
        if key not in st["_cache"]:
            st["_cache"] = {k: v for k, v in st["_cache"].items() if k[0] != "S_i"}
            s_flat = src.solar_month("flat", year, month)
            with np.errstate(divide="ignore", invalid="ignore"):
                s_i = solar_index(src.solar_month("topo", year, month), s_flat)
            # SDR-009 A: NULL where the flat sum is 0 (polar night)
            st["_cache"][key] = np.where(s_flat == 0.0, np.nan, s_i)
        return st["_cache"][key]

    def outputs(
        self, st: dict[str, Any], p: Params, inp: dict[str, Any], rows: slice
    ) -> dict[str, Array]:
        """Products of one period for the DEM rows ``rows`` (every step is
        elementwise, so any row partition gives the same values)."""

        def b(a: Any) -> Any:
            return a[rows] if np.ndim(a) == 2 else a

        n_days = inp["n_days"]
        h, s_i, s_topo_wh = b(inp["h"]), b(inp["s_i"]), b(inp["s_topo_wh"])
        tmin, tmax, prcp, vp = (b(inp[k]) for k in ("tmin", "tmax", "prcp", "vp"))
        z, zref = b(st["z"]), b(st["zref"])
        with np.errstate(invalid="ignore", divide="ignore"):
            # temperatures (VZJ Eq. 6; T_min takes the lapse term only)
            tmin_loc = lapse_adjust(p.lapse_rate, tmin, zref, z)
            tmax_loc = lapse_adjust(p.lapse_rate, tmax, zref, z)
            tmean_loc = mean_temperature(tmin_loc, tmax_loc)
            tmax_topo = topo_temperature(
                p.lapse_rate, p.c_solar, tmax, zref, z, s_i, p.lai, p.lai_max
            )
            tmean_topo = mean_temperature(tmin_loc, tmax_topo)

            # EEMT_TRAD
            es_loc = mean_saturation_vapour_pressure(tmin_loc, tmax_loc)
            pet_h = hamon_period(
                n_days, hamon_haith_shoemaker(h, es_loc, tmean_loc).pet_sdr068_mm_day
            )
            e_ppt_t = e_ppt_trad(prcp, pet_h, tmean_loc)
            npp_t = npp_trad_annual(tmean_loc, prcp, pet_h, n_days)
            e_bio_t = e_bio(npp_t)

            # EEMT_TOPO
            e_a = pa_to_kpa(vp)
            es_topo = mean_saturation_vapour_pressure(tmin_loc, tmax_topo)
            pet_pm = pet_topo_period(
                n_days,
                wh_to_mj(s_topo_wh),
                p.albedo,
                celsius_to_kelvin(tmax_topo),
                celsius_to_kelvin(tmin_loc),
                e_a,
                p.rs_rso,
                tmean_topo,
                svp_slope_exp_fit(tmean_topo),
                b(st["gamma"]),
                air_density(b(st["p_atm"]), tmean_topo),
                vapour_pressure_deficit(es_topo, e_a),
                st["r_a"],
            )
            p_eff = peff_budyko(prcp, pet_pm)
            out = {
                "EEMT_Trad": eemt(e_ppt_t, e_bio_t),
                "E_PPT_Trad": j_to_mj(e_ppt_t),
                "E_BIO_Trad": j_to_mj(e_bio_t),
                "NPP_Trad": npp_t,
                "PET_Hamon": pet_h,
                "PET_Penman": pet_pm,
                "PPT": prcp,
                "T_mean_loc": tmean_loc,
                "T_mean_topo": tmean_topo,
                "AET": aet_budyko(prcp, pet_pm),
            }
            npp_topo_p = annual_rate_to_period(
                b(st["npp_topo_annual"]), n_days, DAYMET_YEAR_DAYS
            )
            e_bio_o = e_bio(npp_topo_p)
            out["NPP_Topo"] = npp_topo_p
            out["E_BIO_Topo"] = j_to_mj(e_bio_o)
            if st["alpha"] is not None:
                e_ppt_o = e_ppt(
                    redistributed_flux(b(st["alpha"]), p_eff), delta_t(tmean_topo)
                )
                out["E_PPT_Topo"] = j_to_mj(e_ppt_o)
                out["EEMT_Topo"] = eemt(e_ppt_o, e_bio_o)
        shape = np.shape(z)
        return {
            k: np.broadcast_to(np.asarray(v, dtype=np.float64), shape)
            for k, v in out.items()
        }

    # -- periods -------------------------------------------------------------------

    def month_inputs(
        self, src: Source, st: dict[str, Any], year: int, month: int
    ) -> dict[str, Any]:
        """Monthly inputs on the DEM grid (full arrays)."""
        cal = int(daymet_calendar(year))
        return {
            "n_days": float(month_days(cal, month)),
            "h": self._h_month(st, year, month),
            "s_i": self._s_i(src, st, year, month),
            "s_topo_wh": src.solar_month("topo", year, month),
            "tmin": src.daymet_month("tmin", year, month),
            "tmax": src.daymet_month("tmax", year, month),
            "prcp": src.daymet_month("prcp", year, month),
            "vp": src.daymet_month("vp", year, month),
        }

    def day_inputs(
        self, src: Source, st: dict[str, Any], year: int, yday: int
    ) -> dict[str, Any]:
        """Daily inputs: the day's Daymet and r.sun fields, the day's astronomical
        day length, and the month's S_i (SDR-009 A defines S_i on monthly sums)."""
        from eemt_workflow.dem import daylight_hours

        cal = int(daymet_calendar(year))
        month = int(doy_to_month(cal, yday))
        return {
            "n_days": 1.0,
            "h": daylight_hours(st["lat"], yday),
            "s_i": self._s_i(src, st, year, month),
            "s_topo_wh": src.solar_day("topo", yday),
            "tmin": src.daymet_day("tmin", year, yday),
            "tmax": src.daymet_day("tmax", year, yday),
            "prcp": src.daymet_day("prcp", year, yday),
            "vp": src.daymet_day("vp", year, yday),
        }

    def month(
        self, src: Source, st: dict[str, Any], year: int, month: int, p: Params
    ) -> dict[str, Array]:
        inp = self.month_inputs(src, st, year, month)
        return self.outputs(st, p, inp, slice(None))

    def day(
        self, src: Source, st: dict[str, Any], year: int, yday: int, p: Params
    ) -> dict[str, Array]:
        inp = self.day_inputs(src, st, year, yday)
        return self.outputs(st, p, inp, slice(None))


#: The approved formula table.
CANONICAL: Formulas = Canonical()


# --------------------------------------------------------------------------- driver


def check_coverage(src: Source, st: dict[str, Any], year: int) -> list[str]:
    """Why the inputs do not cover every valid DEM cell (empty when they do).

    A Daymet file or ``elevation.nc`` whose window misses part of the DEM (plus the
    bilinear buffer) gives NaN there, so EEMT would be computed over part of the area
    only. Checked: the reference elevation ``st["zref"]`` and, for a
    :class:`FileSource`, the footprint of each ``{var}_{year}.nc``
    (:meth:`FileSource.daymet_coverage`)."""
    valid = _valid(src, st)
    n = int(valid.sum())
    out = []
    zref = np.asarray(st.get("zref", np.nan))
    miss = 0 if "zref" not in st else int(np.count_nonzero(valid & ~np.isfinite(zref)))
    if miss:
        source = getattr(src, "zref_source", "daymet")
        what = (
            "elevation.nc (Daymet cell elevation, SDR-046 A)"
            if source == "daymet"
            else f"the {source} reference elevation"
        )
        out.append(
            f"{what} does not cover {miss} of {n} valid DEM cells (reference "
            "elevation NaN there)"
        )
    cover = getattr(src, "daymet_coverage", None)
    if cover is not None:
        for var in layout.DAYMET_VARS:
            miss = int(np.count_nonzero(valid & ~cover(var, int(year))))
            if miss:
                out.append(
                    f"{layout.daymet_name(var, int(year))} does not cover {miss} of "
                    f"{n} valid DEM cells"
                )
    return out


def _require_coverage(src: Source, st: dict[str, Any], year: int) -> None:
    problems = check_coverage(src, st, year)
    if problems:
        raise InputError(
            "; ".join(problems) + ". Fetch the Daymet files (and elevation.nc) for the "
            "window of this DEM plus the resampling buffer "
            "(eemt_workflow.daymet.window_for_grid) into one directory"
        )


def _blocks(shape: tuple[int, ...], block_cells: int) -> Iterator[slice]:
    """Row slices covering a grid, about ``block_cells`` cells each."""
    rows, cols = int(shape[0]), int(shape[1])
    step = max(1, int(block_cells) // max(cols, 1))
    for r0 in range(0, rows, step):
        yield slice(r0, min(r0 + step, rows))


def _valid(src: Source, st: dict[str, Any]) -> NDArray[np.bool_]:
    if "valid" in st:
        return np.asarray(st["valid"], dtype=bool)
    z = src.dem()
    return np.isfinite(z) & (z > 0.0)


def _masked(arrays: dict[str, Array], valid: NDArray[np.bool_]) -> dict[str, Array]:
    return {
        k: np.where(valid, np.asarray(v, dtype=np.float64), np.nan)
        for k, v in arrays.items()
    }


def monthly_arrays(
    src: Source,
    year: int,
    month: int,
    *,
    params: Params | None = None,
    formulas: Formulas = CANONICAL,
    static: dict[str, Any] | None = None,
    block_cells: int = 1 << 20,
) -> dict[str, Array]:
    """All products of one month from monthly inputs (NaN outside the valid cells).

    With the canonical table the cells are computed in row blocks of about
    ``block_cells`` cells, so the temporaries of the formulas stay small."""
    p = params or Params()
    st = static if static is not None else formulas.prepare(src, p)
    valid = _valid(src, st)
    if not hasattr(formulas, "month_inputs"):
        return _masked(formulas.month(src, st, int(year), int(month), p), valid)
    inp = formulas.month_inputs(src, st, int(year), int(month))
    out: dict[str, Array] = {}
    for rows in _blocks(src.shape, block_cells):
        for k, v in formulas.outputs(st, p, inp, rows).items():
            if k not in out:
                out[k] = np.empty(src.shape)
            out[k][rows] = np.where(valid[rows], v, np.nan)
    return out


class _MonthFold:
    """Running left fold of one month's daily values, in ascending day order: the
    same operations as ``eemt_core.aggregate.monthly_sum`` (``0.0 + x_1 + ... + x_n``)
    and ``monthly_mean`` (that sum divided by ``float(D_m)``), without holding the
    month's days in memory (tests/workflow/test_drivers.py checks the equality)."""

    def __init__(self, means: Iterable[str]) -> None:
        self.means = frozenset(means)
        self.acc: dict[str, Any] = {}

    def add(self, values: dict[str, Array]) -> None:
        for k, v in values.items():
            self.acc[k] = self.acc.get(k, 0.0) + v

    def add_rows(
        self, values: dict[str, Array], rows: slice, shape: tuple[int, int], first: bool
    ) -> None:
        """Add one day's values of a row block in place (same additions as
        :meth:`add`; the first day starts from ``0.0 + x``)."""
        for k, v in values.items():
            if first:
                if k not in self.acc:
                    self.acc[k] = np.empty(shape)
                self.acc[k][rows] = 0.0 + v
            else:
                self.acc[k][rows] += v

    def result(self, n_days: int) -> dict[str, Array]:
        return {
            k: (v / float(n_days) if k in self.means else v)
            for k, v in self.acc.items()
        }


def daily_arrays(
    src: Source,
    year: int,
    months: Sequence[int] = tuple(range(1, 13)),
    *,
    params: Params | None = None,
    formulas: Formulas = CANONICAL,
    static: dict[str, Any] | None = None,
    progress: Callable[[int, int], None] | None = None,
    block_cells: int = 1 << 20,
) -> Iterator[tuple[int, dict[str, Array]]]:
    """Yield ``(month, products)`` for each month, computed day by day on the Daymet
    calendar of ``year`` (Daymet day d pairs with r.sun day d, SDR-018 A) and folded
    into monthly sums (means for ``formulas.daily_means``).

    Memory: the day's input fields, one month's accumulators (one array per product)
    and the formulas' temporaries for one row block of about ``block_cells`` cells."""
    p = params or Params()
    st = static if static is not None else formulas.prepare(src, p)
    valid = _valid(src, st)
    cal = int(daymet_calendar(int(year)))
    done = 0
    blocked = hasattr(formulas, "day_inputs")
    for m in months:
        first, last = month_ranges(cal, int(m))
        fold = _MonthFold(formulas.daily_means)
        for d in range(int(first), int(last) + 1):
            if blocked:
                inp = formulas.day_inputs(src, st, int(year), d)
                for rows in _blocks(src.shape, block_cells):
                    fold.add_rows(
                        formulas.outputs(st, p, inp, rows),
                        rows,
                        src.shape,
                        first=d == int(first),
                    )
                del inp
            else:
                fold.add(formulas.day(src, st, int(year), d, p))
            done += 1
            if progress is not None:
                progress(done, 365)
        res = fold.result(int(month_days(cal, int(m))))
        del fold
        for v in res.values():
            v[~valid] = np.nan  # fresh arrays of this month: mask in place
        yield int(m), res


def _write(
    arrays: dict[str, Array],
    products: Sequence[str],
    out_dir: Path,
    year: int,
    month: int,
    grid: Any,
) -> dict[str, Path]:
    from eemt_workflow import raster

    missing = [k for k in products if k not in arrays]
    if missing:
        raise ValueError(f"products not computed: {missing} (TOPO needs a TWI)")
    return {
        k: raster.write(_product_file(out_dir, k, year, month), arrays[k], grid)
        for k in products
    }


def monthly(
    *,
    dem: Path,
    solar_dir: Path,
    daymet_dir: Path,
    out_dir: Path,
    year: int,
    month: int,
    twi: Path | None = None,
    products: Sequence[str] = ("EEMT_Trad", "EEMT_Topo"),
    params: Params | None = None,
) -> dict[str, Path]:
    """Compute EEMT for one (year, month) on the DEM grid; return product -> GeoTIFF.

    Writes ``<out_dir>/<product>_<mon>_<year>.tif`` (float32, NaN as -9999, LZW) for
    each requested product (:data:`PRODUCTS`). EEMT_TOPO products need ``twi`` (a
    raster on the DEM grid, e.g. from :func:`eemt_workflow.twi.compute_twi`).
    """
    p = params or Params()
    src = FileSource(dem, solar_dir, daymet_dir, twi=twi, zref_source=p.zref_source)
    table = CANONICAL
    st = table.prepare(src, p)
    _require_coverage(src, st, year)
    arrays = monthly_arrays(src, year, month, params=p, formulas=table, static=st)
    return _write(arrays, products, Path(out_dir), year, month, src.grid)


def daily_streaming(
    *,
    dem: Path,
    solar_dir: Path,
    daymet_dir: Path,
    out_dir: Path,
    year: int,
    months: Sequence[int] = tuple(range(1, 13)),
    twi: Path | None = None,
    products: Sequence[str] = ("EEMT_Trad", "EEMT_Topo"),
    params: Params | None = None,
    on_month: Callable[[int, dict[str, Array]], None] | None = None,
    progress: Callable[[int, int], None] | None = None,
) -> dict[str, Path]:
    """Compute EEMT day by day for ``year`` and write monthly totals.

    Returns ``{"<product>_<mon>": path}``. ``on_month(month, arrays)`` receives every
    product of each finished month (for statistics); only one month's accumulators are
    held in memory.
    """
    p = params or Params()
    src = FileSource(dem, solar_dir, daymet_dir, twi=twi, zref_source=p.zref_source)
    table = CANONICAL
    st = table.prepare(src, p)
    _require_coverage(src, st, year)
    written: dict[str, Path] = {}
    for m, arrays in daily_arrays(
        src, year, months, params=p, formulas=table, static=st, progress=progress
    ):
        if on_month is not None:
            on_month(m, arrays)
        for k, path in _write(
            arrays, products, Path(out_dir), year, m, src.grid
        ).items():
            written[f"{k}_{_mon(m)}"] = path
    return written


# ------------------------------------------------------------- one year, end to end

#: Exit statuses of :func:`run_year`: 4 = an input was refused before computing
#: (DEM not in a projected CRS in metres, missing elevation.nc, Daymet or reference
#: elevation not covering every valid DEM cell).
EXIT_OK, EXIT_FAILED_CHECKS, EXIT_PROVENANCE, EXIT_BAD_INPUT = 0, 2, 3, 4


class InputError(ValueError):
    """An input the drivers refuse: computing with it would give wrong or partial
    results (refusing it changes no number a valid run writes)."""


@dataclass
class RunConfig:
    """One year of EEMT for the script CLIs (scripts/eemt_smoke_test.py,
    scripts/seaz_eemt_streaming.py, pinaleno/scripts/eemt_pinaleno_year.py)."""

    dem: Path
    solar_dir: Path
    daymet_dir: Path
    output_dir: Path
    year: int
    mode: str = "monthly"
    twi: Path | None = None
    params: Params = field(default_factory=Params)
    products: tuple[str, ...] = ("EEMT_Trad", "EEMT_Topo")
    force: bool = False
    skip_existing: bool = False
    label: str = ""


class ProvenanceMismatch(RuntimeError):
    """Existing outputs were made from other inputs, code or parameters."""


def _sha256(path: Path) -> str:
    import hashlib

    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 22), b""):
            h.update(chunk)
    return h.hexdigest()


#: Provenance sidecars a solar tree may carry: this lane's solar runners and the
#: pipeline's output tree (eemt_workflow.layout.PROVENANCE).
SOLAR_SIDECARS = ("solar_provenance.json", "eemt-provenance.json")


def _solar_digest(solar_dir: Path, year: int, mode: str) -> dict[str, Any]:
    """Identity of the solar inputs: every file read (path, size and modification
    time in ns), plus the tree's provenance sidecars when present.

    The modification time makes a recomputed raster of the same size count as a
    different input (a solar tree without a sidecar, e.g. one copied in by hand, is
    still told apart); a copy that does not keep mtimes is reported as different too,
    which fails closed (the run refuses and asks for ``--force``). File contents are
    not hashed: a daily year reads 1000+ grid-sized rasters.
    """
    import hashlib
    import json

    names = []
    for m in range(1, 13):
        for kind in (*S_TOPO_KINDS, "flat"):
            names.append(_solar_month_file(solar_dir, kind, year, m))
    if mode == "daily":
        names += [
            _solar_day_file(solar_dir, kind, d)
            for d in range(1, 366)
            for kind in S_TOPO_KINDS
        ]
    h = hashlib.sha256()
    for p in names:
        rel = p.relative_to(solar_dir)
        st = p.stat() if p.exists() else None
        size, mtime = (st.st_size, st.st_mtime_ns) if st else (-1, -1)
        h.update(f"{rel}\t{size}\t{mtime}\n".encode())
    sidecars = {}
    for name in SOLAR_SIDECARS:
        sc = Path(solar_dir) / name
        if sc.exists():
            try:
                sidecars[name] = json.loads(sc.read_text())
            except ValueError:
                sidecars[name] = {"sha256": _sha256(sc)}
    return {
        "files_sha256": h.hexdigest(),
        "solar_provenance": sidecars.get("solar_provenance.json"),
        "sidecars": sidecars,
    }


def provenance(cfg: RunConfig, twi_path: Path) -> dict[str, Any]:
    """What an output tree was made from: code, formulas, parameters, input hashes."""
    from eemt_workflow import __version__

    daymet = {
        v: _sha256(_daymet_file(cfg.daymet_dir, v, cfg.year))
        for v in ("tmin", "tmax", "prcp", "vp")
    }
    elev = Path(cfg.daymet_dir) / layout.DAYMET_ELEVATION_NAME
    if elev.exists():
        daymet["elevation"] = _sha256(elev)
    return {
        "schema": "eemt-run-provenance/1",
        "eemt_workflow": __version__,
        "git_sha": os.environ.get("EEMT_GIT_SHA", ""),
        "formulas": CANONICAL.name,
        "mode": cfg.mode,
        "year": int(cfg.year),
        "products": list(cfg.products),
        "params": cfg.params.as_dict(),
        "inputs": {
            "dem": _sha256(cfg.dem),
            "twi": _sha256(twi_path),
            "daymet": daymet,
            "solar": _solar_digest(cfg.solar_dir, cfg.year, cfg.mode),
        },
    }


def _expected_outputs(cfg: RunConfig) -> list[Path]:
    eemt_dir = Path(cfg.output_dir) / "eemt"
    out = [
        _product_file(eemt_dir, k, cfg.year, m)
        for k in cfg.products
        for m in range(1, 13)
    ]
    return out + [Path(cfg.output_dir) / f"monthly_stats_{cfg.year}.csv"]


def _twi_for(cfg: RunConfig, log: Callable[[str], None]) -> Path:
    """The TWI raster: given, or ``<output_dir>/inputs/twi.tif`` from
    :func:`eemt_workflow.twi.ensure_twi` (reused only for the same DEM and code)."""
    from eemt_workflow import twi

    if cfg.twi is not None:
        return Path(cfg.twi)
    path = Path(cfg.output_dir) / "inputs" / "twi.tif"
    log(f"TWI: {path}")
    return twi.ensure_twi(Path(cfg.dem), path)


def _check_provenance(cfg: RunConfig, prov: dict[str, Any]) -> bool:
    """True when complete, identical outputs exist (skip); raise on a mismatch or on
    outputs of unknown origin; False when the run should proceed."""
    import json

    mpath = Path(cfg.output_dir) / f"eemt_provenance_{cfg.year}.json"
    existing = [p for p in _expected_outputs(cfg) if p.exists()]
    if not mpath.exists():
        if existing and not cfg.force:
            raise ProvenanceMismatch(
                f"{len(existing)} output(s) for {cfg.year} exist in {cfg.output_dir} "
                f"without {mpath.name} (made by older code?); refusing to mix them "
                "with new results. Use another --output-dir or --force."
            )
        return False
    old = json.loads(mpath.read_text())
    same = {k: v for k, v in old.items() if k != "status"} == prov
    if not same and not cfg.force:
        diff = sorted(
            k
            for k in set(old) | set(prov)
            if k != "status" and old.get(k) != prov.get(k)
        )
        raise ProvenanceMismatch(
            f"outputs for {cfg.year} in {cfg.output_dir} were made with different "
            f"{', '.join(diff)}; use another --output-dir or --force to recompute"
        )
    complete = old.get("status") == "complete" and len(existing) == len(
        _expected_outputs(cfg)
    )
    return same and complete and cfg.skip_existing


def _stats(a: Array) -> tuple[float, float, float, float]:
    """Min, max, mean and sample standard deviation (ddof = 1, SDR-063 A:
    ``eemt_workflow.stats.variance``; NaN for one cell) over the finite cells."""
    v = a[np.isfinite(a)]
    if v.size == 0:
        return (np.nan, np.nan, np.nan, np.nan)
    sd = float(np.sqrt(variance(v, ddof=1, axis=None)))
    return (float(v.min()), float(v.max()), float(v.mean()), sd)


def _input_problem(cfg: RunConfig) -> str | None:
    """Why the year cannot start (``None`` when it can): checks that need no
    computation, made before the TWI or any output is written."""
    from eemt_workflow import raster

    problem = raster.metre_crs_problem(raster.info(cfg.dem).crs_wkt)
    if problem is not None:
        return (
            f"DEM {cfg.dem} {problem}; the slope, northness, NPP_topo and TWI use the "
            "cell size as metres. Reproject it to a projected CRS in metres (for "
            "example UTM) first"
        )
    elev = Path(cfg.daymet_dir) / layout.DAYMET_ELEVATION_NAME
    if cfg.params.zref_source == "daymet" and not elev.exists():
        return (
            f"{elev} not found. The reference elevation of the lapse adjustment is "
            "the Daymet cell elevation (--zref-source daymet, SDR-046 A), and only the "
            "single-pixel Daymet backend writes elevation.nc (windows of at most "
            f"{_max_single_pixel()} cells; the Earthdata files carry no elevation). "
            "Stage an elevation.nc covering this DEM, or pass --zref-source "
            "dem-block-mean (the DEM averaged over each Daymet cell, SDR-046 option B: "
            "an explicit fallback, not the approved option; the runners take "
            "EEMT_ZREF_SOURCE=dem-block-mean)"
        )
    return None


def _max_single_pixel() -> int:
    from eemt_workflow.daymet import MAX_SINGLE_PIXEL_CELLS

    return int(MAX_SINGLE_PIXEL_CELLS)


def run_year(cfg: RunConfig, *, log: Callable[[str], None] = print) -> int:
    """Compute, write and check one year; return the process exit status.

    Writes ``<output_dir>/eemt/<product>_<mon>_<year>.tif``,
    ``<output_dir>/monthly_stats_<year>.csv`` (units in the column names, SDR-040 A),
    ``<output_dir>/eemt_report_<year>.txt`` and the provenance record
    ``<output_dir>/eemt_provenance_<year>.json``. Exit status 0 when every check
    passes, 2 when a check fails, 3 when existing outputs have other provenance, 4
    when an input is refused (:data:`EXIT_BAD_INPUT`: a DEM not in a projected CRS
    in metres, no ``elevation.nc`` for ``--zref-source daymet``, or Daymet files or
    the reference elevation that do not cover every valid DEM cell).
    """
    import csv
    import json

    from eemt_core.equations import eemt_annual
    from eemt_core.qc import EEMT_QC_MAX, EEMT_QC_MIN, eemt_in_range

    if cfg.mode not in ("monthly", "daily"):
        raise ValueError("mode must be 'monthly' or 'daily'")
    refused = _input_problem(cfg)
    if refused is not None:
        log(f"ERROR: {cfg.year}: {refused}")
        return EXIT_BAD_INPUT
    out = Path(cfg.output_dir)
    out.mkdir(parents=True, exist_ok=True)
    twi_path = _twi_for(cfg, log)
    prov = provenance(cfg, twi_path)
    try:
        if _check_provenance(cfg, prov):
            log(f"{cfg.year}: up to date ({out})")
            return EXIT_OK
    except ProvenanceMismatch as exc:
        log(f"ERROR: {exc}")
        return EXIT_PROVENANCE
    p = cfg.params
    src = FileSource(
        cfg.dem, cfg.solar_dir, cfg.daymet_dir, twi=twi_path, zref_source=p.zref_source
    )
    table = CANONICAL  # looked up at call time
    st = table.prepare(src, p)
    valid = _valid(src, st)
    n_valid = int(valid.sum())
    uncovered = check_coverage(src, st, cfg.year)
    if uncovered:
        # Refused before the provenance record is touched: no record for a refused
        # year (so the recommended re-fetch and re-run works, also with
        # --skip-existing), and the record of earlier outputs stays as it was.
        log(
            f"ERROR: {cfg.year}: " + "; ".join(uncovered) + ". Fetch the Daymet files "
            "and elevation.nc for the window of this DEM plus the resampling buffer "
            "(eemt_workflow.daymet.window_for_grid) into one directory"
        )
        return EXIT_BAD_INPUT
    mpath = out / f"eemt_provenance_{cfg.year}.json"
    mpath.write_text(
        json.dumps({**prov, "status": "running"}, indent=1, sort_keys=True) + "\n"
    )
    if cfg.mode == "monthly":
        months: Iterable[tuple[int, dict[str, Array]]] = (
            (m, monthly_arrays(src, cfg.year, m, params=p, formulas=table, static=st))
            for m in range(1, 13)
        )
    else:
        months = daily_arrays(src, cfg.year, params=p, formulas=table, static=st)

    rows: list[list[str]] = []
    problems: list[str] = []
    annual: dict[str, Any] = {"Trad": 0.0, "Topo": 0.0}
    # Open owner point (no approved rule): where Daymet vp exceeds the lapse-cooled
    # saturation (VPD < 0) and radiation is small, Penman PET < 0 and the Budyko AET
    # (SDR-014 A: PET >= 0) is NaN, so EEMT_TOPO is NaN there (in daily mode for the
    # whole month). Counted and reported; it does not change the exit status.
    neg_pet_cells = np.zeros(src.shape, dtype=bool)
    neg_pet_cell_months = 0
    for m, a in months:
        _write(a, cfg.products, out / "eemt", cfg.year, m, src.grid)
        hole = (
            valid
            & np.isfinite(a["PET_Penman"])
            & np.isfinite(a["PPT"])
            & ~np.isfinite(a["AET"])
        )
        neg_pet_cells |= hole
        neg_pet_cell_months += int(np.count_nonzero(hole))
        for kind in ("Trad", "Topo"):
            e, pp, bb = a[f"EEMT_{kind}"], a[f"E_PPT_{kind}"], a[f"E_BIO_{kind}"]
            ok = np.isfinite(e)
            if not np.allclose(e[ok], (pp + bb)[ok], rtol=1e-12, atol=1e-12):
                problems.append(f"{_mon(m)}: EEMT_{kind} != E_PPT + E_BIO")
            if np.any(pp[ok] < 0) or np.any(bb[ok] < 0):
                problems.append(f"{_mon(m)}: negative energy term in EEMT_{kind}")
            if not ok[valid].any():
                problems.append(f"{_mon(m)}: no finite EEMT_{kind} on the valid DEM")
            elif kind == "Trad" and not ok[valid].all():
                # EEMT_Trad has no gradient term and no Penman branch: a NaN on a
                # valid cell means a missing input there.
                k = int(np.count_nonzero(valid & ~ok))
                problems.append(
                    f"{_mon(m)}: EEMT_Trad NaN on {k} of {n_valid} valid DEM cells"
                )
            # running annual total (eemt_annual of the months so far; one array)
            annual[kind] = eemt_annual(annual[kind], e, 0.0, 0.0)
        row = [
            _mon(m),
            *(
                f"{x:.4f}"
                for x in (np.nanmean(a["T_mean_loc"]), np.nanmean(a["T_mean_topo"]))
            ),
        ]
        for k in ("EEMT_Trad", "EEMT_Topo"):
            row += [f"{x:.4f}" for x in _stats(a[k])]
        row += [
            f"{np.nanmean(a[k]):.4f}"
            for k in (
                "NPP_Trad",
                "E_PPT_Trad",
                "E_BIO_Trad",
                "E_PPT_Topo",
                "E_BIO_Topo",
                "PPT",
                "PET_Hamon",
                "PET_Penman",
            )
        ]
        row += [f"{np.count_nonzero(np.isfinite(a['EEMT_Topo']) & valid)}"]
        rows.append(row)
        log(
            f"  {_mon(m)}: EEMT_Trad mean {np.nanmean(a['EEMT_Trad']):.4f}, "
            f"EEMT_Topo mean {np.nanmean(a['EEMT_Topo']):.4f} MJ m-2"
        )

    header = ["month", "t_mean_loc_degC", "t_mean_topo_degC"]
    for k in ("eemt_trad", "eemt_topo"):
        header += [f"{k}_{s}_MJ_m2" for s in ("min", "max", "mean", "std")]
    header += [
        "npp_trad_mean_g_m2",
        "e_ppt_trad_mean_MJ_m2",
        "e_bio_trad_mean_MJ_m2",
        "e_ppt_topo_mean_MJ_m2",
        "e_bio_topo_mean_MJ_m2",
        "ppt_mean_mm",
        "pet_hamon_mean_mm",
        "pet_penman_mean_mm",
        "eemt_topo_valid_cells",
    ]
    csv_path = out / f"monthly_stats_{cfg.year}.csv"
    with open(csv_path, "w", newline="") as f:
        w = csv.writer(f)
        w.writerow(header)
        w.writerows(rows)

    lines = [
        f"EEMT {cfg.label or 'run'} {cfg.year} ({cfg.mode} basis, canonical formulas)",
        f"DEM: {cfg.dem} ({src.shape[1]} x {src.shape[0]} cells, "
        f"{src.dx:g} x {src.dy:g} m); valid cells: {int(valid.sum())}",
        f"solar: {cfg.solar_dir}; daymet: {cfg.daymet_dir}; TWI: {twi_path}",
        f"parameters: {json.dumps(p.as_dict(), sort_keys=True)}",
        "",
    ]
    for k, v in annual.items():
        mn, mx, mean, sd = _stats(v)
        inr = eemt_in_range(v[valid])
        lines.append(
            f"annual EEMT_{k}: mean {mean:.3f}, min {mn:.3f}, max {mx:.3f} "
            f"MJ m-2 yr-1; {100.0 * np.mean(inr):.1f} % of valid cells in "
            f"the plausibility range [{EEMT_QC_MIN}, {EEMT_QC_MAX}]"
        )
    lines += ["", "checks (failures set exit status 2):"]
    lines += [f"  FAIL {x}" for x in problems] or [
        "  all passed: Daymet files and reference elevation cover every valid DEM "
        "cell; EEMT = E_PPT + E_BIO; energy terms >= 0; EEMT_Trad finite on every "
        "valid DEM cell; EEMT_Topo finite on part of the valid DEM in every month "
        "(its NaN cells are counted below and in eemt_topo_valid_cells)"
    ]
    topo_nan = int(np.count_nonzero(valid & ~np.isfinite(annual["Topo"])))
    neg_note = (
        f"Penman PET < 0 (Daymet vp above the lapse-cooled saturation) left AET and "
        f"EEMT_Topo NaN on {int(neg_pet_cells.sum())} valid cells "
        f"({neg_pet_cell_months} cell-months); no rule is approved for this case "
        "(open owner decision), so these cells are NaN in the annual EEMT_Topo"
    )
    lines += [
        "",
        "notes (do not change the exit status):",
        f"  {'WARN' if neg_pet_cell_months else 'ok'} {neg_note}",
        f"  {'WARN' if topo_nan else 'ok'} annual EEMT_Topo is NaN on {topo_nan} of "
        f"{n_valid} valid cells (the outer ring of the DEM has no Horn gradient; "
        "Penman PET < 0 as above); its statistics are over the other cells",
    ]
    if neg_pet_cell_months:
        log(f"WARNING: {cfg.year}: {neg_note}")
    (out / f"eemt_report_{cfg.year}.txt").write_text("\n".join(lines) + "\n")
    mpath.write_text(
        json.dumps(
            {**prov, "status": "complete" if not problems else "failed-checks"},
            indent=1,
            sort_keys=True,
        )
        + "\n"
    )
    mean_trad = _stats(annual["Trad"])[2]
    mean_topo = _stats(annual["Topo"])[2]
    log(
        f"{cfg.year}: EEMT_Trad mean={mean_trad:.3f}, EEMT_Topo mean={mean_topo:.3f} "
        f"MJ m-2 yr-1" + (f"; {len(problems)} check(s) FAILED" if problems else "")
    )
    return EXIT_FAILED_CHECKS if problems else EXIT_OK


def add_cli_arguments(ap: Any, *, default_mode: str) -> None:
    """The common command line of the three EEMT script CLIs."""
    ap.add_argument("--dem", type=Path, required=True, help="DEM GeoTIFF (projected)")
    ap.add_argument(
        "--solar-dir",
        type=Path,
        required=True,
        help="r.sun outputs in the pipeline layout (global/, flat/)",
    )
    ap.add_argument(
        "--daymet-dir",
        type=Path,
        required=True,
        help="{var}_{year}.nc and elevation.nc (eemt_workflow.daymet)",
    )
    ap.add_argument("--output-dir", type=Path, required=True)
    ap.add_argument("--year", type=int, required=True)
    ap.add_argument(
        "--twi",
        type=Path,
        default=None,
        help="TWI raster on the DEM grid (default: computed, SDR-016 A)",
    )
    ap.add_argument("--mode", choices=("monthly", "daily"), default=default_mode)
    ap.add_argument(
        "--lapse-rate",
        type=float,
        default=LAPSE_RATE_DEFAULT,
        help="degC per m (SDR-010 C)",
    )
    ap.add_argument("--albedo", type=float, default=0.2)
    ap.add_argument("--wind", type=float, default=5.0, help="m/s (SDR-048 A)")
    ap.add_argument(
        "--zref-source",
        choices=("daymet", "dem-block-mean"),
        default="daymet",
        help="reference elevation (SDR-046 A: daymet)",
    )
    ap.add_argument("--label", default="", help="dataset name for the report")
    ap.add_argument(
        "--skip-existing",
        action="store_true",
        help="exit 0 if this year's outputs exist with the same provenance",
    )
    ap.add_argument(
        "--force",
        action="store_true",
        help="recompute even if existing outputs have another provenance",
    )
    ap.add_argument("--quiet", "-q", action="store_true")
    ap.add_argument("--daily", action="store_true", help="same as --mode daily")
    for gone in ("--per-year-output", "--keep-cache"):
        ap.add_argument(
            gone,
            action="store_true",
            help="removed: pass --output-dir per year (no Daymet cache)",
        )


def config_from_args(args: Any) -> RunConfig:
    """A :class:`RunConfig` from :func:`add_cli_arguments` results."""
    for name, flag in (
        ("per_year_output", "--per-year-output"),
        ("keep_cache", "--keep-cache"),
    ):
        if getattr(args, name, False):
            raise SystemExit(
                f"{flag} was removed: pass --output-dir per year; there "
                "is no Daymet cache any more"
            )
    mode = "daily" if getattr(args, "daily", False) else args.mode
    return RunConfig(
        dem=args.dem,
        solar_dir=args.solar_dir,
        daymet_dir=args.daymet_dir,
        output_dir=args.output_dir,
        year=args.year,
        mode=mode,
        twi=args.twi,
        params=Params(
            lapse_rate=args.lapse_rate,
            albedo=args.albedo,
            wind_m_s=args.wind,
            zref_source=args.zref_source,
        ),
        force=args.force,
        skip_existing=args.skip_existing,
        label=args.label,
    )


def cli_main(
    argv: Sequence[str] | None, *, prog: str, description: str, default_mode: str
) -> int:
    """argparse + :func:`run_year` for the script CLIs."""
    import argparse

    ap = argparse.ArgumentParser(prog=prog, description=description)
    add_cli_arguments(ap, default_mode=default_mode)
    args = ap.parse_args(argv)
    cfg = config_from_args(args)

    def log(msg: str) -> None:
        if not args.quiet or msg.startswith(("ERROR", f"{cfg.year}:")):
            print(msg, flush=True)

    return run_year(cfg, log=log)
