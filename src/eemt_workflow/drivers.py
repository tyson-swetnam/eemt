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

* ``solar_dir/global/monthly[_leap]/total_sun_{mon}_sum.tif``: S_topo [Wh m-2 month-1]
  (r.sun beam + diffuse with cast shadows on the real slope and aspect, SDR-009 A);
* ``solar_dir/flat/monthly[_leap]/flat_total_sun_{mon}_sum.tif``: S_flat, the same on a
  flat surface (slope = aspect = 0, ``-p``);
* ``solar_dir/global/daily/total_sun_day_{d}.tif`` (daily driver);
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
    solar_index,
    svp_slope_exp_fit,
    topo_temperature,
    vapour_pressure_deficit,
)
from eemt_core.terrain import horn_gradient, northness
from eemt_core.units import celsius_to_kelvin, j_to_mj, wh_to_mj

Array = NDArray[np.float64]

__all__ = [
    "CANONICAL",
    "MONTHS",
    "PRODUCTS",
    "Canonical",
    "FileSource",
    "Formulas",
    "MemorySource",
    "Params",
    "Source",
    "daily_arrays",
    "daily_streaming",
    "daymet_path",
    "monthly",
    "monthly_arrays",
    "output_path",
    "solar_day_path",
    "solar_month_path",
]

#: Month names of the file layout.
MONTHS = (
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


def _mon(month: int) -> str:
    if not 1 <= int(month) <= 12:
        raise ValueError(f"month must be 1..12, got {month}")
    return MONTHS[int(month) - 1]


_SOLAR_MONTH = {
    "total": ("global", "total_sun_{mon}_sum.tif"),
    "hours": ("global", "hours_sun_{mon}_sum.tif"),
    "flat": ("flat", "flat_total_sun_{mon}_sum.tif"),
}
_SOLAR_DAY = {
    "total": ("global", "total_sun_day_{d}.tif"),
    "hours": ("global", "hours_sun_day_{d}.tif"),
    "flat": ("flat", "flat_total_sun_day_{d}.tif"),
}


def solar_month_path(solar_dir: Path, kind: str, year: int, month: int) -> Path:
    """Monthly solar sum of ``kind`` (total, hours, flat); leap years read
    ``monthly_leap`` (SDR-018 A)."""
    top, name = _SOLAR_MONTH[kind]
    sub = "monthly_leap" if bool(is_leap_year(int(year))) else "monthly"
    return Path(solar_dir) / top / sub / name.format(mon=_mon(month))


def solar_day_path(solar_dir: Path, kind: str, yday: int) -> Path:
    """Daily r.sun output of ``kind`` for r.sun day = Daymet yday (SDR-018 A)."""
    if not 1 <= int(yday) <= 365:
        raise ValueError("yday must be in 1..365")
    top, name = _SOLAR_DAY[kind]
    return Path(solar_dir) / top / "daily" / name.format(d=int(yday))


def daymet_path(daymet_dir: Path, var: str, year: int) -> Path:
    return Path(daymet_dir) / f"{var}_{int(year)}.nc"


def output_path(out_dir: Path, product: str, year: int, month: int) -> Path:
    return Path(out_dir) / f"{product}_{_mon(month)}_{int(year)}.tif"


# --------------------------------------------------------------------------- inputs


class Source(Protocol):
    """Inputs on the DEM grid (float64, NaN as nodata)."""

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
                daymet_path(self.daymet_dir, var, year), var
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

    def solar_month(self, kind: str, year: int, month: int) -> Array:
        return self._read(solar_month_path(self.solar_dir, kind, year, month))

    def solar_day(self, kind: str, yday: int) -> Array:
        return self._read(solar_day_path(self.solar_dir, kind, yday))


@dataclass
class MemorySource:
    """Inputs given as arrays already on the DEM grid (tests, characterisation).

    ``daily[var]`` holds 365 days of each Daymet variable and ``solar_daily[kind]`` 365
    days of each solar kind; monthly values are aggregated from them with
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
        cal = int(daymet_calendar(int(year)))
        return np.asarray(monthly_sum(cal, self.solar_daily[kind], int(month)))

    def solar_day(self, kind: str, yday: int) -> Array:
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
                s_i = solar_index(src.solar_month("total", year, month), s_flat)
            # SDR-009 A: NULL where the flat sum is 0 (polar night)
            st["_cache"][key] = np.where(s_flat == 0.0, np.nan, s_i)
        return st["_cache"][key]

    def _period(
        self,
        st: dict[str, Any],
        p: Params,
        *,
        n_days: float,
        h: Array,
        s_i: Array,
        s_topo_wh: Array,
        tmin: Array,
        tmax: Array,
        prcp: Array,
        vp: Array,
    ) -> dict[str, Array]:
        z, zref = st["z"], st["zref"]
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
            st["gamma"],
            air_density(st["p_atm"], tmean_topo),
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
        }
        out["AET"] = aet_budyko(prcp, pet_pm)
        npp_topo_p = annual_rate_to_period(
            st["npp_topo_annual"], n_days, DAYMET_YEAR_DAYS
        )
        e_bio_o = e_bio(npp_topo_p)
        out["NPP_Topo"] = npp_topo_p
        out["E_BIO_Topo"] = j_to_mj(e_bio_o)
        if st["alpha"] is not None:
            e_ppt_o = e_ppt(redistributed_flux(st["alpha"], p_eff), delta_t(tmean_topo))
            out["E_PPT_Topo"] = j_to_mj(e_ppt_o)
            out["EEMT_Topo"] = eemt(e_ppt_o, e_bio_o)
        return {k: np.asarray(v, dtype=np.float64) for k, v in out.items()}

    # -- periods -------------------------------------------------------------------

    def month(
        self, src: Source, st: dict[str, Any], year: int, month: int, p: Params
    ) -> dict[str, Array]:
        cal = int(daymet_calendar(year))
        with np.errstate(invalid="ignore", divide="ignore"):
            return self._period(
                st,
                p,
                n_days=float(month_days(cal, month)),
                h=self._h_month(st, year, month),
                s_i=self._s_i(src, st, year, month),
                s_topo_wh=src.solar_month("total", year, month),
                tmin=src.daymet_month("tmin", year, month),
                tmax=src.daymet_month("tmax", year, month),
                prcp=src.daymet_month("prcp", year, month),
                vp=src.daymet_month("vp", year, month),
            )

    def day(
        self, src: Source, st: dict[str, Any], year: int, yday: int, p: Params
    ) -> dict[str, Array]:
        from eemt_workflow.dem import daylight_hours

        cal = int(daymet_calendar(year))
        month = int(doy_to_month(cal, yday))
        with np.errstate(invalid="ignore", divide="ignore"):
            return self._period(
                st,
                p,
                n_days=1.0,
                h=daylight_hours(st["lat"], yday),
                s_i=self._s_i(src, st, year, month),  # monthly S_i (SDR-009 A)
                s_topo_wh=src.solar_day("total", yday),
                tmin=src.daymet_day("tmin", year, yday),
                tmax=src.daymet_day("tmax", year, yday),
                prcp=src.daymet_day("prcp", year, yday),
                vp=src.daymet_day("vp", year, yday),
            )


#: The approved formula table.
CANONICAL: Formulas = Canonical()


# --------------------------------------------------------------------------- driver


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
) -> dict[str, Array]:
    """All products of one month from monthly inputs (NaN outside the valid cells)."""
    p = params or Params()
    st = static if static is not None else formulas.prepare(src, p)
    out = formulas.month(src, st, int(year), int(month), p)
    return _masked(out, _valid(src, st))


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
) -> Iterator[tuple[int, dict[str, Array]]]:
    """Yield ``(month, products)`` for each month, computed day by day on the Daymet
    calendar of ``year`` (Daymet day d pairs with r.sun day d, SDR-018 A) and folded
    into monthly sums (means for ``formulas.daily_means``)."""
    p = params or Params()
    st = static if static is not None else formulas.prepare(src, p)
    valid = _valid(src, st)
    cal = int(daymet_calendar(int(year)))
    done = 0
    for m in months:
        first, last = month_ranges(cal, int(m))
        fold = _MonthFold(formulas.daily_means)
        for d in range(int(first), int(last) + 1):
            fold.add(formulas.day(src, st, int(year), d, p))
            done += 1
            if progress is not None:
                progress(done, 365)
        yield int(m), _masked(fold.result(int(month_days(cal, int(m)))), valid)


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
        k: raster.write(output_path(out_dir, k, year, month), arrays[k], grid)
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
    arrays = monthly_arrays(src, year, month, params=p)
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
    written: dict[str, Path] = {}
    for m, arrays in daily_arrays(src, year, months, params=p, progress=progress):
        if on_month is not None:
            on_month(m, arrays)
        for k, path in _write(
            arrays, products, Path(out_dir), year, m, src.grid
        ).items():
            written[f"{k}_{_mon(m)}"] = path
    return written
