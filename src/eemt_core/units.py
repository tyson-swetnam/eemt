# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""EEMT core: unit conversions (registry family ``time``, see equations/registry.toml).

Energy (Wh, J, MJ; SDR-022 A, SDR-040 A), time (seconds in a period of days, 365-day
reporting year; SDR-023 A), water depth and mass (1 mm of water = 1 kg m-2; SDR-038 A),
pressure (Pa, hPa, kPa; SDR-008 A), temperature (degC to K; SDR-006 A) and Daymet day
length (SDR-007 B). Each function is the Lean kernel named in its docstring
(``lean4-verification/EEMTKernel/Time.lean``, namespace ``EEMT.Time``) with the same
operations in the same order, so the vectors in ``equations/refvec/time.json`` that are
marked ``exact`` agree bit for bit. Constants are the SI definitions (BIPM SI Brochure,
9th ed. v4.01, Tables 7 and 8).
"""

from __future__ import annotations

import numpy as np
from numpy.typing import ArrayLike, NDArray

from eemt_core._arrays import value
from eemt_core._registry import equation

__all__ = [
    "celsius_to_kelvin",
    "dayl_to_hours",
    "depth_mm_to_kg_m2",
    "depth_per_period_to_rate",
    "flux_to_period_energy_mj",
    "g_to_kg",
    "j_to_mj",
    "mm_to_m",
    "pa_to_hpa",
    "pa_to_kpa",
    "period_total_to_flux",
    "seconds_per_days",
    "wh_to_j",
    "wh_to_mj",
]

Float = float | NDArray[np.floating]

#: Seconds in a day (SI Brochure Table 8).
SECONDS_PER_DAY = 86400.0
#: Density of liquid water used for depth/mass conversions [kg m-3] (SDR-038 A).
RHO_WATER_KG_M3 = 1000.0


def _a(x: ArrayLike) -> Float:
    """``x`` as a NumPy value; 0-d inputs become NumPy scalars.

    A whole multi-output result (``HamonPet``, ``SunriseSunset``, ...) raises
    ``TypeError`` instead of becoming an extra leading axis.
    """
    return value(x)


@equation("time.seconds_per_period")
def seconds_per_days(n_days: ArrayLike) -> Float:
    """Seconds in a period of ``n`` days, ``tau = 86400 n`` [s].

    The SI defines the day (86 400 s) but no year; the year length (365 d for the
    Daymet calendar) is a stated convention (SDR-023 A).

    Source: BIPM SI Brochure 9th ed. v4.01, Table 8 p.140.
    Lean: ``EEMT.Time.secondsPerDays``.
    """
    return SECONDS_PER_DAY * _a(n_days)


@equation("time.period_total_to_flux")
def period_total_to_flux(x_total: ArrayLike, n_days: ArrayLike) -> Float:
    """Mean flux density from a period total, ``phi = X / (86400 n)`` [U s-1].

    Args:
        x_total: total over the period (e.g. kg m-2 per month).
        n_days: days in the period, ``> 0``.

    Source: Rasmussen et al. 2015 VZJ doi:10.2136/vzj2014.07.0102 p.3 (rates per
    second). Lean: ``EEMT.Time.periodTotalToFlux``.
    """
    return _a(x_total) / seconds_per_days(n_days)


@equation("time.j_to_mj")
def j_to_mj(e_j: ArrayLike) -> Float:
    """Joules to megajoules, ``E / 10^6``.

    Source: SI Brochure Table 7 (mega = 10^6). Lean: ``EEMT.Time.jToMJ``.
    """
    return _a(e_j) / 1000000.0


@equation("time.flux_to_period_energy")
def flux_to_period_energy_mj(phi_w_m2: ArrayLike, n_days: ArrayLike) -> Float:
    """Energy flux density to period energy, ``E = Phi 86400 n / 10^6`` [MJ m-2].

    For a 365-day year the factor is 31.536 MJ m-2 yr-1 per W m-2 (SDR-023 A).

    Args:
        phi_w_m2: mean flux density over the period [W m-2].
        n_days: days in the period (365 for the reporting year, ``D_m`` for a month).

    Source: SI Brochure Table 4 (W = J/s) and Table 8.
    Lean: ``EEMT.Time.fluxToPeriodEnergyMJ``.
    """
    return j_to_mj(_a(phi_w_m2) * seconds_per_days(n_days))


@equation("time.wh_to_j")
def wh_to_j(e_wh: ArrayLike) -> Float:
    """Watt-hours to joules, ``3600 E`` (e.g. Wh m-2 to J m-2; SDR-022 A).

    Source: SI Brochure Table 8 (1 h = 3600 s). Lean: ``EEMT.Time.whToJ``.
    """
    return 3600.0 * _a(e_wh)


@equation("time.wh_to_mj")
def wh_to_mj(e_wh: ArrayLike) -> Float:
    """Watt-hours to megajoules, ``0.0036 E`` (the documented one-step form; SDR-022 A).

    Source: SI Brochure Tables 7 and 8. Lean: ``EEMT.Time.whToMJ``.
    """
    return 0.0036 * _a(e_wh)


@equation("time.mm_to_m")
def mm_to_m(h_mm: ArrayLike) -> Float:
    """Millimetres to metres, ``h / 1000``.

    Source: SI Brochure Table 7 (milli = 10^-3). Lean: ``EEMT.Time.mmToM``.
    """
    return _a(h_mm) / 1000.0


@equation("time.depth_to_areal_mass")
def depth_mm_to_kg_m2(rho_w_kg_m3: ArrayLike, h_mm: ArrayLike) -> Float:
    """Water depth to mass per unit area, ``m_A = rho_w h_mm / 1000`` [kg m-2].

    With ``rho_w = 1000`` kg m-3 (:data:`RHO_WATER_KG_M3`, SDR-038 A) 1 mm of water is
    1 kg m-2.

    Args:
        rho_w_kg_m3: density of water [kg m-3].
        h_mm: depth of liquid water [mm].

    Source: Rasmussen et al. 2015 VZJ p.7. Lean: ``EEMT.Time.depthMmToArealMass``.
    """
    return _a(rho_w_kg_m3) * mm_to_m(h_mm)


@equation("time.g_to_kg")
def g_to_kg(m_g: ArrayLike) -> Float:
    """Grams to kilograms, ``m / 1000`` (e.g. NPP g m-2 to kg m-2; SDR-003 A).

    Source: SI Brochure ch. 3 p.139 with Table 7. Lean: ``EEMT.Time.gToKg``.
    """
    return _a(m_g) / 1000.0


@equation("time.pa_to_kpa")
def pa_to_kpa(p_pa: ArrayLike) -> Float:
    """Pascals to kilopascals, ``p / 1000`` (SDR-008 A).

    Source: SI Brochure Table 7 (kilo = 10^3). Lean: ``EEMT.Climate.paToKPa`` (the
    kernel shared with ``climate.vapour_pressure_actual_daymet``).
    """
    return _a(p_pa) / 1000.0


@equation("time.pa_to_hpa")
def pa_to_hpa(p_pa: ArrayLike) -> Float:
    """Pascals to hectopascals (millibars), ``p / 100`` (SDR-008 A).

    Source: SI Brochure Table 7 (hecto = 10^2). Lean: ``EEMT.Time.paToHPa``.
    """
    return _a(p_pa) / 100.0


@equation("time.celsius_to_kelvin")
def celsius_to_kelvin(t_degc: ArrayLike) -> Float:
    """Celsius temperature to thermodynamic temperature, ``T = t + 273.15`` [K].

    Source: SI Brochure section 2.3.1 p.129 (T0 = 273.15 K). Lean:
    ``EEMT.Time.celsiusToKelvin``.
    """
    return _a(t_degc) + 273.15


@equation("time.daymet_dayl_hours")
def dayl_to_hours(dayl_s: ArrayLike) -> Float:
    """Daymet day length to daylight hours per day, ``H = dayl / 3600`` [h d-1].

    Args:
        dayl_s: Daymet ``dayl`` [s d-1], in [0, 86400].

    Source: Daymet V4 R1 User Guide doi:10.3334/ORNLDAAC/2129 p.3 Table 1; SI Table 8.
    Lean: ``EEMT.Time.daylToHours``.
    """
    return _a(dayl_s) / 3600.0


@equation("time.depth_per_period_to_rate")
def depth_per_period_to_rate(h_mm: ArrayLike, n_days: ArrayLike) -> Float:
    """Water depth per period to a depth rate, ``q = (h / 1000) / (86400 n)`` [m s-1].

    The paper's unit for W, AET, F and the PET labels (SDR-042 B); composed from
    :func:`mm_to_m` and :func:`period_total_to_flux`.

    Args:
        h_mm: depth accumulated over the period [mm].
        n_days: days in the period, ``> 0``.

    Source: Rasmussen et al. 2015 VZJ p.7. Lean: ``EEMT.Time.depthPerPeriodToRate``.
    """
    return period_total_to_flux(mm_to_m(h_mm), n_days)
