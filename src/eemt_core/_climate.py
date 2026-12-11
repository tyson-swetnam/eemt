# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""EEMT core: climate equations (see equations/registry.toml).

Air temperature (lapse rate, solar term, topographic temperature), vapour pressure
(FAO-56 Tetens form with 17.27, SDR-047 A, in kPa throughout, SDR-008e A), and the
atmospheric terms of the Penman chain (pressure, psychrometric constant, air density,
latent heat, slope of the saturation curve).

Each function is the Lean kernel named in its docstring
(``lean4-verification/EEMTKernel/Climate.lean``, namespace ``EEMT.Climate``), written
with the same operations in the same order, so that rows marked ``exact`` in
``equations/refvec/climate.json`` agree bit for bit. Units: temperatures degC,
elevations m, pressures kPa, lapse rates degC m-1, energies MJ kg-1.
"""

from __future__ import annotations

from typing import NamedTuple

import numpy as np
from numpy.typing import ArrayLike, NDArray

from eemt_core._arrays import floats, out, value
from eemt_core._registry import equation

__all__ = [
    "LatentHeat",
    "actual_vapour_pressure_from_rh",
    "actual_vapour_pressure_from_tmin",
    "air_density",
    "atmospheric_pressure",
    "latent_heat_vaporisation",
    "lapse_adjust",
    "mean_saturation_vapour_pressure",
    "mean_temperature",
    "pa_to_kpa",
    "psychrometric_constant",
    "s_topo",
    "saturation_vapour_pressure",
    "solar_index",
    "solar_temperature_term",
    "svp_slope",
    "svp_slope_exp_fit",
    "topo_temperature",
    "vapour_pressure_deficit",
]

Float = float | NDArray[np.floating]

#: Default lapse rate [degC m-1] (SDR-010 C: supplied per run; this is the default).
LAPSE_RATE_DEFAULT = 0.00649
#: Latent heat of vaporisation [MJ kg-1] (supplement p.3; FAO-56).
LATENT_HEAT_MJ_KG = 2.45


def _a(x: ArrayLike) -> Float:
    """``x`` as a NumPy value; 0-d inputs become NumPy scalars.

    A whole multi-output result (``HamonPet``, ``SunriseSunset``, ...) raises
    ``TypeError`` instead of becoming an extra leading axis.
    """
    return value(x)


# --- Temperature ---------------------------------------------------------------------


@equation("climate.lapse_adjust")
def lapse_adjust(
    gamma_degc_per_m: ArrayLike,
    t_ref_degc: ArrayLike,
    z_ref_m: ArrayLike,
    z_m: ArrayLike,
) -> Float:
    """Lapse-rate adjustment of air temperature: ``T_loc = T_ref - Gamma (z - z_ref)``.

    Args:
        gamma_degc_per_m: lapse rate ``Gamma`` [degC m-1], supplied per run (SDR-010 C;
            default :data:`LAPSE_RATE_DEFAULT` = 0.00649).
        t_ref_degc: reference temperature ``T_ref`` [degC] (e.g. the Daymet cell value).
        z_ref_m: reference elevation ``z_ref`` [m].
        z_m: local elevation ``z`` [m].

    Returns:
        ``T_loc`` [degC].

    Source: Rasmussen et al. 2015 VZJ doi:10.2136/vzj2014.07.0102 Eq. 6, p. 6 (first two
    terms). Lean: ``EEMT.Climate.lapseAdjust``.
    """
    return _a(t_ref_degc) - _a(gamma_degc_per_m) * (_a(z_m) - _a(z_ref_m))


@equation("climate.mean_temperature")
def mean_temperature(t_min_degc: ArrayLike, t_max_degc: ArrayLike) -> Float:
    """Mean air temperature ``(T_min + T_max) / 2`` [degC].

    Source: FAO-56 ch. 3 Eq. 9 and the sentence before it; VZJ 2015 p. 7.
    Lean: ``EEMT.Climate.meanTemp``.
    """
    return (_a(t_min_degc) + _a(t_max_degc)) / 2.0


@equation("climate.s_topo")
def s_topo(beam_wh_m2: ArrayLike, diffuse_wh_m2: ArrayLike) -> Float:
    """Topographic shortwave radiation ``S_topo = S_beam + S_diffuse`` [Wh m-2 per
    period], the numerator of :func:`solar_index` (SDR-009 A).

    The two terms are r.sun ``beam_rad`` and ``diff_rad`` on the real slope and aspect
    with cast shadows, summed over the same period (the pipeline's ``beam_sun`` and
    ``diff_sun`` files). r.sun ``glob_rad`` is not S_topo: it adds the ground-reflected
    part ``alb gh (1 - cos slope)/2`` (OSGeo/grass@8.5.0 raster/r.sun/rsunlib.c:573,
    main.c:2003-2004), which SDR-009 A excludes.

    Args:
        beam_wh_m2: beam (direct) irradiation on the terrain, shadows on [Wh m-2 per
            period].
        diffuse_wh_m2: diffuse irradiation on the terrain, same period and unit.

    Returns:
        ``S_topo`` in the unit of the inputs. No clip; NaN propagates.

    Source: Rasmussen et al. 2015, VZJ doi:10.2136/vzj2014.07.0102, p. 6 ('Total
    incoming shortwave solar radiation (direct and diffuse)'), with the r.sun
    components and horizon shading of SDR-009 A. Lean: none yet (registry row
    climate.s_topo, lean status planned).
    """
    b, d = floats(beam_wh_m2, diffuse_wh_m2)
    return out(b + d)


@equation("climate.solar_index")
def solar_index(s_topo_wh_m2: ArrayLike, s_flat_wh_m2: ArrayLike) -> Float:
    """Solar index ``S_i = S_topo / S_flat`` [1] (SDR-009 A).

    Args:
        s_topo_wh_m2: period sum of beam + diffuse radiation on the terrain (shadows on)
            [Wh m-2 per period].
        s_flat_wh_m2: the same sum over a flat surface (slope = aspect = 0, ``-p``),
            same period and unit.

    Returns:
        ``S_i`` (dimensionless). No clip. Where ``S_flat = 0`` (polar night) the
        quotient is outside the domain and is IEEE ``inf``/``NaN``; the caller masks
        it (SDR-009 A: NULL where the flat sum is 0).

    Source: VZJ 2015 p. 6, section 'Solar Radiation'. Lean: ``EEMT.Climate.solarIndex``.
    """
    return _a(s_topo_wh_m2) / _a(s_flat_wh_m2)


@equation("climate.solar_temperature_term")
def solar_temperature_term(
    c_degc: ArrayLike, s_i: ArrayLike, lai: ArrayLike, lai_max: ArrayLike
) -> Float:
    """Topographic solar term ``Delta T_S = C (S - 1/S)(1 - LAI/LAI_max)`` [degC].

    Args:
        c_degc: constant ``C`` [degC] (1 in the source).
        s_i: solar index ``S_i > 0`` [1].
        lai: leaf area index ``LAI`` [m2 m-2]; 0 gives the EEMT_TOPO form.
        lai_max: ``LAI_max > 0`` [m2 m-2] (10 in the source).

    Source: VZJ 2015 Eq. 6, p. 6 (solar/LAI term), p. 7 (``C = 1``). SDR-009 A.
    Lean: ``EEMT.Climate.solarTerm``.
    """
    s = _a(s_i)
    inv_diff = s - 1.0 / s
    lai_factor = 1.0 - _a(lai) / _a(lai_max)
    return _a(c_degc) * inv_diff * lai_factor


@equation("climate.topo_temperature")
def topo_temperature(
    gamma_degc_per_m: ArrayLike,
    c_degc: ArrayLike,
    t_b_degc: ArrayLike,
    z_b_m: ArrayLike,
    z_m: ArrayLike,
    s_i: ArrayLike,
    lai: ArrayLike,
    lai_max: ArrayLike,
) -> Float:
    """Topographically modified air temperature (VZJ Eq. 6) [degC].

    ``T_i = T_b - Gamma (z - z_b) + C (S_i - 1/S_i)(1 - LAI/LAI_max)``: the sum of
    :func:`lapse_adjust` and :func:`solar_temperature_term`. The source applies it to
    T_max; T_min takes the lapse term only (VZJ p. 7).

    Args:
        gamma_degc_per_m: lapse rate per metre (``T_lapse / 1000``) [degC m-1].
        c_degc: ``C`` [degC]. t_b_degc: base temperature [degC].
        z_b_m: base elevation [m]. z_m: local elevation [m].
        s_i: solar index [1]. lai, lai_max: leaf area index and its maximum [m2 m-2].

    Source: VZJ 2015 doi:10.2136/vzj2014.07.0102 Eq. 6, p. 6; application rules p. 7.
    Lean: ``EEMT.Climate.topoTemp``.
    """
    return lapse_adjust(
        gamma_degc_per_m, t_b_degc, z_b_m, z_m
    ) + solar_temperature_term(c_degc, s_i, lai, lai_max)


# --- Vapour pressure (kPa) ----------------------------------------------------------


def _svp(t: Float) -> Float:
    """``0.6108 exp(17.27 T / (T + 237.3))`` [kPa] (``EEMT.Climate.svp``)."""
    return 0.6108 * np.exp(17.27 * t / (t + 237.3))


@equation("climate.svp_tetens")
def saturation_vapour_pressure(t_degc: ArrayLike) -> Float:
    """Saturation vapour pressure over water ``e0(T)`` [kPa], unguarded.

    ``e0(T) = 0.6108 exp(17.27 T / (T + 237.3))`` with the FAO-56 coefficient 17.27
    (SDR-047 A; the supplement's printed 12.27 is a typographical error) and no freezing
    branch (SDR-044 A: any 'no PET at or below freezing' rule acts on PET itself).

    Domain: ``T > -237.3`` degC (working range [-60, 60]).

    Source: Allen et al. 1998, FAO-56 ch. 3 Eq. 11. Lean: ``EEMT.Climate.svp``.
    """
    return _svp(_a(t_degc))


@equation("climate.svp_mean")
def mean_saturation_vapour_pressure(
    t_min_degc: ArrayLike, t_max_degc: ArrayLike
) -> Float:
    """Mean saturation vapour pressure ``e_s = (e0(T_max) + e0(T_min)) / 2`` [kPa].

    Unguarded (SDR-044 A). Not ``e0(T_mean)``, which FAO-56 notes underestimates.

    Source: Rasmussen et al. 2015 VZJ Supplemental Material p.2 (text after Eq. 8);
    FAO-56 Eq. 12. Lean: ``EEMT.Climate.svpMean``.
    """
    return (_svp(_a(t_max_degc)) + _svp(_a(t_min_degc))) / 2.0


@equation("climate.vapour_pressure_actual_tmin")
def actual_vapour_pressure_from_tmin(t_min_degc: ArrayLike) -> Float:
    """Actual vapour pressure from the minimum temperature, ``e_a = e0(T_min)`` [kPa].

    The dew-point proxy (SDR-008c A); FAO-56 notes it holds where the air is near
    saturation at sunrise.

    Source: FAO-56 ch. 3 Eq. 48. Lean: ``EEMT.Climate.vapourPressureFromTmin``.
    """
    return _svp(_a(t_min_degc))


@equation("climate.vapour_pressure_actual_daymet")
def pa_to_kpa(vp_pa: ArrayLike) -> Float:
    """Actual vapour pressure from the Daymet ``vp`` field: ``e_a = vp / 1000`` [kPa].

    Daymet delivers ``vp`` in Pa (SDR-008i A). Nodata sentinels (-9999) are masked to
    NaN at the I/O boundary before this function.

    Source: Daymet V4 R1 single-pixel output header, column 'vp (Pa)',
    doi:10.3334/ORNLDAAC/2129. Lean: ``EEMT.Climate.paToKPa``.
    """
    return _a(vp_pa) / 1000.0


@equation("climate.vpd")
def vapour_pressure_deficit(e_s_kpa: ArrayLike, e_a_kpa: ArrayLike) -> Float:
    """Vapour pressure deficit ``VPD = e_s - e_a`` [kPa]. No clip.

    Source: FAO-56 ch. 3, section 'Vapour pressure deficit (es - ea)'.
    Lean: ``EEMT.Climate.vpd``.
    """
    return _a(e_s_kpa) - _a(e_a_kpa)


@equation("climate.vapour_pressure_actual_rh")
def actual_vapour_pressure_from_rh(rh_percent: ArrayLike, e_s_kpa: ArrayLike) -> Float:
    """Actual vapour pressure from relative humidity, ``e_a = (RH / 100) e_s`` [kPa].

    The published EEMT_TOPO method, with ``RH`` from monthly elevation regressions of
    station data and ``e_s`` from :func:`mean_saturation_vapour_pressure`. No clip of
    ``RH`` to [0, 100].

    Source: Rasmussen et al. 2015 VZJ Supplemental Material p.3.
    Lean: ``EEMT.Climate.eaFromRh``.
    """
    return _a(rh_percent) / 100.0 * _a(e_s_kpa)


@equation("climate.svp_slope")
def svp_slope(t_degc: ArrayLike) -> Float:
    """Slope of the saturation vapour pressure curve (FAO-56 Eq. 13) [kPa K-1].

    ``Delta = 4098 e0(T) / (T + 237.3)^2``. Documented form; the approved pipeline slope
    is :func:`svp_slope_exp_fit` (SDR-045 S).

    Source: FAO-56 ch. 3 Eq. 13. Lean: ``EEMT.Climate.svpSlope``.
    """
    t = _a(t_degc)
    return 4098.0 * _svp(t) / ((t + 237.3) * (t + 237.3))


@equation("climate.svp_slope_exp_fit")
def svp_slope_exp_fit(t_degc: ArrayLike) -> Float:
    """Slope of the saturation curve, the published exponential fit [kPa K-1].

    ``Delta = 0.04145 exp(0.06088 T)`` at the mean air temperature (SDR-045 S, the
    pipeline form).

    Source: Rasmussen et al. 2015 VZJ Supplemental Material p.3.
    Lean: ``EEMT.Climate.svpSlopeFit``.
    """
    return 0.04145 * np.exp(0.06088 * _a(t_degc))


# --- Atmosphere ----------------------------------------------------------------------


@equation("climate.pressure_fao56")
def atmospheric_pressure(z_m: ArrayLike) -> Float:
    """Atmospheric pressure ``P = 101.3 ((293 - 0.0065 z)/293)^5.26`` [kPa].

    SDR-008g A (lapse constant 0.0065, not the legacy 0.00649). Domain:
    ``z < 45076.9`` m (positive base); ``z`` is the elevation [m].

    Source: FAO-56 ch. 3 Eq. 7. Lean: ``EEMT.Climate.pressureFao``.
    """
    return 101.3 * np.power((293.0 - 0.0065 * _a(z_m)) / 293.0, 5.26)


@equation("climate.psychrometric_constant")
def psychrometric_constant(p_kpa: ArrayLike) -> Float:
    """Psychrometric constant ``gamma = c_p P / (epsilon lambda)`` [kPa K-1].

    SDR-008a S; ``P`` in kPa.

    ``c_p = 1.013e-3`` MJ kg-1 K-1, ``epsilon = 0.622``, ``lambda = 2.45`` MJ kg-1.

    Source: Rasmussen et al. 2015 VZJ Supplemental Material p.3.
    Lean: ``EEMT.Climate.psychro``.
    """
    return 0.001013 * _a(p_kpa) / (0.622 * LATENT_HEAT_MJ_KG)


@equation("climate.air_density")
def air_density(p_kpa: ArrayLike, t_degc: ArrayLike) -> Float:
    """Mean air density ``rho_a = 3.486 P / (1.01 (T + 273))`` [kg m-3] (SDR-008d A).

    Args:
        p_kpa: air pressure ``P`` [kPa] (e.g. :func:`atmospheric_pressure`).
        t_degc: air temperature ``T`` [degC]; virtual temperature ``1.01 (T + 273)`` K.

    Source: FAO-56 Annex 3 Eqs. 3-5 and 3-7. Lean: ``EEMT.Climate.airDensity``.
    """
    return 3.486 * _a(p_kpa) / (1.01 * (_a(t_degc) + 273.0))


class LatentHeat(NamedTuple):
    """Latent heat of vaporisation [MJ kg-1] in the two forms of the row."""

    #: The constant 2.45 MJ kg-1 (the published method and the pipeline form).
    lambda_MJ_kg: Float
    #: The linear alternative ``2.501 - 0.002361 T`` (FAO-56 Annex 3 Eq. 3-1).
    lambda_linear_MJ_kg: Float


@equation("climate.latent_heat_vaporisation")
def latent_heat_vaporisation(t_degc: ArrayLike) -> LatentHeat:
    """Latent heat of vaporisation at ``T`` [MJ kg-1]: constant and linear forms.

    Returns ``LatentHeat(lambda_MJ_kg, lambda_linear_MJ_kg)``: the constant
    ``lambda = 2.45`` (used by the psychrometric constant and the Penman chain), shaped
    like ``T`` and NaN where ``T`` is NaN, and the linear form
    ``lambda(T) = 2.501 - 0.002361 T``.

    Source: Rasmussen et al. 2015 VZJ Supplemental Material p.3 (2.45 MJ kg-1, after
    Shuttleworth 1993); FAO-56 Annex 3 Eq. 3-1 (linear form).
    Lean: ``EEMT.Climate.latentHeat``, ``EEMT.Climate.latentHeatLinear``.
    """
    t = _a(t_degc)
    const = np.full(np.shape(t), LATENT_HEAT_MJ_KG, dtype=np.result_type(t, 1.0))
    const[np.isnan(t)] = np.nan
    return LatentHeat(const[()], 2.501 - 0.002361 * t)
