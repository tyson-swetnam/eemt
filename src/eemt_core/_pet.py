# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""EEMT core: potential evapotranspiration equations (see equations/registry.toml).

Hamon (EEMT_TRAD): the Haith and Shoemaker form ``2.1 H^2 e_s / (T + 273.2)`` in
mm day-1, quadratic in the astronomical day length (SDR-007 B, SDR-028 A, SDR-042 B),
times the days of the period. Penman (EEMT_TOPO): the supplement's combination equation
with ``r_s = 0`` made unit-consistent (SDR-008 A): energies are totals per period in
J m-2, the ventilation term is multiplied by the seconds in the period, pressures are in
kPa, ``r_a`` has the squared logarithm, ``R_n = max(0, (1 - alpha) S + L_n)`` with
``L_n = -R_nl`` (SDR-008h S), ``G = 0`` (SDR-051 S). The freezing rule of SDR-068 A
(PET = 0 when the mean temperature is at or below 0 degC) is applied to PET itself.

Each function is the Lean kernel named in its docstring
(``lean4-verification/EEMTKernel/Pet.lean``, namespace ``EEMT``), written with the same
operations in the same order, so that rows marked ``exact`` in
``equations/refvec/pet.json`` agree bit for bit. Branches use the kernel's comparison; a
NaN in any input gives NaN (the Lean ``Float`` kernel would take the ``else`` branch).
"""

from __future__ import annotations

from typing import NamedTuple

import numpy as np
from numpy.typing import ArrayLike, NDArray

from eemt_core._arrays import value
from eemt_core._registry import equation

__all__ = [
    "HamonPet",
    "PenmanPet",
    "aero_resistance_open_water",
    "energy_to_water_depth",
    "equilibrium_evaporation",
    "hamon_daily",
    "hamon_haith_shoemaker",
    "hamon_period",
    "net_longwave_fao56",
    "net_radiation",
    "net_shortwave_radiation",
    "penman_aerodynamic_term",
    "penman_combination",
    "pet_topo_period",
    "sat_vapour_density",
]

Float = float | NDArray[np.floating]

#: Latent heat of vaporisation [J kg-1] (2.45 MJ kg-1, supplement p.3).
LAMBDA_J_KG = 2.45e6
#: Specific heat of moist air [J kg-1 K-1] (supplement p.3: 1.013e-3 MJ kg-1 degC-1).
CP_J_KG_K = 1013.0
#: Stefan-Boltzmann constant [MJ K-4 m-2 day-1] (FAO-56 Eq. 39 legend).
SIGMA_MJ_K4_M2_DAY = 4.903e-9


def _a(x: ArrayLike) -> Float:
    """``x`` as a NumPy value; 0-d inputs become NumPy scalars.

    A whole multi-output result (``HamonPet``, ``SunriseSunset``, ...) raises
    ``TypeError`` instead of becoming an extra leading axis.
    """
    return value(x)


def _zero_where(cond: ArrayLike, value: Float, *inputs: Float) -> Float:
    """``0.0`` where ``cond`` holds, else ``value``; NaN wherever an input is NaN.

    ``cond`` is the kernel's own comparison (for example ``T <= 0``), which is false for
    NaN, so the kernel would silently return the formula or 0. The core contract asks
    for NaN instead, whatever the branch.
    """
    out = np.where(cond, 0.0, value)
    missing = np.zeros(np.shape(out), dtype=bool)
    for x in inputs:
        missing = missing | np.isnan(x)
    return np.where(missing, np.nan, out)[()]


# --- Hamon --------------------------------------------------------------------------


@equation("pet.sat_vapour_density")
def sat_vapour_density(e_mb: ArrayLike, t_degc: ArrayLike) -> Float:
    """Saturated water-vapour density ``216.7 e_mb / (T + 273.3)`` [g m-3].

    Args:
        e_mb: saturation vapour pressure [hPa].
        t_degc: air temperature [degC]; ``T > -273.3``.

    Source: Lu et al. 2005 doi:10.1111/j.1752-1688.2005.tb03759.x Appendix A p.631.
    Lean: ``EEMT.satVapourDensity``.
    """
    return 216.7 * _a(e_mb) / (_a(t_degc) + 273.3)


@equation("pet.hamon_daily")
def hamon_daily(d_h: ArrayLike, e_s_kpa: ArrayLike, t_degc: ArrayLike) -> Float:
    """Linear Hamon PET as the legacy code implements it [mm day-1] (not adopted).

    ``29.8 D e_s / (T + 273.2)`` where ``e_s > 0``, else 0. SDR-007 B replaces it with
    :func:`hamon_haith_shoemaker`; this row is kept as a reference form.

    Args:
        d_h: hours of daylight in the day [h].
        e_s_kpa: saturation vapour pressure [kPa].
        t_degc: period mean air temperature [degC].

    Source: the page cited at eemt/eemt/reemt.sh:146 ('E_p = 29.8 N es(t)/(t + 273.2)').
    Lean: ``EEMT.hamonDaily``.
    """
    d, es, t = _a(d_h), _a(e_s_kpa), _a(t_degc)
    value = 29.8 * d * es / (t + 273.2)
    return _zero_where(es <= 0.0, value, d, es, t)


class HamonPet(NamedTuple):
    """Hamon PET [mm day-1]: the formula, and with the SDR-068 A freezing rule."""

    pet_mm_day: Float
    pet_sdr068_mm_day: Float


@equation("pet.hamon_1961_haith_shoemaker")
def hamon_haith_shoemaker(
    h_h: ArrayLike, e_s_kpa: ArrayLike, t_degc: ArrayLike
) -> HamonPet:
    """Hamon PET in the Haith and Shoemaker form, the published EEMT_TRAD method.

    ``PET_H = 2.1 H^2 e_s / (T + 273.2)`` [mm day-1] (SDR-007 B, SDR-042 B), and the
    approved pipeline value with the freezing rule: 0 when ``T <= 0`` degC (SDR-068 A).

    Args:
        h_h: astronomical day length ``H`` for the month and latitude [h] (SDR-028 A;
            :func:`eemt_core.equations.day_length`), not r.sun insolation time.
        e_s_kpa: mean saturation vapour pressure [kPa], unguarded (SDR-044 A, 17.27 per
            SDR-047 A).
        t_degc: mean locally modified temperature ``T_i`` [degC].

    Returns:
        ``HamonPet(pet_mm_day, pet_sdr068_mm_day)``.

    Source: Rasmussen et al. 2015 VZJ doi:10.2136/vzj2014.07.0102, Supplemental Material
    p.2 Eq. 8 (unit after Haith and Shoemaker 1987 via LOICZ).
    Lean: ``EEMT.hamonHaithShoemaker``, ``EEMT.petHamon``.
    """
    h, es, t = _a(h_h), _a(e_s_kpa), _a(t_degc)
    value = 2.1 * (h * h) * es / (t + 273.2)
    return HamonPet(value, _zero_where(t <= 0.0, value, h, es, t))


@equation("pet.hamon_period")
def hamon_period(n_days: ArrayLike, pet_mm_day: ArrayLike) -> Float:
    """Hamon PET over a period: ``n_days`` times a daily value [mm per period].

    With monthly climate the daily value is taken at the period-mean inputs (SDR-007 B);
    this replaces the legacy factor 10.

    Source: LOICZ Hamon section (page cited at eemt/eemt/reemt.sh:147).
    Lean: ``EEMT.hamonPeriod``.
    """
    return _a(n_days) * _a(pet_mm_day)


# --- Aerodynamic resistance ---------------------------------------------------------


@equation("pet.aero_resistance_open_water")
def aero_resistance_open_water(
    z_m_m: ArrayLike, z_0_m: ArrayLike, u_z_m_s: ArrayLike
) -> Float:
    """Aerodynamic resistance over open water [s m-1].

    ``r_a = 4.72 [ln(z_m/z_0)]^2 / (1 + 0.536 U_z)``.

    Result in s m-1; squared logarithm (SDR-008b A).

    Args:
        z_m_m: measurement height ``z_m`` [m] (published 2 m).
        z_0_m: roughness length ``z_0`` [m] (published 0.00137 m).
        u_z_m_s: wind speed at ``z_m`` [m s-1] (default 5 per SDR-048 A).

    Source: Rasmussen et al. 2015 VZJ Supplemental Material p.3 Eq. 3.
    Lean: ``EEMT.aeroResistanceOpenWater``.
    """
    log_ratio = np.log(_a(z_m_m) / _a(z_0_m))
    return 4.72 * (log_ratio * log_ratio) / (1.0 + 0.536 * _a(u_z_m_s))


# --- Radiation ----------------------------------------------------------------------


@equation("pet.net_shortwave_radiation")
def net_shortwave_radiation(s_mj_m2: ArrayLike, albedo: ArrayLike) -> Float:
    """Net shortwave radiation ``(1 - alpha) S`` (same unit as ``S``, SDR-008h S).

    Source: Rasmussen et al. 2015 VZJ Supplemental Material p.2 (text under Eq. 2).
    Lean: ``EEMT.netShortwave``.
    """
    return (1.0 - _a(albedo)) * _a(s_mj_m2)


@equation("pet.net_longwave_fao56")
def net_longwave_fao56(
    t_max_k: ArrayLike, t_min_k: ArrayLike, e_a_kpa: ArrayLike, rs_rso: ArrayLike
) -> Float:
    """Net outgoing longwave radiation, FAO-56 Eq. 39 [MJ m-2 day-1].

    ``R_nl = sigma (Tx^4 + Tn^4)/2 (0.34 - 0.14 sqrt(e_a)) (1.35 R_s/R_so - 0.35)``
    with ``sigma = 4.903e-9`` MJ K-4 m-2 day-1 and ``R_s/R_so`` limited to at most 1
    inside the function, as FAO-56 requires. A daily rate: a period total is ``n R_nl``.

    Args:
        t_max_k, t_min_k: maximum and minimum air temperature [K].
        e_a_kpa: actual vapour pressure [kPa], ``>= 0``.
        rs_rso: relative shortwave radiation ``R_s/R_so`` [1].

    Source: Allen et al. 1998, FAO-56 ch. 3 Eq. 39. Lean: ``EEMT.netLongwaveFao``.
    """
    tx, tn, ratio = _a(t_max_k), _a(t_min_k), _a(rs_rso)
    temp_term = SIGMA_MJ_K4_M2_DAY * (
        ((tx * tx) * (tx * tx) + (tn * tn) * (tn * tn)) / 2.0
    )
    humidity_term = 0.34 - 0.14 * np.sqrt(_a(e_a_kpa))
    cloud_term = 1.35 * np.where(1.0 < ratio, 1.0, ratio)[()] - 0.35
    return temp_term * humidity_term * cloud_term


@equation("pet.net_radiation")
def net_radiation(s_mj_m2: ArrayLike, albedo: ArrayLike, l_n_mj_m2: ArrayLike) -> Float:
    """Net radiation ``R_n = max(0, S (1 - alpha) + L_n)`` (SDR-008h S).

    Args:
        s_mj_m2: incoming shortwave total ``S`` per period [MJ m-2].
        albedo: surface albedo ``alpha`` [1].
        l_n_mj_m2: signed net longwave ``L_n = -R_nl`` per period [MJ m-2] (negative is
            a net loss; a daily FAO-56 rate must first be multiplied by the days).

    Returns:
        ``R_n`` [MJ m-2 per period], set to 0 where negative (part of the published
        method).

    Source: Rasmussen et al. 2015 VZJ Supplemental Material p.2-3.
    Lean: ``EEMT.netRadiation``.
    """
    x = net_shortwave_radiation(s_mj_m2, albedo) + _a(l_n_mj_m2)
    return np.where(x < 0.0, 0.0, x)[()]


# --- Penman combination -------------------------------------------------------------


@equation("pet.equilibrium_evaporation")
def equilibrium_evaporation(
    delta_kpa_k: ArrayLike, gamma_kpa_k: ArrayLike, rn_g_j_m2: ArrayLike
) -> Float:
    """Radiation term of the Penman eq., ``Delta (R_n - G) / (lambda (Delta + gamma))``.

    Result in kg m-2 (= mm) per period; ``lambda = 2.45e6`` J kg-1 (SDR-008a S).

    Args:
        delta_kpa_k: slope of the saturation curve ``Delta`` [kPa K-1].
        gamma_kpa_k: psychrometric constant ``gamma`` [kPa K-1].
        rn_g_j_m2: available energy ``R_n - G`` per period [J m-2].

    Source: Finch and Hall 2001, Eq. 16 p.19 (first term). Lean:
    ``EEMT.equilibriumEvaporation``.
    """
    d = _a(delta_kpa_k)
    return d * _a(rn_g_j_m2) / (LAMBDA_J_KG * (d + _a(gamma_kpa_k)))


@equation("pet.penman_aerodynamic_term")
def penman_aerodynamic_term(
    rho_a_kg_m3: ArrayLike,
    vpd_kpa: ArrayLike,
    tau_s: ArrayLike,
    r_a_s_m: ArrayLike,
    delta_kpa_k: ArrayLike,
    gamma_kpa_k: ArrayLike,
) -> Float:
    """Ventilation term ``rho_a c_p (e_s - e_a) tau / (r_a lambda (Delta + gamma))``.

    Result in kg m-2 (= mm) per period; ``c_p = 1013`` J kg-1 K-1, ``lambda = 2.45e6``
    J kg-1, deficit in kPa (SDR-008e A), ``tau`` the seconds in the period (SDR-008f A).

    Source: Penman combination equation, second term (registry source ``WikiPenman``).
    Lean: ``EEMT.penmanAerodynamicTerm``.
    """
    num = _a(rho_a_kg_m3) * CP_J_KG_K * _a(vpd_kpa) * _a(tau_s)
    return num / (_a(r_a_s_m) * LAMBDA_J_KG * (_a(delta_kpa_k) + _a(gamma_kpa_k)))


def _penman(
    delta: Float,
    gamma: Float,
    rn_g: Float,
    rho_a: Float,
    vpd: Float,
    tau: Float,
    r_a: Float,
) -> Float:
    """``EEMT.penmanCombination``: ``E_eq + E_a``."""
    return equilibrium_evaporation(delta, gamma, rn_g) + penman_aerodynamic_term(
        rho_a, vpd, tau, r_a, delta, gamma
    )


class PenmanPet(NamedTuple):
    """Penman PET per period [kg m-2 = mm]: formula, and with the SDR-068 A rule."""

    pet_kg_m2: Float
    pet_sdr068_kg_m2: Float


@equation("pet.penman_combination")
def penman_combination(
    delta_kpa_k: ArrayLike,
    gamma_kpa_k: ArrayLike,
    rn_g_j_m2: ArrayLike,
    rho_a_kg_m3: ArrayLike,
    vpd_kpa: ArrayLike,
    tau_s: ArrayLike,
    r_a_s_m: ArrayLike,
    t_mean_degc: ArrayLike,
) -> PenmanPet:
    """Penman combination (``r_s = 0``) potential evaporation over a period (SDR-008 A).

    Both outputs are NaN where ``t_mean_degc`` is NaN, though the first does not use it.

    ``PET = [Delta (R_n - G) + rho_a c_p VPD tau / r_a] / (lambda (Delta + gamma))``
    in kg m-2 (= mm) per period, and the approved value with the freezing rule: 0 when
    the step's mean air temperature is at or below 0 degC (SDR-068 A).

    Args:
        delta_kpa_k: ``Delta`` [kPa K-1]. gamma_kpa_k: ``gamma`` [kPa K-1].
        rn_g_j_m2: ``R_n - G`` per period [J m-2]. rho_a_kg_m3: air density [kg m-3].
        vpd_kpa: ``e_s - e_a`` [kPa]. tau_s: seconds in the period [s].
        r_a_s_m: aerodynamic resistance [s m-1]. t_mean_degc: mean temperature [degC].

    Returns:
        ``PenmanPet(pet_kg_m2, pet_sdr068_kg_m2)``.

    Source: Rasmussen et al. 2015 VZJ Supplemental Material p.2 Eqs. 1-2.
    Lean: ``EEMT.penmanCombination``, ``EEMT.petPenman``.
    """
    args = [
        _a(x)
        for x in (
            delta_kpa_k,
            gamma_kpa_k,
            rn_g_j_m2,
            rho_a_kg_m3,
            vpd_kpa,
            tau_s,
            r_a_s_m,
        )
    ]
    t = _a(t_mean_degc)
    value = _penman(*args)
    # The formula does not use T; NaN where T is missing keeps one validity mask.
    raw = np.where(np.isnan(t), np.nan, value)[()]
    return PenmanPet(raw, _zero_where(t <= 0.0, value, t, *args))


@equation("pet.pet_topo_period")
def pet_topo_period(
    n_days: ArrayLike,
    s_mj_m2: ArrayLike,
    albedo: ArrayLike,
    t_max_k: ArrayLike,
    t_min_k: ArrayLike,
    e_a_kpa: ArrayLike,
    rs_rso: ArrayLike,
    t_mean_degc: ArrayLike,
    delta_kpa_k: ArrayLike,
    gamma_kpa_k: ArrayLike,
    rho_a_kg_m3: ArrayLike,
    vpd_kpa: ArrayLike,
    r_a_s_m: ArrayLike,
) -> Float:
    """Approved PET_topo of one period of ``n`` days [kg m-2 = mm per period].

    ``R_n = max(0, (1 - alpha) S - n R_nl)`` in MJ m-2 per period (``R_nl`` from
    :func:`net_longwave_fao56`, a daily rate), converted once to J m-2 (``x 1e6``,
    ``G = 0``), with ``tau = 86400 n`` s, into the Penman combination with the SDR-068 A
    freezing rule (SDR-008 A, SDR-008h S, SDR-051 S).

    Args:
        n_days: days in the period. s_mj_m2: r.sun shortwave total [MJ m-2 per period].
        albedo: [1]. t_max_k, t_min_k: [K] (FAO-56 Eq. 39). e_a_kpa: [kPa].
        rs_rso: ``R_s/R_so`` [1], limited to 1 inside Eq. 39. t_mean_degc: period mean
        [degC]. delta_kpa_k, gamma_kpa_k: [kPa K-1]. rho_a_kg_m3: [kg m-3].
        vpd_kpa: [kPa]. r_a_s_m: [s m-1].

    Source: Rasmussen et al. 2015 VZJ Supplemental Material p.2 Eqs. 1-2; FAO-56 Eq. 39.
    Lean: ``EEMT.petTopoPeriod``.
    """
    n = _a(n_days)
    r_nl = net_longwave_fao56(t_max_k, t_min_k, e_a_kpa, rs_rso)
    r_n = net_radiation(s_mj_m2, albedo, 0.0 - n * r_nl)
    t = _a(t_mean_degc)
    rest = [_a(x) for x in (delta_kpa_k, gamma_kpa_k, rho_a_kg_m3, vpd_kpa, r_a_s_m)]
    delta, gamma, rho_a, vpd, r_a = rest
    value = _penman(delta, gamma, 1.0e6 * r_n, rho_a, vpd, 86400.0 * n, r_a)
    inputs = (
        n,
        _a(s_mj_m2),
        _a(albedo),
        _a(t_max_k),
        _a(t_min_k),
        _a(e_a_kpa),
        _a(rs_rso),
    )
    return _zero_where(t <= 0.0, value, t, *inputs, *rest)


@equation("pet.energy_to_water_depth")
def energy_to_water_depth(e_j_m2: ArrayLike) -> Float:
    """Equivalent depth of evaporated water ``h = E / lambda`` [mm = kg m-2].

    ``lambda = 2.45e6`` J kg-1; 1 kg m-2 of water is 1 mm (SDR-038 A), so
    1 MJ m-2 maps to 0.408 mm.

    Args:
        e_j_m2: energy total per area [J m-2].

    Source: Allen et al. 1998, FAO-56 ch. 3 Eq. 20 (text) and Box 8.
    Lean: ``EEMT.energyToWaterDepth``.
    """
    return _a(e_j_m2) / LAMBDA_J_KG
