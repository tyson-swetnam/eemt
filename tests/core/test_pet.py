# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""Properties of the pet rows (registry ``property`` lists) on their domains, including
the SDR-068 A freezing rule and the SDR-008 unit handoff of PET_topo. Closeness
tolerances only absorb floating-point rounding of statements proved over the reals."""

from __future__ import annotations

import numpy as np
import pytest
from hypothesis import assume, given, settings
from hypothesis import strategies as st

from eemt_core.equations import (
    aero_resistance_open_water,
    energy_to_water_depth,
    equilibrium_evaporation,
    hamon_daily,
    hamon_haith_shoemaker,
    hamon_period,
    net_longwave_fao56,
    net_radiation,
    net_shortwave_radiation,
    penman_aerodynamic_term,
    penman_combination,
    pet_topo_period,
    sat_vapour_density,
)

pytestmark = pytest.mark.property
PROP = settings(deadline=None, max_examples=200)

H = st.floats(0.0, 24.0)
ES = st.floats(0.0, 20.0)
T = st.floats(-60.0, 60.0)
ALBEDO = st.floats(0.0, 1.0)
DELTA = st.floats(0.0, 1.0)
GAMMA = st.floats(0.03, 0.08)
RHO = st.floats(0.5, 1.5)
VPD = st.floats(0.0, 10.0)
RA = st.floats(1.0, 1000.0)
TAU = st.floats(0.0, 2678400.0)
RNG = st.floats(0.0, 2.0e9)
TK = st.floats(233.15, 333.15)


def close(a: float, b: float, rel: float = 1e-12, abs_: float = 1e-12) -> bool:
    return abs(a - b) <= abs_ + rel * abs(b)


# --- Hamon -------------------------------------------------------------------------


@PROP
@given(H, ES, T)
def test_hamon_hs_nonnegative_and_freezing_rule(h: float, es: float, t: float) -> None:
    raw, approved = hamon_haith_shoemaker(h, es, t)
    assert raw >= 0.0 and approved >= 0.0
    if t <= 0.0:
        assert approved == 0.0
    else:
        assert approved == raw


@PROP
@given(H, H, st.floats(1e-3, 20.0), st.floats(0.0, 60.0))
def test_hamon_hs_increasing_in_daylight(
    h1: float, h2: float, es: float, t: float
) -> None:
    assume(h1 < h2)
    assert hamon_haith_shoemaker(h1, es, t)[0] <= hamon_haith_shoemaker(h2, es, t)[0]


@PROP
@given(st.floats(1e-3, 24.0), st.floats(1e-3, 20.0), T)
def test_hamon_quadratic_vs_linear_ratio(h: float, es: float, t: float) -> None:
    # hamonHaithShoemaker / hamonDaily = 2.1 H / 29.8 on the active branch (e_s > 0)
    ratio = hamon_haith_shoemaker(h, es, t)[0] / hamon_daily(h, es, t)
    assert close(ratio, 2.1 * h / 29.8, rel=1e-13, abs_=0.0)


@PROP
@given(H, ES, T)
def test_hamon_daily_limits(d: float, es: float, t: float) -> None:
    assert hamon_daily(d, es, t) >= 0.0
    assert hamon_daily(0.0, es, t) == 0.0
    assert hamon_daily(d, 0.0, t) == 0.0


@PROP
@given(st.floats(0.0, 100.0), st.floats(1.0, 31.0))
def test_hamon_period(x: float, n: float) -> None:
    assert hamon_period(1.0, x) == x
    assert hamon_period(n, x) == n * x


@PROP
@given(st.lists(st.floats(0.0, 24.0), min_size=1, max_size=31), ES, st.floats(-60, 60))
def test_hamon_monthly_input_never_exceeds_daily_sum(
    hs: list[float], es: float, t: float
) -> None:
    # Cauchy-Schwarz: n * f(mean H) <= sum f(H_i) for the quadratic kernel
    n = float(len(hs))
    mean_h = sum(hs) / n
    approx = hamon_period(n, hamon_haith_shoemaker(mean_h, es, t)[0])
    total = sum(float(hamon_haith_shoemaker(h, es, t)[0]) for h in hs)
    assert approx <= total * (1 + 1e-12) + 1e-12


def test_sat_vapour_density() -> None:
    # 216.7 e / (T + 273.3); e0(20 degC) = 23.38 hPa -> 17.28 g m-3
    assert close(sat_vapour_density(23.383, 20.0), 216.7 * 23.383 / 293.3, rel=1e-15)
    assert sat_vapour_density(0.0, 20.0) == 0.0


# --- aerodynamic resistance --------------------------------------------------------


@PROP
@given(st.floats(0.5, 10.0), st.floats(1e-4, 0.1), st.floats(0.0, 20.0))
def test_aero_resistance_bounds(zm: float, z0: float, u: float) -> None:
    assume(zm > z0)
    ra = aero_resistance_open_water(zm, z0, u)
    ln2 = np.log(zm / z0) ** 2
    assert 0.0 < ra <= 4.72 * ln2 * (1 + 1e-15)
    assert close(aero_resistance_open_water(zm, z0, 0.0), 4.72 * ln2, rel=1e-15)


@PROP
@given(st.floats(0.0, 20.0), st.floats(0.0, 20.0))
def test_aero_resistance_decreasing_in_wind(u1: float, u2: float) -> None:
    assume(u1 < u2)
    assert aero_resistance_open_water(2.0, 0.00137, u2) <= aero_resistance_open_water(
        2.0, 0.00137, u1
    )


def test_aero_resistance_published() -> None:
    # supplement p.3 parameters with U = 5 m s-1: 68.09 s m-1 (squared log, SDR-008b A)
    assert round(float(aero_resistance_open_water(2.0, 0.00137, 5.0)), 2) == 68.09


# --- radiation ---------------------------------------------------------------------


@PROP
@given(st.floats(0.0, 1500.0), ALBEDO)
def test_net_shortwave(s: float, a: float) -> None:
    r = net_shortwave_radiation(s, a)
    assert 0.0 <= r <= s
    assert net_shortwave_radiation(s, 0.0) == s


@PROP
@given(TK, TK, st.floats(0.0, 5.0), st.floats(1.0, 3.0))
def test_net_longwave_ratio_limited(tx: float, tn: float, ea: float, r: float) -> None:
    assert net_longwave_fao56(tx, tn, ea, r) == net_longwave_fao56(tx, tn, ea, 1.0)


@PROP
@given(TK, TK, st.floats(0.0, 5.89), st.floats(0.26, 1.0))
def test_net_longwave_positive(tx: float, tn: float, ea: float, r: float) -> None:
    # e_a < (0.34/0.14)^2 = 5.898 and R_s/R_so > 0.35/1.35 = 0.2593
    assert net_longwave_fao56(tx, tn, ea, r) > 0.0


def test_net_longwave_fao56_example_11() -> None:
    # FAO-56 Example 11 inputs (Tmax 25.1, Tmin 19.1 degC, ea 2.1 kPa, Rs/Rso 0.8)
    rnl = net_longwave_fao56(25.1 + 273.16, 19.1 + 273.16, 2.1, 0.8)
    assert round(float(rnl), 1) == 3.7


@PROP
@given(st.floats(0.0, 1000.0), ALBEDO, st.floats(-500.0, 0.0))
def test_net_radiation_bounds(s: float, a: float, ln: float) -> None:
    rn = net_radiation(s, a, ln)
    assert 0.0 <= rn <= s
    assert net_radiation(s, 0.0, 0.0) == s


def test_net_radiation_clamp_witness() -> None:
    assert net_radiation(1.0, 0.2, -2.0) == 0.0


# --- Penman ------------------------------------------------------------------------


@PROP
@given(DELTA, GAMMA, RNG)
def test_equilibrium_bounds(d: float, g: float, rn: float) -> None:
    e = equilibrium_evaporation(d, g, rn)
    assert 0.0 <= e <= rn / 2.45e6 * (1 + 1e-15)


@PROP
@given(RHO, VPD, TAU, RA, DELTA, GAMMA)
def test_aerodynamic_term(
    rho: float, vpd: float, tau: float, ra: float, d: float, g: float
) -> None:
    assert penman_aerodynamic_term(rho, vpd, tau, ra, d, g) >= 0.0
    assert penman_aerodynamic_term(rho, 0.0, tau, ra, d, g) == 0.0
    assert close(
        penman_aerodynamic_term(rho, vpd, 2.0 * tau, ra, d, g),
        2.0 * penman_aerodynamic_term(rho, vpd, tau, ra, d, g),
        rel=1e-15,
        abs_=1e-300,  # subnormal tau loses digits
    )


@PROP
@given(DELTA, GAMMA, RNG, RHO, VPD, TAU, RA, T)
def test_penman_combination(
    d: float,
    g: float,
    rn: float,
    rho: float,
    vpd: float,
    tau: float,
    ra: float,
    t: float,
) -> None:
    raw, approved = penman_combination(d, g, rn, rho, vpd, tau, ra, t)
    assert raw == equilibrium_evaporation(d, g, rn) + penman_aerodynamic_term(
        rho, vpd, tau, ra, d, g
    )
    assert raw >= 0.0
    assert approved == (0.0 if t <= 0.0 else raw)
    one_fraction = (d * rn + rho * 1013.0 * vpd * tau / ra) / (2.45e6 * (d + g))
    assert close(raw, one_fraction, rel=1e-12, abs_=1e-12)
    if vpd == 0.0:
        assert raw == equilibrium_evaporation(d, g, rn)


@PROP
@given(
    st.floats(1.0, 31.0),
    st.floats(0.0, 1500.0),
    ALBEDO,
    TK,
    TK,
    st.floats(0.0, 6.0),
    st.floats(0.25, 1.5),
    T,
    DELTA,
    GAMMA,
    RHO,
    VPD,
    RA,
)
def test_pet_topo_period_composition(
    n: float,
    s: float,
    a: float,
    tx: float,
    tn: float,
    ea: float,
    r: float,
    t: float,
    d: float,
    g: float,
    rho: float,
    vpd: float,
    ra: float,
) -> None:
    pet = pet_topo_period(n, s, a, tx, tn, ea, r, t, d, g, rho, vpd, ra)
    assert pet >= 0.0
    rn_mj = net_radiation(s, a, 0.0 - n * net_longwave_fao56(tx, tn, ea, r))
    _, expected = penman_combination(d, g, 1.0e6 * rn_mj, rho, vpd, 86400.0 * n, ra, t)
    assert pet == expected
    if t <= 0.0:
        assert pet == 0.0


def test_energy_to_water_depth() -> None:
    # FAO-56 Eq. 20: 1 MJ m-2 is 0.408 mm of evaporated water
    assert round(float(energy_to_water_depth(1.0e6)), 3) == 0.408
    assert energy_to_water_depth(2.45e6) == 1.0


def test_freezing_rule_masks_nan_temperature() -> None:
    t = np.array([np.nan, -1.0, 1.0])
    raw, approved = penman_combination(0.1, 0.06, 1e8, 1.2, 1.0, 86400.0, 68.0, t)
    assert np.isnan(raw[0]) and np.isnan(approved[0])
    assert approved[1] == 0.0 and approved[2] == raw[2] > 0.0
    raw_h, approved_h = hamon_haith_shoemaker(12.0, 2.0, t)
    assert np.isnan(raw_h[0]) and np.isnan(approved_h[0]) and approved_h[1] == 0.0
