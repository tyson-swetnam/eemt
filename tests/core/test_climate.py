# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""Properties of the climate rows (registry ``property`` lists) on their domains:
temperatures in [-60, 60] degC, elevations in [-430, 9000] m, pressures in kPa.
Closeness tolerances only absorb floating-point rounding of statements proved over the
reals; exact statements are checked exactly."""

from __future__ import annotations

import math

import numpy as np
import pytest
from hypothesis import assume, given, settings
from hypothesis import strategies as st

from eemt_core.equations import (
    actual_vapour_pressure_from_rh,
    actual_vapour_pressure_from_tmin,
    air_density,
    atmospheric_pressure,
    lapse_adjust,
    latent_heat_vaporisation,
    mean_saturation_vapour_pressure,
    mean_temperature,
    pa_to_kpa,
    psychrometric_constant,
    saturation_vapour_pressure,
    solar_index,
    solar_temperature_term,
    svp_slope,
    svp_slope_exp_fit,
    topo_temperature,
    vapour_pressure_deficit,
)

pytestmark = pytest.mark.property
PROP = settings(deadline=None, max_examples=200)

T = st.floats(-60.0, 60.0)
Z = st.floats(-430.0, 9000.0)
GAMMA = st.floats(0.0, 0.01)
S_POS = st.floats(0.05, 20.0)
LAI_MAX = st.floats(0.5, 10.0)
P_KPA = st.floats(30.0, 110.0)


def close(a: float, b: float, rel: float = 1e-12, abs_: float = 1e-12) -> bool:
    return abs(a - b) <= abs_ + rel * abs(b)


# --- temperature ---------------------------------------------------------------------


@PROP
@given(GAMMA, T, Z)
def test_lapse_identity_at_reference(g: float, t: float, zr: float) -> None:
    assert lapse_adjust(g, t, zr, zr) == t


@PROP
@given(st.floats(1e-4, 0.01), T, Z, Z, Z)
def test_lapse_antitone_in_elevation(
    g: float, t: float, zr: float, z1: float, z2: float
) -> None:
    assume(z1 < z2)
    # strict over the reals; in floating point strict once the step is resolvable
    assert lapse_adjust(g, t, zr, z2) <= lapse_adjust(g, t, zr, z1)
    if z2 - z1 >= 1.0:
        assert lapse_adjust(g, t, zr, z2) < lapse_adjust(g, t, zr, z1)


@PROP
@given(GAMMA, T, T, Z, Z)
def test_lapse_increasing_in_reference(
    g: float, t1: float, t2: float, zr: float, z: float
) -> None:
    assume(t1 < t2)
    assert lapse_adjust(g, t1, zr, z) <= lapse_adjust(g, t2, zr, z)


@PROP
@given(GAMMA, T, Z, Z)
def test_lapse_bound(g: float, t: float, zr: float, z: float) -> None:
    assert abs(lapse_adjust(g, t, zr, z) - t) <= g * abs(z - zr) * (1 + 1e-12) + 1e-12


@PROP
@given(T, T)
def test_mean_temperature_between_and_symmetric(a: float, b: float) -> None:
    lo, hi = sorted((a, b))
    m = mean_temperature(lo, hi)
    assert lo <= m <= hi
    assert mean_temperature(a, b) == mean_temperature(b, a)
    assert mean_temperature(a, a) == a


@PROP
@given(st.floats(0.0, 1e4), st.floats(1e-3, 1e4))
def test_solar_index_nonnegative(s_topo: float, s_flat: float) -> None:
    assert solar_index(s_topo, s_flat) >= 0.0


@PROP
@given(st.floats(1e-3, 1e4), st.floats(1e-3, 1e4), st.floats(1e-3, 1e3))
def test_solar_index_unit_free(a: float, b: float, k: float) -> None:
    assert solar_index(a, a) == 1.0
    assert close(solar_index(k * a, k * b), solar_index(a, b), rel=1e-15, abs_=0.0)


@PROP
@given(st.floats(0.1, 3.0), S_POS, LAI_MAX, st.floats(0.0, 1.0))
def test_solar_term_limits(c: float, s: float, lmax: float, frac: float) -> None:
    lai = frac * lmax
    assert solar_temperature_term(c, 1.0, lai, lmax) == 0.0
    assert solar_temperature_term(c, s, lmax, lmax) == 0.0
    assert solar_temperature_term(c, s, 0.0, lmax) == c * (s - 1.0 / s)
    term = solar_temperature_term(c, s, lai, lmax)
    assert abs(term) <= c * abs(s - 1.0 / s) * (1 + 1e-15)
    if s < 1.0 and lai < lmax:
        assert term < 0.0


@PROP
@given(S_POS, S_POS)
def test_solar_term_increasing_in_index(s1: float, s2: float) -> None:
    assume(s1 < s2)
    assert solar_temperature_term(1.0, s1, 0.0, 10.0) < solar_temperature_term(
        1.0, s2, 0.0, 10.0
    )


@PROP
@given(GAMMA, T, Z, Z, S_POS, LAI_MAX, st.floats(0.0, 1.0))
def test_topo_temperature_composite(
    g: float, tb: float, zb: float, z: float, s: float, lmax: float, frac: float
) -> None:
    lai = frac * lmax
    t = topo_temperature(g, 1.0, tb, zb, z, s, lai, lmax)
    assert t == lapse_adjust(g, tb, zb, z) + solar_temperature_term(1.0, s, lai, lmax)
    assert topo_temperature(g, 1.0, tb, zb, z, 1.0, lai, lmax) == lapse_adjust(
        g, tb, zb, z
    )


# --- vapour pressure ----------------------------------------------------------------


def test_svp_anchor() -> None:
    assert saturation_vapour_pressure(0.0) == 0.6108
    # FAO-56 Annex 2 Table 2.3: e0(20) = 2.338 kPa, e0(30) = 4.243 kPa
    assert round(float(saturation_vapour_pressure(20.0)), 3) == 2.338
    assert round(float(saturation_vapour_pressure(30.0)), 3) == 4.243


@PROP
@given(T, T)
def test_svp_positive_increasing_convex(a: float, b: float) -> None:
    ea, eb = saturation_vapour_pressure(a), saturation_vapour_pressure(b)
    assert ea > 0.0 and eb > 0.0
    if a < b:
        assert ea <= eb
    mid = saturation_vapour_pressure((a + b) / 2.0)
    assert mid <= (ea + eb) / 2.0 * (1 + 1e-12)


@PROP
@given(T, T)
def test_svp_mean_between_and_jensen(a: float, b: float) -> None:
    lo, hi = sorted((a, b))
    es = mean_saturation_vapour_pressure(lo, hi)
    e_lo, e_hi = saturation_vapour_pressure(lo), saturation_vapour_pressure(hi)
    assert e_lo * (1 - 1e-15) <= es <= e_hi * (1 + 1e-15)
    assert saturation_vapour_pressure(mean_temperature(lo, hi)) <= es * (1 + 1e-12)
    assert close(mean_saturation_vapour_pressure(a, a), saturation_vapour_pressure(a))


@PROP
@given(T, T)
def test_tmin_proxy_never_exceeds_mean_svp(a: float, b: float) -> None:
    lo, hi = sorted((a, b))
    ea = actual_vapour_pressure_from_tmin(lo)
    assert ea == saturation_vapour_pressure(lo)
    es = mean_saturation_vapour_pressure(lo, hi)
    assert ea <= es * (1 + 1e-15)
    vpd = vapour_pressure_deficit(es, ea)
    assert close(
        vpd, (saturation_vapour_pressure(hi) - ea) / 2.0, rel=1e-12, abs_=1e-15
    )


@PROP
@given(st.floats(0.0, 20.0), st.floats(0.0, 20.0), st.floats(1e-3, 1e3))
def test_vpd_sign_and_homogeneity(es: float, ea: float, k: float) -> None:
    if ea <= es:
        assert vapour_pressure_deficit(es, ea) >= 0.0
    assert close(
        vapour_pressure_deficit(k * es, k * ea),
        k * vapour_pressure_deficit(es, ea),
        rel=1e-12,
        abs_=1e-12 * k * max(es, ea),
    )


@PROP
@given(st.floats(0.0, 100.0), st.floats(0.0, 20.0))
def test_ea_from_rh_bounds(rh: float, es: float) -> None:
    ea = actual_vapour_pressure_from_rh(rh, es)
    assert 0.0 <= ea <= es * (1 + 1e-15)
    assert actual_vapour_pressure_from_rh(100.0, es) == es
    assert actual_vapour_pressure_from_rh(0.0, es) == 0.0


@PROP
@given(T)
def test_svp_slope_is_the_derivative(t: float) -> None:
    d = svp_slope(t)
    assert d > 0.0
    h = 1e-4
    numeric = (
        saturation_vapour_pressure(t + h) - saturation_vapour_pressure(t - h)
    ) / (2 * h)
    # FAO-56 prints 4098 for 17.27 * 237.3 = 4098.171 (relative 4.2e-5)
    assert close(d, numeric, rel=5e-5, abs_=0.0)


def test_svp_slope_anchor() -> None:
    assert close(svp_slope(0.0), 4098.0 * 0.6108 / (237.3 * 237.3), rel=1e-15, abs_=0.0)


@PROP
@given(T, T)
def test_svp_slope_exp_fit_positive_increasing(a: float, b: float) -> None:
    assert svp_slope_exp_fit(0.0) == 0.04145
    assert svp_slope_exp_fit(a) > 0.0
    if a < b:
        assert svp_slope_exp_fit(a) <= svp_slope_exp_fit(b)


@PROP
@given(st.floats(0.0, 5000.0), st.floats(0.0, 5000.0))
def test_pa_to_kpa(vp: float, vp2: float) -> None:
    assert pa_to_kpa(vp) >= 0.0
    if vp < vp2:
        assert pa_to_kpa(vp) <= pa_to_kpa(vp2)
    # Pa -> kPa -> hPa equals Pa -> hPa (abs term: subnormal inputs lose digits)
    assert close(pa_to_kpa(vp) * 10.0, vp / 100.0, rel=1e-15, abs_=1e-300)


# --- atmosphere ---------------------------------------------------------------------


@PROP
@given(st.floats(0.0, 9000.0), st.floats(0.0, 9000.0))
def test_pressure_decreasing_and_bounded(z1: float, z2: float) -> None:
    assert atmospheric_pressure(0.0) == 101.3
    p1 = atmospheric_pressure(z1)
    assert 0.0 < p1 <= 101.3
    if z1 < z2:
        assert atmospheric_pressure(z2) <= p1


def test_pressure_fao56_example_2() -> None:
    # FAO-56 ch. 3 Example 2: z = 1800 m gives P = 81.8 kPa
    assert round(float(atmospheric_pressure(1800.0)), 1) == 81.8


@PROP
@given(P_KPA, st.floats(1e-3, 10.0))
def test_psychrometric_constant_linear_positive(p: float, k: float) -> None:
    g = psychrometric_constant(p)
    assert g > 0.0
    assert close(psychrometric_constant(k * p), k * g, rel=1e-14, abs_=0.0)
    # the printed approximation 0.665e-3 P agrees within 3e-7 P
    assert abs(g - 0.665e-3 * p) < 3e-7 * p


@PROP
@given(P_KPA, P_KPA, T, T)
def test_air_density_monotone(p1: float, p2: float, t1: float, t2: float) -> None:
    assert air_density(p1, t1) > 0.0
    if p1 < p2:
        assert air_density(p1, t1) <= air_density(p2, t1)
    if t1 < t2:
        assert air_density(p1, t2) <= air_density(p1, t1)
    assert abs(1000.0 / 287.0 - 3.486) < 0.002


@PROP
@given(st.floats(0.0, 40.0), st.floats(0.0, 40.0))
def test_latent_heat(t1: float, t2: float) -> None:
    const, lin = latent_heat_vaporisation(t1)
    assert const == 2.45
    assert 2.40656 <= lin <= 2.501
    assert abs(2.45 / lin - 1.0) < 0.021
    if t1 < t2:
        assert latent_heat_vaporisation(t2).lambda_linear_MJ_kg <= lin


def test_latent_heat_shapes() -> None:
    t = np.array([[0.0, np.nan], [20.0, 40.0]], dtype=np.float32)
    const, lin = latent_heat_vaporisation(t)
    assert const.shape == lin.shape == (2, 2)
    assert const.dtype == lin.dtype == np.float32
    assert np.isnan(const[0, 1]) and np.isnan(lin[0, 1])
    assert np.all(const[[0, 1, 1], [0, 0, 1]] == np.float32(2.45))
    assert math.isclose(float(latent_heat_vaporisation(20.0)[1]), 2.501 - 0.002361 * 20)
