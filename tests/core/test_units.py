# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""Properties of the unit-conversion rows (eemt_core.units, registry family ``time``).
Exact literals are checked exactly; real-number identities within rounding."""

from __future__ import annotations

import pytest
from hypothesis import assume, given, settings
from hypothesis import strategies as st

from eemt_core import units as u

pytestmark = pytest.mark.property
PROP = settings(deadline=None, max_examples=200)

X = st.floats(-1e12, 1e12)
N_DAYS = st.floats(1.0, 366.0)


def close(a: float, b: float, rel: float = 4.5e-16, abs_: float = 1e-300) -> bool:
    return abs(a - b) <= abs_ + rel * abs(b)


def test_exact_constants() -> None:
    assert u.seconds_per_days(1.0) == 86400.0
    assert u.seconds_per_days(365.0) == 31536000.0
    assert u.seconds_per_days(366.0) == 31622400.0
    assert u.flux_to_period_energy_mj(1.0, 365.0) == 31.536
    assert u.wh_to_j(1.0) == 3600.0
    assert u.j_to_mj(1.0e6) == 1.0
    assert u.celsius_to_kelvin(0.0) == 273.15
    assert u.dayl_to_hours(86400.0) == 24.0
    assert u.pa_to_kpa(610.8) == 0.6108
    assert u.pa_to_kpa(101325.0) == 101.325
    assert u.pa_to_hpa(610.8) == 6.108
    assert u.depth_mm_to_kg_m2(1000.0, 1.0) == 1.0


@PROP
@given(X)
def test_wh_to_mj_equals_composition(x: float) -> None:
    # 0.0036 is not representable: two ulp of each other, not bit-equal
    assert close(u.wh_to_mj(x), u.j_to_mj(u.wh_to_j(x)), rel=4.5e-16)


@PROP
@given(X, X)
def test_linear_monotone_conversions(a: float, b: float) -> None:
    assume(a < b)
    for f in (u.wh_to_j, u.j_to_mj, u.wh_to_mj, u.mm_to_m, u.g_to_kg):
        assert f(a) <= f(b)
        assert f(0.0) == 0.0
    assert u.celsius_to_kelvin(a) <= u.celsius_to_kelvin(b)
    assert u.pa_to_kpa(a) <= u.pa_to_kpa(b)


@PROP
@given(X)
def test_round_trips(x: float) -> None:
    assert close(u.mm_to_m(x) * 1000.0, x, rel=2.3e-16)
    assert close(u.g_to_kg(x) * 1000.0, x, rel=2.3e-16)
    assert close(u.wh_to_j(x) / 3600.0, x, rel=2.3e-16)
    assert close(u.pa_to_hpa(x) / 10.0, u.pa_to_kpa(x), rel=2.3e-16)


@PROP
@given(st.floats(-100.0, 100.0), st.floats(-100.0, 100.0))
def test_temperature_differences_are_unit_free(t1: float, t2: float) -> None:
    diff = u.celsius_to_kelvin(t1) - u.celsius_to_kelvin(t2)
    assert abs(diff - (t1 - t2)) <= 1e-13
    assert (u.celsius_to_kelvin(t1) > 0.0) == (t1 > -273.15)


@PROP
@given(st.floats(0.0, 86400.0))
def test_daymet_dayl_bounds(dayl: float) -> None:
    h = u.dayl_to_hours(dayl)
    assert 0.0 <= h <= 24.0
    assert close(h / 24.0, dayl / 86400.0, rel=2.3e-16)


@PROP
@given(X, N_DAYS)
def test_period_flux_round_trip(x: float, n: float) -> None:
    phi = u.period_total_to_flux(x, n)
    assert close(phi * u.seconds_per_days(n), x, rel=4.5e-16)
    assert close(u.flux_to_period_energy_mj(phi, n) * 1.0e6, x, rel=9e-16)


@PROP
@given(st.floats(-1e6, 1e6), N_DAYS)
def test_depth_rate_equals_single_quotient(h: float, n: float) -> None:
    q = u.depth_per_period_to_rate(h, n)
    assert close(q, h / (1000.0 * 86400.0 * n), rel=9e-16)


def test_depth_rate_anchor() -> None:
    # 1 mm d-1 = 1.1574e-8 m s-1
    assert round(u.depth_per_period_to_rate(1.0, 1.0) * 1e8, 4) == 1.1574


@PROP
@given(st.floats(900.0, 1100.0), st.floats(-1e4, 1e4))
def test_areal_mass_density_error(rho: float, h: float) -> None:
    m = u.depth_mm_to_kg_m2(rho, h)
    assert abs(abs(m - h) - abs(rho - 1000.0) / 1000.0 * abs(h)) <= 1e-12 * max(
        1, abs(h)
    )
    assert close(u.depth_mm_to_kg_m2(1000.0, h), h, rel=2.3e-16)


@PROP
@given(st.lists(st.floats(0.0, 1000.0), min_size=12, max_size=12))
def test_monthly_energies_sum_to_the_annual_from_the_weighted_flux(
    phis: list[float],
) -> None:
    days = [31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31]
    total = sum(
        u.flux_to_period_energy_mj(p, d) for p, d in zip(phis, days, strict=True)
    )
    weighted = sum(p * d for p, d in zip(phis, days, strict=True)) / 365.0
    assert close(
        total, u.flux_to_period_energy_mj(weighted, 365.0), rel=1e-13, abs_=1e-12
    )
