# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""Report statistics (src/eemt_workflow/stats.py): SDR-062 A and SDR-063 A.

The Student-t p-value is checked against closed forms (nu = 1..4), the normal limit,
published critical values, and an independent numerical integration of the t density.
"""

from __future__ import annotations

import math
import warnings

import numpy as np
import pytest
from hypothesis import given, settings
from hypothesis import strategies as st

from eemt_workflow import stats as S

prop = pytest.mark.property
SET = settings(max_examples=200, deadline=None)


# ------------------------------------------------------- incomplete beta function


@pytest.mark.parametrize("x", [0.0, 1e-12, 0.01, 0.3, 0.5, 0.77, 0.999, 1.0])
@pytest.mark.parametrize("a", [0.5, 1.0, 2.5, 7.0, 40.0])
def test_betainc_closed_forms(x: float, a: float) -> None:
    # I_x(a, 1) = x^a and I_x(1, b) = 1 - (1 - x)^b.
    assert math.isclose(
        S.betainc_regularized(a, 1.0, x), x**a, rel_tol=1e-13, abs_tol=1e-300
    )
    want = 1.0 - (1.0 - x) ** a
    assert math.isclose(
        S.betainc_regularized(1.0, a, x), want, rel_tol=1e-12, abs_tol=1e-15
    )


@pytest.mark.parametrize("x", [0.0, 1e-9, 0.1, 0.5, 0.9, 1.0 - 1e-9, 1.0])
def test_betainc_arcsine(x: float) -> None:
    # Near x = 1 evaluate the reference through 1 - x (exact there), where asin is
    # well conditioned: I_x(1/2, 1/2) = 1 - (2/pi) asin(sqrt(1 - x)).
    if x <= 0.5:
        want = 2.0 / math.pi * math.asin(math.sqrt(x))
    else:
        want = 1.0 - 2.0 / math.pi * math.asin(math.sqrt(1.0 - x))
    assert math.isclose(
        S.betainc_regularized(0.5, 0.5, x), want, rel_tol=1e-13, abs_tol=1e-15
    )


@prop
@SET
@given(st.floats(0.05, 200.0), st.floats(0.05, 200.0), st.integers(0, 2**20))
def test_betainc_symmetry_and_range(a: float, b: float, k: int) -> None:
    x = k / 2**20  # dyadic, so 1 - x is exact and both calls see the same point
    v = S.betainc_regularized(a, b, x)
    assert 0.0 <= v <= 1.0
    w = S.betainc_regularized(b, a, 1.0 - x)
    assert abs(v + w - 1.0) <= 1e-11


def test_betainc_outside_domain_is_nan() -> None:
    out = S.betainc_regularized(
        np.array([-1.0, 1.0, 1.0, np.nan]), 1.0, np.array([0.5, -0.1, 1.1, 0.5])
    )
    assert np.all(np.isnan(out))


# ------------------------------------------------------------------ Student-t tail


def _closed_form(t: float, nu: int) -> float:
    a = abs(t)
    if nu == 1:
        return 1.0 - 2.0 / math.pi * math.atan(a)
    if nu == 2:
        return 1.0 - a / math.sqrt(2.0 + a * a)
    if nu == 3:
        u = a / math.sqrt(3.0)
        return 1.0 - 2.0 / math.pi * (math.atan(u) + u / (1.0 + u * u))
    if nu == 4:
        s = 1.0 + a * a / 4.0
        return 1.0 - 0.75 * (a / math.sqrt(s)) * (1.0 - a * a / (12.0 * s))
    raise ValueError(nu)


@pytest.mark.parametrize("nu", [1, 2, 3, 4])
@pytest.mark.parametrize("t", [0.0, 0.01, 0.5, 1.0, 2.0, 3.5, 10.0, -2.0, 100.0])
def test_t_tail_closed_forms(t: float, nu: int) -> None:
    assert math.isclose(
        S.welch_p(t, float(nu)), _closed_form(t, nu), rel_tol=1e-12, abs_tol=1e-15
    )


def _t_tail_numeric(t: float, nu: float, n: int = 4000) -> float:
    """1 - 2 int_0^|t| f(x) dx, composite Simpson (independent of the beta route)."""
    c = math.exp(math.lgamma((nu + 1.0) / 2.0) - math.lgamma(nu / 2.0)) / math.sqrt(
        nu * math.pi
    )
    xs = np.linspace(0.0, abs(t), n + 1)
    f = c * (1.0 + xs * xs / nu) ** (-(nu + 1.0) / 2.0)
    h = abs(t) / n
    integral = h / 3.0 * (f[0] + f[-1] + 4.0 * f[1:-1:2].sum() + 2.0 * f[2:-1:2].sum())
    return 1.0 - 2.0 * integral


@prop
@SET
@given(st.floats(0.0, 8.0), st.floats(1.0, 300.0))
def test_t_tail_matches_numerical_integration(t: float, nu: float) -> None:
    assert abs(S.welch_p(t, nu) - _t_tail_numeric(t, nu)) <= 1e-9


def test_t_tail_published_values() -> None:
    # Two-sided 5 % critical values of Student's t (standard tables, 10 and 30 df).
    assert math.isclose(S.welch_p(2.2281388519649385, 10.0), 0.05, rel_tol=1e-9)
    assert math.isclose(S.welch_p(2.0422724563012373, 30.0), 0.05, rel_tol=1e-9)
    # Registry row support.welch_p_value quotes 0.1437 for t = 2, nu = 2.86 (normal:
    # 0.0455); the value is 0.14379 (4 digits truncated there), checked here against
    # the numerical integral.
    p = float(S.welch_p(2.0, 2.86))
    assert abs(p - 0.1437) < 1e-4
    assert abs(p - _t_tail_numeric(2.0, 2.86)) < 1e-10
    # Audit check of the integrator (F-C-207 evidence): t = 2.0, df = 200 -> 0.0469.
    assert round(float(S.welch_p(2.0, 200.0)), 4) == 0.0469


def test_t_tail_normal_limit_and_edges() -> None:
    assert S.welch_p(3.0, math.inf) == math.erfc(3.0 / math.sqrt(2.0))
    assert math.isclose(
        S.welch_p(3.0, 1e7), math.erfc(3.0 / math.sqrt(2.0)), rel_tol=1e-5
    )
    assert S.welch_p(0.0, 5.0) == 1.0
    assert S.welch_p(math.inf, 5.0) == 0.0
    assert S.welch_p(1e200, 5.0) == 0.0
    # Heavy tail: for small nu, P(|T| > t) ~ C t^-nu stays well above 0 at t = 1e200.
    assert S.welch_p(1e200, 0.01) > 0.0
    assert math.isclose(S.welch_p(1e200, 1.0), 2.0 / math.pi / 1e200, rel_tol=1e-12)
    out = S.welch_p(
        np.array([1.0, np.nan, 1.0, 1.0]), np.array([np.nan, 5.0, 0.0, -1.0])
    )
    assert np.all(np.isnan(out))


@prop
@SET
@given(st.floats(-50.0, 50.0), st.floats(-50.0, 50.0), st.floats(0.5, 500.0))
def test_t_tail_range_symmetry_monotone_and_above_normal(
    t1: float, t2: float, nu: float
) -> None:
    p1, p2 = S.welch_p(t1, nu), S.welch_p(t2, nu)
    assert 0.0 <= p1 <= 1.0
    assert S.welch_p(-t1, nu) == p1
    if abs(t1) < abs(t2):
        assert p1 >= p2 - 1e-15
    # The legacy normal p-value is anti-conservative: Student's t is never below it.
    assert p1 >= math.erfc(abs(t1) / math.sqrt(2.0)) - 1e-13


def test_welch_p_array_and_dtype() -> None:
    t = np.array([[0.5, 2.0], [3.0, -1.0]], dtype=np.float32)
    p = S.welch_p(t, 7.0)
    assert p.shape == (2, 2) and p.dtype == np.float32
    assert S.welch_p(t.astype(np.float64), np.array([1.0, 2.0])).shape == (2, 2)


# ----------------------------------------------------------------- Welch t and df


@prop
@SET
@given(
    st.floats(-1e3, 1e3), st.floats(0.01, 1e3), st.integers(2, 50),
    st.floats(-1e3, 1e3), st.floats(0.01, 1e3), st.integers(2, 50),
)  # fmt: skip
def test_welch_t_antisymmetric_and_df_bounds(
    m1: float, v1: float, n1: int, m2: float, v2: float, n2: int
) -> None:
    t = S.welch_t(m1, v1, n1, m2, v2, n2)
    assert S.welch_t(m2, v2, n2, m1, v1, n1) == -t
    nu = S.welch_df(v1, n1, v2, n2)
    assert min(n1, n2) - 1 - 1e-9 <= nu <= n1 + n2 - 2 + 1e-9
    assert math.isclose(S.welch_df(3.0 * v1, n1, 3.0 * v2, n2), nu, rel_tol=1e-12)


def test_welch_df_equal_groups_and_zero_variance() -> None:
    assert math.isclose(S.welch_df(4.0, 10, 4.0, 10), 18.0, rel_tol=1e-15)
    assert math.isnan(S.welch_df(0.0, 5, 0.0, 7))
    assert math.isnan(S.welch_t(1.0, 0.0, 5, 2.0, 0.0, 7))
    with warnings.catch_warnings(), np.errstate(all="raise"):
        warnings.simplefilter("error")
        S.welch_t(1.0, 0.0, 5, 2.0, 0.0, 7)
        S.welch_df(0.0, 5, 0.0, 7)


@prop
@SET
@given(
    st.lists(st.floats(-100.0, 100.0), min_size=2, max_size=20),
    st.lists(st.floats(-100.0, 100.0), min_size=2, max_size=20),
    st.floats(0.1, 10.0),
    st.floats(-100.0, 100.0),
)
def test_welch_test_affine_invariant(
    a: list[float], b: list[float], s: float, k: float
) -> None:
    r = S.welch_test(a, b)
    if not np.isfinite(r.t) or abs(np.var(a) + np.var(b)) < 1e-6:
        return
    r2 = S.welch_test([s * x + k for x in a], [s * x + k for x in b])
    assert math.isclose(r2.t, r.t, rel_tol=1e-6, abs_tol=1e-6)
    assert math.isclose(r2.df, r.df, rel_tol=1e-6)
    assert 0.0 <= r.p <= 1.0


def test_welch_test_against_t_definition() -> None:
    a = np.array([30.0, 34.0, 38.0])
    b = np.array([27.0, 28.0, 29.0, 28.5, 30.0, 27.5, 29.5, 28.0])
    r = S.welch_test(a, b)
    se = math.sqrt(np.var(a, ddof=1) / 3 + np.var(b, ddof=1) / 8)
    assert math.isclose(r.t, (a.mean() - b.mean()) / se, rel_tol=1e-14)
    assert math.isclose(r.p, _t_tail_numeric(r.t, r.df), abs_tol=1e-9)
    assert r.p > math.erfc(abs(r.t) / math.sqrt(2.0))  # the legacy value is smaller


def test_welch_test_per_pixel() -> None:
    rng = np.random.default_rng(1)
    a = rng.normal(size=(6, 2, 3))
    b = rng.normal(size=(9, 2, 3)) + 1.0
    r = S.welch_test(a, b)
    assert r.t.shape == r.df.shape == r.p.shape == (2, 3)
    one = S.welch_test(a[:, 1, 2], b[:, 1, 2])
    assert math.isclose(r.p[1, 2], one.p, rel_tol=1e-12)


# ------------------------------------------------------------------- dispersion


@prop
@SET
@given(st.lists(st.floats(-1e4, 1e4), min_size=2, max_size=40), st.floats(-10.0, 10.0))
def test_variance_relations(x: list[float], a: float) -> None:
    n = len(x)
    s2 = S.variance(x)
    pop = S.variance(x, ddof=0)
    assert s2 >= 0.0 and pop >= 0.0
    assert math.isclose(s2, n / (n - 1) * pop, rel_tol=1e-12, abs_tol=1e-9)
    assert math.isclose(
        S.variance([a * v + 3.0 for v in x]), a * a * s2, rel_tol=1e-9, abs_tol=1e-6
    )


def test_variance_edges() -> None:
    assert math.isnan(S.variance([1.0]))
    assert S.variance([1.0], ddof=0) == 0.0
    assert math.isnan(S.variance([1.0, np.nan, 3.0]))
    assert S.variance([30.0, 34.0, 38.0]) == 16.0  # sample sd 4.0 (legacy ddof=0: 3.27)
    x = np.arange(12.0, dtype=np.float32).reshape(4, 3)
    assert S.variance(x).shape == (3,) and S.variance(x).dtype == np.float32
    assert S.variance(x, axis=None).shape == ()


# --------------------------------------------------------------------- z-scores


@prop
@SET
@given(st.lists(st.floats(-100.0, 100.0), min_size=3, max_size=45))
def test_zscore_standardised(x: list[float]) -> None:
    if np.std(x, ddof=1) <= 0.01:
        return
    z = S.zscore_monthly(np.array(x), clip=None)
    assert abs(z.sum()) <= 1e-9 * len(x)
    assert math.isclose(np.var(z, ddof=1), 1.0, rel_tol=1e-9)
    zc = S.zscore_monthly(np.array(x))
    assert np.all(np.abs(zc) <= 5.0)


def test_zscore_floor_missing_and_layout() -> None:
    const = np.full(5, 3.0)
    assert np.all(
        np.isnan(S.zscore_monthly(const))
    )  # sigma = 0 -> missing, not a clamp
    with_gap = np.array([1.0, np.nan, 3.0, 5.0])
    z = S.zscore_monthly(with_gap)
    assert np.isnan(z[1])
    assert np.allclose(z[[0, 2, 3]], [-1.0, 0.0, 1.0])
    assert np.all(np.isnan(S.zscore_monthly(np.array([np.nan, 2.0]))))  # one value
    stack = np.random.default_rng(0).normal(size=(10, 12, 2, 2)).astype(np.float32)
    zs = S.zscore_monthly(stack)
    assert zs.shape == stack.shape and zs.dtype == np.float32
    assert np.allclose(zs[:, 3, 1, 0], S.zscore_monthly(stack[:, 3, 1, 0]), atol=1e-6)
    big = np.array([0.0] * 44 + [100.0])
    assert S.zscore_monthly(big)[-1] == 5.0
    assert S.zscore_monthly(big, clip=None)[-1] > 5.0


# ------------------------------------------------------------------------ trend


@prop
@SET
@given(st.floats(-10.0, 10.0), st.floats(-1e3, 1e3), st.integers(2, 45))
def test_ols_exact_line(b: float, a: float, n: int) -> None:
    x = np.arange(1980.0, 1980.0 + n)
    y = a + b * x
    assert math.isclose(S.ols_slope(x, y), b, rel_tol=1e-6, abs_tol=1e-6)


def test_ols_total_change_uses_span() -> None:
    x = np.arange(1980.0, 2025.0)
    y = 0.101 * x
    assert math.isclose(S.ols_total_change(x, y), 0.101 * 44, rel_tol=1e-9)
    assert math.isnan(S.ols_slope([2000.0, 2000.0], [1.0, 2.0]))


def test_ols_and_pearson_per_pixel() -> None:
    x = np.arange(10.0)
    y = np.stack([2.0 * x, -x + 3.0, np.ones(10)], axis=1)  # (years, pixels)
    assert np.allclose(S.ols_slope(x, y), [2.0, -1.0, 0.0])
    r = S.pearson_r(x, y)
    assert np.allclose(r[:2], [1.0, -1.0]) and np.isnan(r[2])


@prop
@SET
@given(
    st.lists(
        st.tuples(st.floats(-1e3, 1e3), st.floats(-1e3, 1e3)), min_size=3, max_size=40
    )
)
def test_pearson_bounds_and_r2_identity(pts: list[tuple[float, float]]) -> None:
    x = np.array([p[0] for p in pts])
    y = np.array([p[1] for p in pts])
    r = S.pearson_r(x, y)
    if np.isnan(r) or np.std(x) < 1e-3 or np.std(y) < 1e-3:
        return
    assert -1.0 <= r <= 1.0
    b = S.ols_slope(x, y)
    res = y - (y.mean() + b * (x - x.mean()))
    r2 = 1.0 - (res @ res) / ((y - y.mean()) @ (y - y.mean()))
    assert math.isclose(r * r, r2, rel_tol=1e-6, abs_tol=1e-9)


def test_slope_p_value() -> None:
    x = np.arange(20.0)
    noise = np.sin(np.arange(20.0) * 1.7)
    y = 0.1 * x + noise
    r = S.pearson_r(x, y)
    t = r * math.sqrt(18.0 / (1.0 - r * r))
    assert math.isclose(S.slope_p_value(x, y), S.welch_p(t, 18.0), rel_tol=1e-12)
    assert S.slope_p_value(x, 2.0 * x) == 0.0
    assert math.isnan(S.slope_p_value([1.0, 2.0], [3.0, 1.0]))


# --------------------------------------------------------------------- rolling


@prop
@SET
@given(st.floats(-100.0, 100.0), st.integers(5, 45))
def test_rolling_constant_series_not_biased(c: float, n: int) -> None:
    x = np.full(n, c)
    trunc = S.rolling_mean(x, edges="truncate")
    assert np.allclose(trunc, c, rtol=1e-12, atol=1e-12)  # legacy ends: 3c/5 and 4c/5
    valid = S.rolling_mean(x)
    assert np.isnan(valid[:2]).all() and np.isnan(valid[-2:]).all()
    assert np.allclose(valid[2:-2], c, rtol=1e-12, atol=1e-12)


@prop
@SET
@given(
    st.lists(st.floats(-1e3, 1e3), min_size=1, max_size=30),
    st.sampled_from([1, 3, 5, 7]),
)
def test_rolling_within_window_extremes(x: list[float], w: int) -> None:
    a = np.array(x)
    out = S.rolling_mean(a, w, edges="truncate")
    h = w // 2
    for i, v in enumerate(out):
        win = a[max(0, i - h) : i + h + 1]
        assert win.min() - 1e-9 <= v <= win.max() + 1e-9


def test_rolling_layout_and_errors() -> None:
    x = np.arange(30.0, dtype=np.float32).reshape(10, 3)
    out = S.rolling_mean(x)
    assert out.shape == (10, 3) and out.dtype == np.float32
    assert np.allclose(out[2:-2, 1], np.arange(10.0)[2:-2] * 3 + 1)
    assert S.rolling_mean(x.T, axis=1).shape == (3, 10)
    with pytest.raises(ValueError):
        S.rolling_mean(x, 4)
    with pytest.raises(ValueError):
        S.rolling_mean(x, edges="zero")


def test_rejects_multi_output_namedtuple() -> None:
    r = S.welch_test([1.0, 2.0, 3.0, 4.0], [2.0, 4.0, 6.0, 9.0])
    with pytest.raises(TypeError, match="WelchResult"):
        S.welch_p(r, 5.0)
    assert np.shape(S.welch_p(r.t, r.df)) == ()
    assert np.shape(S.welch_p((1.0, 2.0), 5.0)) == (2,)
