# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""eemt_core water equations (src/eemt_core/_water.py).

Agreement with the Lean reference vectors is tested in tests/refvec/test_python_core.py;
this module checks the registry properties over the domain (hypothesis) and the array
contract: NaN propagation, float32 preservation, broadcasting, no input mutation and no
floating-point warning on in-domain inputs.
"""

from __future__ import annotations

import math
import warnings
from collections.abc import Callable, Sequence
from typing import Any

import numpy as np
import pytest
from hypothesis import given, settings
from hypothesis import strategies as st

from eemt_core import equations as eq
from eemt_core._water import OMEGA_FU

prop = pytest.mark.property
SET = settings(max_examples=300, deadline=None)

depth = st.floats(0.0, 2000.0)
pos_depth = st.floats(1e-3, 2000.0)
omega = st.floats(1.0, 4.0)
phi = st.floats(0.0, 50.0)
lam = st.floats(-5.0, 25.0)


def close(a: Any, b: Any, rel: float = 1e-9, abs_: float = 1e-9) -> bool:
    return bool(np.all(np.abs(np.asarray(a) - np.asarray(b)) <= abs_ + rel * np.abs(b)))


# ----------------------------------------------------------- array contract (generic)

# (function, in-domain sample for every argument, number of outputs)
CASES: list[tuple[Callable[..., Any], Sequence[Sequence[float]], int]] = [
    (eq.aridity_index, [[0.0, 350.0, 2000.0], [0.001, 500.0, 2000.0]], 1),
    (eq.budyko_fu_ratio, [[0.0, 0.7, 50.0], [1.0, 2.63, 4.0]], 1),
    (eq.aet_budyko, [[0.0, 500.0, 2000.0], [100.0, 0.0, 2000.0]], 1),
    (eq.aet_gated, [[-60.0, 0.0, 15.0], [50.0, 50.0, 2000.0]], 1),
    (eq.peff_budyko, [[0.0, 500.0, 2000.0], [100.0, 0.0, 2000.0]], 1),
    (eq.peff_trad, [[0.0, 80.0, 50.0], [0.0, 20.0, 50.0]], 1),
    (
        eq.specific_catchment_area,
        [[1.0, 100.0, 5.0], [10.0, 10.0, 0.5], [10.0, 10.0, 0.5], [10.0, 4.1, 0.5]],
        1,
    ),
    (eq.twi, [[10.0, 1000.0, 0.5], [0.1, 0.05, 1.5]], 1),
    (eq.twi_floored, [[10.0, 10.0, 100.0], [0.0, 0.3, 1.5], [0.001, 0.001, 0.1]], 1),
    (eq.mcwi_alpha, [[5.0, -0.5, 1e-9], [6.0, 3.0, 3.0], [7.0, 5.0, 5.0]], 3),
    (eq.redistributed_flux, [[1.0, 0.0, 10.0], [100.0, 0.0, 2000.0]], 1),
]
IDS = [f.__name__ for f, _, _ in CASES]


def _call(fn: Callable[..., Any], args: Sequence[Any], nout: int) -> list[np.ndarray]:
    r = fn(*args)
    return [np.asarray(x) for x in (r if nout > 1 else [r])]


@pytest.mark.parametrize(("fn", "sample", "nout"), CASES, ids=IDS)
def test_quiet_in_domain(fn: Callable[..., Any], sample: Any, nout: int) -> None:
    args = [np.array(s, dtype=np.float64) for s in sample]
    with warnings.catch_warnings(), np.errstate(all="raise"):
        warnings.simplefilter("error")
        outs = _call(fn, args, nout)
    for o in outs:
        assert np.all(np.isfinite(o))


@pytest.mark.parametrize(("fn", "sample", "nout"), CASES, ids=IDS)
def test_float32_preserved(fn: Callable[..., Any], sample: Any, nout: int) -> None:
    args = [np.array(s, dtype=np.float32) for s in sample]
    for o in _call(fn, args, nout):
        assert o.dtype == np.float32
    # A float32 array with Python floats stays float32 as well.
    mixed = [args[0]] + [float(s[0]) for s in sample[1:]]
    for o in _call(fn, mixed, nout):
        assert o.dtype == np.float32


@pytest.mark.parametrize(("fn", "sample", "nout"), CASES, ids=IDS)
def test_integers_become_float64(
    fn: Callable[..., Any], sample: Any, nout: int
) -> None:
    args = [
        np.ceil(np.array(s)).astype(np.int64) + (i == 0) for i, s in enumerate(sample)
    ]
    if fn is eq.twi:  # the slope must stay inside (0, pi/2)
        args[1] = np.array([1, 1, 1])
    for o in _call(fn, args, nout):
        assert o.dtype == np.float64


@pytest.mark.parametrize(("fn", "sample", "nout"), CASES, ids=IDS)
def test_nan_propagates(fn: Callable[..., Any], sample: Any, nout: int) -> None:
    for k in range(len(sample)):
        args = [np.array(s, dtype=np.float64) for s in sample]
        args[k][1] = np.nan
        for o in _call(fn, args, nout):
            assert np.isnan(o[1]), (fn.__name__, k)
            assert np.all(np.isfinite(np.delete(o, 1))), (fn.__name__, k)


@pytest.mark.parametrize(("fn", "sample", "nout"), CASES, ids=IDS)
def test_broadcasting_and_no_mutation(
    fn: Callable[..., Any], sample: Any, nout: int
) -> None:
    args = [np.array(s, dtype=np.float64) for s in sample]
    shaped = [
        a.reshape(3, 1) if i == 0 else a[:1].reshape(1, 1) * np.ones((1, 4))
        for i, a in enumerate(args)
    ]
    before = [a.copy() for a in shaped]
    for o in _call(fn, shaped, nout):
        assert o.shape == (3, 4)
    for a, b in zip(shaped, before, strict=True):
        assert np.array_equal(a, b)


@pytest.mark.parametrize(("fn", "sample", "nout"), CASES, ids=IDS)
def test_scalar_in_scalar_out(fn: Callable[..., Any], sample: Any, nout: int) -> None:
    for o in _call(fn, [s[1] for s in sample], nout):
        assert o.ndim == 0


@pytest.mark.parametrize(("fn", "sample", "nout"), CASES, ids=IDS)
def test_list_inputs(fn: Callable[..., Any], sample: Any, nout: int) -> None:
    lists = [list(s) for s in sample]
    arrays = [np.array(s, dtype=np.float64) for s in sample]
    for a, b in zip(_call(fn, lists, nout), _call(fn, arrays, nout), strict=True):
        assert a.dtype == np.float64
        assert np.array_equal(a, b)


# ---------------------------------------------------------------- properties


@prop
@SET
@given(pos_depth, depth, st.floats(0.01, 100.0))
def test_aridity_homogeneous_and_nonneg(p: float, e: float, c: float) -> None:
    a = eq.aridity_index(e, p)
    assert a >= 0.0
    assert close(
        eq.aridity_index(c * e, c * p), a, rel=1e-12, abs_=1e-300
    )  # subnormals


@prop
@SET
@given(phi, omega)
def test_budyko_bounds(f: float, w: float) -> None:
    r = eq.budyko_fu_ratio(f, w)
    tol = 1e-12 * (1.0 + f)
    assert -tol <= r <= min(1.0, f) + tol


@prop
@SET
@given(phi, phi, st.floats(1.01, 4.0))
def test_budyko_monotone_in_phi(f1: float, f2: float, w: float) -> None:
    lo, hi = sorted((f1, f2))
    assert eq.budyko_fu_ratio(lo, w) <= eq.budyko_fu_ratio(hi, w) + 1e-12 * (1.0 + hi)


@prop
@SET
@given(st.floats(1.0, 4.0))
def test_budyko_limits(w: float) -> None:
    assert eq.budyko_fu_ratio(0.0, w) == 0.0
    assert close(
        eq.budyko_fu_ratio(1.0, w), 2.0 - 2.0 ** (1.0 / w), rel=1e-12, abs_=1e-15
    )
    assert close(eq.budyko_fu_ratio(0.7, 1.0), 0.0, abs_=1e-15)


@prop
@SET
@given(depth, depth)
def test_aet_bounds(p: float, e: float) -> None:
    aet = eq.aet_budyko(p, e)
    tol = 1e-12 * (1.0 + p + e)
    assert -tol <= aet <= min(p, e) + tol


@prop
@SET
@given(pos_depth, pos_depth)
def test_aet_symmetric(p: float, e: float) -> None:
    assert close(eq.aet_budyko(p, e), eq.aet_budyko(e, p), rel=1e-9, abs_=1e-9)


@prop
@SET
@given(depth, depth, st.floats(0.01, 100.0))
def test_aet_homogeneous_degree_one(p: float, e: float, c: float) -> None:
    assert close(
        eq.aet_budyko(c * p, c * e), c * eq.aet_budyko(p, e), rel=1e-9, abs_=1e-9
    )


@prop
@SET
@given(depth, depth, depth, depth)
def test_aet_minkowski_daily_le_monthly(
    p1: float, e1: float, p2: float, e2: float
) -> None:
    lhs = eq.aet_budyko(p1, e1) + eq.aet_budyko(p2, e2)
    assert lhs <= eq.aet_budyko(p1 + p2, e1 + e2) + 1e-9 * (1.0 + p1 + p2 + e1 + e2)


def test_aet_zero_limits() -> None:
    assert eq.aet_budyko(100.0, 0.0) == 0.0
    assert eq.aet_budyko(0.0, 100.0) == 0.0
    assert eq.aet_budyko(-1.0, 100.0) == 0.0  # the kernel's PPT <= 0 branch


@prop
@SET
@given(st.floats(-60.0, 60.0), depth)
def test_aet_gated_cases(t: float, aet: float) -> None:
    g = eq.aet_gated(t, aet)
    assert g == (aet if t > 0.0 else 0.0)
    assert 0.0 <= g <= aet


@prop
@SET
@given(depth, depth)
def test_peff_budyko_bounds_and_trad_below(p: float, e: float) -> None:
    pb = eq.peff_budyko(p, e)
    tol = 1e-9 * (1.0 + p + e)
    assert -tol <= pb <= p + tol
    assert eq.peff_trad(p, e) <= pb + tol


def test_peff_budyko_limits() -> None:
    assert eq.peff_budyko(500.0, 0.0) == 500.0
    assert eq.peff_budyko(0.0, 100.0) == 0.0


@prop
@SET
@given(st.floats(-3000.0, 3000.0), st.floats(-3000.0, 3000.0))
def test_peff_trad_cases(p: float, e: float) -> None:
    r = eq.peff_trad(p, e)
    assert r >= 0.0
    assert r == (p - e if e <= p else 0.0)


@prop
@SET
@given(st.integers(1, 10_000_000), st.floats(0.1, 1000.0))
def test_sca_square_cells(n: int, c: float) -> None:
    a = eq.specific_catchment_area(float(n), c, c, c)
    assert close(a, n * c, rel=1e-14, abs_=0.0)
    assert a >= c * (1.0 - 1e-15)


@prop
@SET
@given(
    st.floats(0.5, 1e7),
    st.floats(0.001, 1.5),
    st.floats(0.001, 1.5),
    st.floats(1.01, 1e3),
)
def test_twi_monotone_and_scale(a: float, b1: float, b2: float, k: float) -> None:
    lo, hi = sorted((b1, b2))
    assert eq.twi(a, lo) >= eq.twi(a, hi)
    assert close(eq.twi(k * a, lo), eq.twi(a, lo) + math.log(k), rel=1e-12, abs_=1e-12)


@prop
@SET
@given(st.floats(0.5, 1e7), st.floats(0.0, 1.5), st.floats(1e-4, 0.1))
def test_twi_floored(a: float, b: float, t: float) -> None:
    v = eq.twi_floored(a, b, t)
    assert v <= math.log(a / t) + 1e-12 * abs(math.log(a / t)) + 1e-12
    if math.tan(b) >= t and b > 0.0:
        assert close(v, eq.twi(a, b), rel=1e-12, abs_=1e-12)
    assert close(eq.twi_floored(a, 0.0), math.log(a / 0.001), rel=1e-12, abs_=1e-12)


@prop
@SET
@given(st.lists(lam, min_size=1, max_size=12).filter(lambda xs: max(xs) > 1e-3))
def test_mcwi_sum_is_n_and_nonneg(xs: list[float]) -> None:
    alpha = eq.mcwi_alpha(*xs)
    assert len(alpha) == len(xs)
    assert all(a >= 0.0 for a in alpha)
    assert close(sum(alpha), float(len(xs)), rel=1e-12, abs_=1e-12)
    for x, a in zip(xs, alpha, strict=True):
        if x <= 0.0:
            assert a == 0.0


@prop
@SET
@given(st.lists(st.floats(0.01, 25.0), min_size=1, max_size=12), st.floats(0.01, 100.0))
def test_mcwi_scale_invariant(xs: list[float], c: float) -> None:
    a = eq.mcwi_alpha(*xs)
    b = eq.mcwi_alpha(*[c * x for x in xs])
    assert close(b, a, rel=1e-12, abs_=1e-12)


def test_mcwi_constant_field_and_witness() -> None:
    assert eq.mcwi_alpha(6.0, 6.0, 6.0) == (1.0, 1.0, 1.0)
    assert eq.mcwi_alpha(1.0, 1.0, 4.0) == (0.5, 0.5, 2.0)
    with pytest.raises(TypeError):
        eq.mcwi_alpha()


def test_mcwi_alpha_field_excludes_nodata() -> None:
    lam_ = np.array([[1.0, 1.0], [4.0, np.nan]])
    alpha = eq.mcwi_alpha_field(lam_)
    assert np.isnan(alpha[1, 1])
    assert np.allclose(alpha[~np.isnan(alpha)], [0.5, 0.5, 2.0], rtol=1e-15)
    # The whole-field form equals the variadic kernel on the valid cells.
    assert np.allclose(np.array(eq.mcwi_alpha(1.0, 1.0, 4.0)), [0.5, 0.5, 2.0], rtol=0)
    assert np.all(np.isnan(eq.mcwi_alpha_field(np.array([np.nan, np.nan]))))
    assert np.all(np.isnan(eq.mcwi_alpha_field(np.array([-1.0, 0.0, np.nan]))))
    assert (
        eq.mcwi_alpha_field(np.array([1.0, 3.0], dtype=np.float32)).dtype == np.float32
    )


@prop
@SET
@given(st.lists(st.floats(0.01, 25.0), min_size=2, max_size=12), st.floats(0.0, 2000.0))
def test_redistribution_conserves_constant_peff(xs: list[float], p: float) -> None:
    alpha = eq.mcwi_alpha(*xs)
    total = sum(eq.redistributed_flux(a, p) for a in alpha)
    assert close(total, len(xs) * p, rel=1e-12, abs_=1e-9)


def test_redistribution_counterexample() -> None:
    alpha, peff = (0.5, 0.5, 2.0), (5.0, 10.0, 15.0)
    f = [eq.redistributed_flux(a, p) for a, p in zip(alpha, peff, strict=True)]
    assert sum(f) == 37.5  # not 30: conservation needs constant P_eff


def test_omega_constant() -> None:
    assert OMEGA_FU == 2.63


def test_rejects_multi_output_namedtuple() -> None:
    # terrain.slope_from_gradient returns Slope(beta_rad, slope_percent); passed whole
    # as beta it would broadcast both outputs as an extra axis.
    from eemt_core import terrain as tr

    with pytest.raises(TypeError, match="Slope"):
        eq.twi(100.0, tr.slope_from_gradient(0.1, 0.2))
    assert np.shape(eq.twi(100.0, tr.slope_from_gradient(0.1, 0.2).beta_rad)) == ()
    assert np.shape(eq.twi((100.0, 200.0), 0.3)) == (2,)
