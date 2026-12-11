# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""eemt_core terrain equations (src/eemt_core/terrain.py).

Agreement with the Lean reference vectors is tested in tests/refvec/test_python_core.py;
this module checks the registry properties over the domain (hypothesis) and the array
contract (NaN, float32, broadcasting, no mutation, quiet errstate).
"""

from __future__ import annotations

import math
import warnings
from collections.abc import Callable, Sequence
from typing import Any

import numpy as np
import pytest
from hypothesis import assume, given, settings
from hypothesis import strategies as st

from eemt_core import terrain as tr

prop = pytest.mark.property
SET = settings(max_examples=300, deadline=None)
TWO_PI = 2.0 * math.pi

grad = st.floats(-1000.0, 1000.0)
elev = st.floats(-500.0, 9000.0)
cell = st.floats(0.01, 1e5)
coef = st.floats(-10.0, 10.0)


def close(a: Any, b: Any, rel: float = 1e-12, abs_: float = 1e-12) -> bool:
    return bool(np.all(np.abs(np.asarray(a) - np.asarray(b)) <= abs_ + rel * np.abs(b)))


def ang_close(a: float, b: float, tol: float = 1e-9, period: float = TWO_PI) -> bool:
    d = (a - b) % period
    return min(d, period - d) <= tol


CASES: list[tuple[Callable[..., Any], Sequence[Sequence[float]], int]] = [
    (
        tr.horn_dzdx,
        [[99.5, 1000.0, 8800.0], [99.0, 1000.0, 8650.0], [98.5, 1000.0, 8300.0],
         [101.5, 1000.0, 8500.0], [101.0, 1000.0, 8100.0], [100.5, 1000.0, 7600.0],
         [10.0, 30.0, 0.01]],
        1,
    ),
    (
        tr.horn_dzdy,
        [[99.5, 1000.0, 8800.0], [100.5, 1000.0, 8700.0], [101.5, 1000.0, 8500.0],
         [98.5, 1000.0, 8300.0], [99.5, 1000.0, 8000.0], [100.5, 1000.0, 7600.0],
         [10.0, 30.0, 1e5]],
        1,
    ),
    (tr.slope_from_gradient, [[0.0, -1.0, 1000.0], [0.0, 0.0, -1000.0]], 2),
    (tr.aspect_compass, [[0.0, -0.5, 1000.0], [-0.5, 0.0, -1000.0]], 1),
    (tr.aspect_ccw_east, [[0.0, -0.5, -1000.0], [0.0, 0.0, 1000.0]], 1),
    (tr.swap_angle_frame, [[0.0, 90.0, 359.0]], 1),
    (tr.northness, [[0.0, -0.3, 1000.0], [0.0, -0.4, -1000.0]], 2),
]  # fmt: skip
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
    mixed = [args[0]] + [float(s[0]) for s in sample[1:]]
    for o in _call(fn, mixed, nout):
        assert o.dtype == np.float32


@pytest.mark.parametrize(("fn", "sample", "nout"), CASES, ids=IDS)
def test_integers_become_float64(
    fn: Callable[..., Any], sample: Any, nout: int
) -> None:
    args = [np.round(np.array(s)).astype(np.int64) + 1 for s in sample]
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
    want = np.broadcast_shapes(*(a.shape for a in shaped))
    for o in _call(fn, shaped, nout):
        assert o.shape == want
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


# ---------------------------------------------------------------- Horn gradient


def _window(c: Sequence[float], h: float) -> dict[str, float]:
    """z = a + b x + c y + d x^2 + e x y + f y^2 sampled on the 3x3 stencil (x east,
    y north, spacing h)."""
    a, b, cc, d, e, f = c

    def z(x: float, y: float) -> float:
        return a + b * x + cc * y + d * x * x + e * x * y + f * y * y

    return {
        "nw": z(-h, h), "n": z(0, h), "ne": z(h, h),
        "w": z(-h, 0), "e": z(h, 0),
        "sw": z(-h, -h), "s": z(0, -h), "se": z(h, -h),
    }  # fmt: skip


@prop
@SET
@given(st.lists(coef, min_size=6, max_size=6), st.floats(0.5, 100.0))
def test_horn_exact_on_quadratics(c: list[float], h: float) -> None:
    w = _window(c, h)
    p = tr.horn_dzdx(w["nw"], w["w"], w["sw"], w["ne"], w["e"], w["se"], h)
    q = tr.horn_dzdy(w["nw"], w["n"], w["ne"], w["sw"], w["s"], w["se"], h)
    scale = 1e-9 * (1.0 + sum(abs(x) for x in c) * (1.0 + h))
    assert abs(p - c[1]) <= scale
    assert abs(q - c[2]) <= scale


def test_horn_cubic_counterexample() -> None:
    # z = x^3, dx = 2: Horn returns dx^2 = 4; the derivative at the centre is 0.
    assert tr.horn_dzdx(-8.0, -8.0, -8.0, 8.0, 8.0, 8.0, 2.0) == 4.0


@prop
@SET
@given(st.lists(elev, min_size=6, max_size=6), cell, st.floats(-500.0, 500.0))
def test_horn_shift_mirror_scale(z: list[float], d: float, k: float) -> None:
    p = tr.horn_dzdx(*z, d)
    tol = 1e-9 * (1.0 + max(abs(x) for x in z) / d)
    assert close(tr.horn_dzdx(*[x + k for x in z], d), p, rel=1e-9, abs_=tol)
    mirrored = z[3:] + z[:3]  # swap the west and east columns
    assert close(tr.horn_dzdx(*mirrored, d), -p, rel=0.0, abs_=0.0)
    assert close(tr.horn_dzdx(*z, 2.0 * d), p / 2.0, rel=1e-15, abs_=1e-300)


def test_horn_gradient_raster() -> None:
    y, x = np.mgrid[0:5, 0:6].astype(np.float64)
    dem = 100.0 + 0.3 * (x * 10.0) - 0.2 * (-y * 10.0)  # row 0 is north: y_north = -row
    before = dem.copy()
    p, q = tr.horn_gradient(dem, 10.0, 10.0)
    assert np.array_equal(dem, before)
    assert np.all(np.isnan(p[0])) and np.all(np.isnan(p[-1]))
    assert np.all(np.isnan(p[:, 0])) and np.all(np.isnan(q[:, -1]))
    assert np.allclose(p[1:-1, 1:-1], 0.3, rtol=0, atol=1e-12)
    assert np.allclose(q[1:-1, 1:-1], -0.2, rtol=0, atol=1e-12)
    dem32 = dem.astype(np.float32)
    dem32[2, 2] = np.nan
    p32, _ = tr.horn_gradient(dem32, 10.0, 10.0)
    assert p32.dtype == np.float32
    assert (
        np.isnan(p32[1:4, 1]).all() and np.isnan(p32[1:4, 3]).all()
    )  # window holds NaN
    assert not np.isnan(p32[2, 2])  # the centre cell is not part of its own stencil
    with pytest.raises(ValueError):
        tr.horn_gradient(np.zeros(4), 1.0, 1.0)


# ------------------------------------------------------------------------- slope


@prop
@SET
@given(grad, grad)
def test_slope_bounds_and_tan(p: float, q: float) -> None:
    s = tr.slope_from_gradient(p, q)
    g = math.sqrt(p * p + q * q)  # as the kernel (p*p may underflow)
    assert 0.0 <= s.beta_rad < math.pi / 2.0
    assert (s.beta_rad == 0.0) == (g == 0.0)
    assert close(math.tan(s.beta_rad), g, rel=1e-11, abs_=1e-300)
    assert close(s.slope_percent, 100.0 * g, rel=1e-15, abs_=1e-300)


# ------------------------------------------------------------------------ aspect


@prop
@SET
@given(grad, grad)
def test_aspect_compass_range_and_downslope(p: float, q: float) -> None:
    assume(math.hypot(p, q) > 1e-6)
    c = tr.aspect_compass(p, q)
    assert 0.0 <= c < TWO_PI
    g = math.hypot(p, q)
    assert close(math.sin(c), -p / g, abs_=1e-12)
    assert close(math.cos(c), -q / g, abs_=1e-12)


@prop
@SET
@given(grad, grad, st.floats(1e-3, 1e3))
def test_aspect_compass_scale_and_negation(p: float, q: float, k: float) -> None:
    assume(math.hypot(p, q) > 1e-6)
    c = tr.aspect_compass(p, q)
    assert ang_close(tr.aspect_compass(k * p, k * q), c)
    assert ang_close(tr.aspect_compass(-p, -q), c + math.pi)


def test_aspect_compass_cardinals_and_wrap() -> None:
    g = 0.5
    assert tr.aspect_compass(0.0, -g) == 0.0  # north-facing
    assert close(tr.aspect_compass(-g, 0.0), math.pi / 2.0)
    assert close(tr.aspect_compass(0.0, g), math.pi)
    assert close(tr.aspect_compass(g, 0.0), 3.0 * math.pi / 2.0)
    assert tr.aspect_compass(1e-17, -1.0) == 0.0  # -1e-17 + 2 pi rounds to 2 pi


@prop
@SET
@given(grad, grad)
def test_aspect_ccw_east_range_and_frames(p: float, q: float) -> None:
    assume(math.hypot(p, q) > 1e-6)
    theta = tr.aspect_ccw_east(p, q)
    assert 0.0 < theta <= 360.0
    c_deg = math.degrees(tr.aspect_compass(p, q))
    assert ang_close(theta, 90.0 - c_deg, tol=1e-8, period=360.0)
    assert ang_close(tr.swap_angle_frame(theta), c_deg, tol=1e-8, period=360.0)


def test_aspect_ccw_east_cardinals_and_flat() -> None:
    assert tr.aspect_ccw_east(0.0, 0.0) == 0.0
    assert close(tr.aspect_ccw_east(0.0, -0.5), 90.0, abs_=1e-10)
    assert close(tr.aspect_ccw_east(0.5, 0.0), 180.0, abs_=1e-10)
    assert close(tr.aspect_ccw_east(0.0, 0.5), 270.0, abs_=1e-10)
    assert tr.aspect_ccw_east(-0.5, 0.0) == 360.0  # east is 360, not 0


@prop
@SET
@given(st.floats(0.0, 360.0, exclude_max=True))
def test_swap_frame_involution(a: float) -> None:
    b = tr.swap_angle_frame(a)
    assert 0.0 <= b < 360.0
    assert ang_close(tr.swap_angle_frame(b), a, tol=1e-10, period=360.0)


def test_swap_frame_cardinals() -> None:
    table = {0.0: 90.0, 90.0: 0.0, 180.0: 270.0, 270.0: 180.0, 360.0: 90.0}
    for a, b in table.items():
        assert tr.swap_angle_frame(a) == b


# --------------------------------------------------------------------- northness


@prop
@SET
@given(grad, grad)
def test_northness_bounds_and_documented_form(p: float, q: float) -> None:
    n, n_ang = tr.northness(p, q)
    beta = tr.slope_from_gradient(p, q).beta_rad
    assert -1.0 < n < 1.0
    if math.hypot(p, q) > 1e-150:  # below that p*p + q*q underflows and beta = 0
        assert abs(n) <= math.sin(beta) * (1.0 + 1e-12)
    assert close(n_ang, n, rel=1e-9, abs_=1e-12)


@prop
@SET
@given(grad, grad, grad)
def test_northness_decreasing_in_q(p: float, q1: float, q2: float) -> None:
    lo, hi = sorted((q1, q2))
    assert tr.northness(p, lo).n >= tr.northness(p, hi).n - 1e-15


@prop
@SET
@given(st.floats(1e-3, 1e3))
def test_northness_limits(g: float) -> None:
    beta = math.atan(g)
    assert tr.northness(0.0, 0.0).n == 0.0
    assert close(tr.northness(0.0, -g).n, math.sin(beta))  # due north
    assert close(tr.northness(0.0, g).n, -math.sin(beta))  # due south
    assert tr.northness(-g, 0.0).n == 0.0  # due east


def test_northness_feeds_npp_topo() -> None:
    from eemt_core import equations as eq

    n = tr.northness(np.array([0.0, 0.0]), np.array([-1.0, 1.0])).n
    npp = eq.npp_topo(np.array([1500.0, 1500.0]), n)
    assert npp[0] > npp[1] >= 100.0


def test_rejects_multi_output_namedtuple() -> None:
    s = tr.slope_from_gradient(0.1, 0.2)
    with pytest.raises(TypeError, match="Slope"):
        tr.northness(s, 0.2)
    with pytest.raises(TypeError, match="Northness"):
        tr.aspect_compass(tr.northness(0.1, 0.2), 0.2)
    assert np.shape(tr.northness((0.1, 0.3), 0.2).n) == (2,)
