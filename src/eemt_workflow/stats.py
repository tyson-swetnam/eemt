# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""EEMT workflow: statistics for the multi-year reports.

One documented convention for every report (SDR-063 A): the sample standard deviation
(ddof = 1) for every reported "+/-" and for z-scores; one z-score floor (sigma at or
below it gives NaN, never a clamp); rolling means never zero-padded. Two-sample tests
use Student's t with Welch-Satterthwaite degrees of freedom, and a trend is tested with
the t test of the regression slope (SDR-062 A).

The Student-t tail is computed here from the regularized incomplete beta function
(continued fraction, Lentz's method); no SciPy dependency. NaN marks missing values.
Series run along ``axis`` (default 0: years first, so a stack of rasters
``(n_years, rows, cols)`` gives per-pixel statistics).
"""

from __future__ import annotations

import math
from typing import Any, Literal, NamedTuple

import numpy as np
from numpy.typing import ArrayLike, NDArray

from eemt_core._registry import equation

__all__ = [
    "Summary",
    "WelchResult",
    "betainc_regularized",
    "describe",
    "ols_slope",
    "ols_total_change",
    "pearson_r",
    "rolling_mean",
    "slope_p_value",
    "variance",
    "welch_df",
    "welch_p",
    "welch_t",
    "welch_test",
    "zscore_monthly",
]

#: z-score floor on the standard deviation (scripts/eemt_zscore_animation.py:127;
#: SDR-063 A).
ZSCORE_SIGMA_FLOOR = 0.001
#: Default clip of z-scores (registry row support.zscore_monthly); state it in captions.
ZSCORE_CLIP = 5.0


def _float_array(x: ArrayLike) -> NDArray[np.floating[Any]]:
    a = np.asarray(x)
    if not np.issubdtype(a.dtype, np.floating):
        a = a.astype(np.float64)
    return a


def _floats(*xs: ArrayLike) -> list[NDArray[np.floating[Any]]]:
    for x in xs:
        # A multi-output result (Slope, Northness, WelchResult, ...) is a NamedTuple;
        # NumPy would broadcast all of its outputs as an extra leading axis without
        # any error. Callers must pass one field (e.g. ``northness(p, q).n``).
        if isinstance(x, tuple) and hasattr(x, "_fields"):
            raise TypeError(
                f"got a {type(x).__name__} result with fields {x._fields}; "
                "pass one of its fields, not the whole result"
            )
    # Python scalars stay weak (a float32 array with a Python float stays float32);
    # lists and other sequences become arrays first: np.result_type would read a list
    # as a structured-dtype description.
    ys = [
        x if isinstance(x, (int, float, np.ndarray, np.generic)) else np.asarray(x)
        for x in xs
    ]
    dt = np.result_type(*ys)
    if not np.issubdtype(dt, np.floating):
        dt = np.dtype(np.float64)
    return [np.asarray(y, dtype=dt) for y in ys]


def _out(a: Any) -> Any:
    a = np.asarray(a)
    return a[()] if a.ndim == 0 else a


def _pair(x: ArrayLike, y: ArrayLike, axis: int) -> tuple[NDArray[Any], NDArray[Any]]:
    """``x`` and ``y`` broadcast together; a 1-D series is laid along ``axis`` of the
    other argument (e.g. the years against a stack of rasters)."""
    xa, ya = _floats(x, y)
    if xa.ndim == 1 and ya.ndim > 1:
        shape = [1] * ya.ndim
        shape[axis] = -1
        xa = xa.reshape(shape)
    elif ya.ndim == 1 and xa.ndim > 1:
        shape = [1] * xa.ndim
        shape[axis] = -1
        ya = ya.reshape(shape)
    xb, yb = np.broadcast_arrays(xa, ya)
    return xb, yb


# ------------------------------------------------------------------ dispersion


@equation("support.variance_estimators")
def variance(x: ArrayLike, ddof: int = 1, axis: int | None = 0) -> Any:
    """Variance ``sum (x_i - mean)^2 / (n - ddof)`` along ``axis`` (None: all values).

    ``ddof = 1`` (default, SDR-063 A) is the sample variance s^2, ``ddof = 0`` the
    population variance; ``s^2 = n/(n-1) sigma_pop^2``. Needs ``n > ddof`` (otherwise
    NaN). A NaN in a series makes its variance NaN.

    Source: textbook definitions (registry verification "recalled"); SDR-063 A.
    """
    a = _float_array(x)
    if axis is None:
        a = a.reshape(-1)
        axis = 0
    n = a.shape[axis]
    if n - ddof <= 0:
        shape = list(a.shape)
        del shape[axis]
        return _out(np.full(shape, np.nan, dtype=a.dtype))
    mean = a.mean(axis=axis, keepdims=True)
    d = a - mean
    return _out((d * d).sum(axis=axis) / a.dtype.type(n - ddof))


@equation("support.zscore_monthly")
def zscore_monthly(
    x: ArrayLike,
    *,
    axis: int = 0,
    sigma_floor: float = ZSCORE_SIGMA_FLOOR,
    clip: float | None = ZSCORE_CLIP,
) -> Any:
    """Standardised anomaly ``z = (x - mu) / sigma`` of each value against the other
    years of the same month and pixel.

    ``x`` holds one calendar month's values with the years along ``axis`` (for a stack
    ``(n_years, 12, rows, cols)`` the months and pixels are independent). ``mu`` and
    ``sigma`` (sample standard deviation, ddof = 1, SDR-063 A) are taken over the
    non-NaN years; a series with fewer than 2 values or with ``sigma <= sigma_floor``
    gives NaN (missing, never a clamp). ``clip`` (default 5, the registry row's value;
    ``None`` for none) limits ``|z|`` and must be stated in a figure caption.

    Source: standard score (registry verification "recalled"); conventions SDR-063 A.
    Nodata sentinels (e.g. Daymet -9999) must be NaN before this is called.
    """
    a = _float_array(x)
    valid = ~np.isnan(a)
    n = valid.sum(axis=axis, keepdims=True)
    filled = np.where(valid, a, 0.0)
    with np.errstate(invalid="ignore", divide="ignore"):
        mu = filled.sum(axis=axis, keepdims=True) / n
        d = np.where(valid, a - mu, 0.0)
        sigma = np.sqrt((d * d).sum(axis=axis, keepdims=True) / (n - 1))
        ok = (n >= 2) & (sigma > sigma_floor)
        z = np.where(ok, (a - mu) / np.where(ok, sigma, 1.0), np.nan)
    if clip is not None:
        z = np.clip(z, -clip, clip)
    return _out(z.astype(a.dtype, copy=False))


class Summary(NamedTuple):
    """Summary of one sample (:func:`describe`). ``sd`` is the sample standard
    deviation (ddof = 1); quartiles use NumPy's default linear interpolation."""

    n: int
    mean: float
    median: float
    sd: float
    min: float
    max: float
    q25: float
    q75: float
    iqr: float


def describe(x: ArrayLike) -> Summary:
    """Summary statistics of a 1-D sample, the convention of every reported "+/-"
    (SDR-063 A): ``n``, mean, median, sample standard deviation ``s = sqrt(variance(x,
    ddof=1))`` (NaN for n < 2), min, max, the 25th and 75th percentiles (linear
    interpolation between order statistics, NumPy's default) and their difference.

    The sample must be non-empty; a NaN in it makes every statistic NaN (filter
    incomplete records first). Source: textbook definitions; SDR-063 A.
    """
    a = np.asarray(x, dtype=np.float64).reshape(-1)
    if a.size == 0:
        raise ValueError("describe() needs at least one value")
    q25, q50, q75 = (float(v) for v in np.percentile(a, [25.0, 50.0, 75.0]))
    return Summary(
        n=int(a.size),
        mean=float(a.mean()),
        median=q50,
        sd=float(np.sqrt(variance(a, ddof=1))),
        min=float(a.min()),
        max=float(a.max()),
        q25=q25,
        q75=q75,
        iqr=q75 - q25,
    )


# ------------------------------------------------------------------------ Welch


@equation("support.welch_t_statistic")
def welch_t(
    mean1: ArrayLike,
    var1: ArrayLike,
    n1: ArrayLike,
    mean2: ArrayLike,
    var2: ArrayLike,
    n2: ArrayLike,
) -> Any:
    """Welch two-sample t statistic ``(mean1 - mean2) / sqrt(var1/n1 + var2/n2)``.

    ``var`` are sample variances (ddof = 1), ``n`` the group sizes (>= 2). A zero
    standard error (both variances 0) is outside the domain and gives NaN.

    Source: Welch 1947, Biometrika 34:28-35 (registry verification "recalled");
    SDR-062 A.
    """
    m1, v1, k1, m2, v2, k2 = _floats(mean1, var1, n1, mean2, var2, n2)
    se2 = v1 / k1 + v2 / k2
    pos = se2 > 0.0
    t = (m1 - m2) / np.sqrt(np.where(pos, se2, 1.0))
    return _out(np.where(pos, t, np.nan).astype(m1.dtype, copy=False))


@equation("support.welch_satterthwaite_df")
def welch_df(var1: ArrayLike, n1: ArrayLike, var2: ArrayLike, n2: ArrayLike) -> Any:
    """Welch-Satterthwaite degrees of freedom
    ``(a + b)^2 / (a^2/(n1-1) + b^2/(n2-1))`` with ``a = var1/n1``, ``b = var2/n2``.

    ``min(n1, n2) - 1 <= nu <= n1 + n2 - 2``. Both variances zero is outside the domain
    and gives NaN.

    Source: Satterthwaite 1946, Biometrics Bulletin 2:110-114; Welch 1947 (registry
    verification "recalled"); SDR-062 A.
    """
    v1, k1, v2, k2 = _floats(var1, n1, var2, n2)
    a = v1 / k1
    b = v2 / k2
    den = a * a / (k1 - 1.0) + b * b / (k2 - 1.0)
    pos = den > 0.0
    nu = (a + b) * (a + b) / np.where(pos, den, 1.0)
    return _out(np.where(pos, nu, np.nan).astype(v1.dtype, copy=False))


_FPMIN = 1e-300
_EPS = 1e-16
_MAXIT = 100_000


def _betacf(a: float, b: float, x: float) -> float:
    """Continued fraction of the incomplete beta function (modified Lentz)."""
    qab, qap, qam = a + b, a + 1.0, a - 1.0
    c = 1.0
    d = 1.0 - qab * x / qap
    if abs(d) < _FPMIN:
        d = _FPMIN
    d = 1.0 / d
    h = d
    for m in range(1, _MAXIT + 1):
        m2 = 2 * m
        aa = m * (b - m) * x / ((qam + m2) * (a + m2))
        d = 1.0 + aa * d
        d = _FPMIN if abs(d) < _FPMIN else d
        c = 1.0 + aa / c
        c = _FPMIN if abs(c) < _FPMIN else c
        d = 1.0 / d
        h *= d * c
        aa = -(a + m) * (qab + m) * x / ((a + m2) * (qap + m2))
        d = 1.0 + aa * d
        d = _FPMIN if abs(d) < _FPMIN else d
        c = 1.0 + aa / c
        c = _FPMIN if abs(c) < _FPMIN else c
        d = 1.0 / d
        delta = d * c
        h *= delta
        if abs(delta - 1.0) <= _EPS:
            return h
    raise ArithmeticError(
        f"incomplete beta continued fraction did not converge (a={a}, b={b})"
    )


def _betainc(a: float, b: float, x: float, y: float) -> float:
    """``I_x(a, b)`` with ``y = 1 - x`` supplied separately (so it keeps its relative
    precision when x is close to 1)."""
    if math.isnan(a) or math.isnan(b) or math.isnan(x) or math.isnan(y):
        return math.nan
    if a <= 0.0 or b <= 0.0 or x < 0.0 or y < 0.0:
        return math.nan
    if x == 0.0:
        return 0.0
    if y == 0.0:
        return 1.0
    lbeta = math.lgamma(a) + math.lgamma(b) - math.lgamma(a + b)
    front = math.exp(a * math.log(x) + b * math.log(y) - lbeta)
    if x < (a + 1.0) / (a + b + 2.0):
        return front * _betacf(a, b, x) / a
    return 1.0 - front * _betacf(b, a, y) / b


def betainc_regularized(a: ArrayLike, b: ArrayLike, x: ArrayLike) -> Any:
    """Regularized incomplete beta function ``I_x(a, b)`` for ``a, b > 0``,
    ``0 <= x <= 1`` (NaN outside), elementwise.

    Continued fraction (Numerical Recipes 6.4) evaluated with the modified Lentz method,
    using the symmetry ``I_x(a, b) = 1 - I_{1-x}(b, a)`` where it converges faster.
    Relative accuracy about 1e-14 for moderate ``a, b`` (the log-beta prefactor loses
    roughly ``1e-16 * (a + b) log(a + b)`` for large parameters).
    """
    aa, bb, xx = _floats(a, b, x)
    f = np.frompyfunc(
        lambda p, q, r: _betainc(float(p), float(q), float(r), 1.0 - float(r)), 3, 1
    )
    return _out(
        np.asarray(f(aa, bb, xx), dtype=np.float64).astype(aa.dtype, copy=False)
    )


def _t_two_sided(t: float, nu: float) -> float:
    if math.isnan(t) or math.isnan(nu) or nu <= 0.0:
        return math.nan
    at = abs(t)
    if math.isinf(nu):
        return math.erfc(at / math.sqrt(2.0))
    # P(|T| > t) = I_x(nu/2, 1/2) with x = nu/(nu+t^2); 1 - x = t^2/(nu+t^2) is
    # computed directly. For huge |t| square nothing (t^2 would overflow and raise the
    # FP flag); work with log x = log nu - 2 log t (x itself may underflow): the heavy
    # tail of small nu still gives p > 0 there (nu = 1: p = 2/(pi t)).
    if at > 1e150:
        a = 0.5 * nu
        log_x = math.log(nu) - 2.0 * math.log(at)
        lbeta = math.lgamma(a) + math.lgamma(0.5) - math.lgamma(a + 0.5)
        # 1 - x rounds to 1 here, so the factor (1 - x)^(1/2) is 1.
        return math.exp(a * log_x - lbeta) * _betacf(a, 0.5, math.exp(log_x)) / a
    t2 = at * at
    s = nu + t2
    return _betainc(0.5 * nu, 0.5, nu / s, t2 / s)


_t_two_sided_u = np.frompyfunc(lambda t, nu: _t_two_sided(float(t), float(nu)), 2, 1)


@equation("support.welch_p_value")
def welch_p(t: ArrayLike, nu: ArrayLike) -> Any:
    """Two-sided p-value ``2 (1 - F_t(|t|; nu))`` of Student's t with ``nu > 0`` degrees
    of freedom (Welch-Satterthwaite ``nu`` for the Welch test, SDR-062 A), elementwise.

    Computed as ``I_{nu/(nu+t^2)}(nu/2, 1/2)`` (:func:`betainc_regularized`);
    ``nu = inf`` gives the normal limit ``erfc(|t|/sqrt 2)``, which is the legacy
    formula and is anti-conservative for small samples. ``nu <= 0`` gives NaN.

    Limits: each element runs a pure-Python continued fraction (about 10 us per
    element, ~0.9 s per 300 x 300 array), sized for report tables, not per-pixel maps
    of full rasters. The relative error grows for very large ``nu`` (the log-beta
    prefactor cancels): about 1e-7 at ``nu = 1e8``, 1e-5 at ``1e10``, 6e-5 at
    ``1e12``. A Welch df never exceeds ``n1 + n2 - 2``; pass ``nu = inf`` for the
    normal limit.

    Source: Welch 1947 with the Student t reference distribution (registry verification
    "recalled"); SDR-062 A.
    """
    tt, nn = _floats(t, nu)
    p = np.asarray(_t_two_sided_u(tt, nn), dtype=np.float64)
    return _out(p.astype(tt.dtype, copy=False))


class WelchResult(NamedTuple):
    """Welch test of two samples: statistic, Welch-Satterthwaite df, two-sided p."""

    t: Any
    df: Any
    p: Any


def welch_test(a: ArrayLike, b: ArrayLike, axis: int = 0) -> WelchResult:
    """Welch's unequal-variance t test of two samples along ``axis`` (sample variances,
    ddof = 1): :func:`welch_t`, :func:`welch_df` and :func:`welch_p` together. Each
    sample needs at least 2 values; a NaN in a sample makes the result NaN.
    """
    xa = _float_array(a)
    xb = _float_array(b)
    n1 = float(xa.shape[axis])
    n2 = float(xb.shape[axis])
    v1 = np.asarray(variance(xa, 1, axis))
    v2 = np.asarray(variance(xb, 1, axis))
    t = welch_t(xa.mean(axis=axis), v1, n1, xb.mean(axis=axis), v2, n2)
    nu = welch_df(v1, n1, v2, n2)
    return WelchResult(t, nu, welch_p(t, nu))


# ------------------------------------------------------------------------ trend


def _moments(x: ArrayLike, y: ArrayLike, axis: int) -> tuple[Any, Any, Any, int]:
    xa, ya = _pair(x, y, axis)
    dx = xa - xa.mean(axis=axis, keepdims=True)
    dy = ya - ya.mean(axis=axis, keepdims=True)
    sxy = (dx * dy).sum(axis=axis)
    sxx = (dx * dx).sum(axis=axis)
    syy = (dy * dy).sum(axis=axis)
    return sxx, sxy, syy, xa.shape[axis]


@equation("support.ols_trend")
def ols_slope(x: ArrayLike, y: ArrayLike, axis: int = 0) -> Any:
    """Least-squares slope ``sum (x - xbar)(y - ybar) / sum (x - xbar)^2`` of ``y`` on
    ``x`` along ``axis`` (unit of y per unit of x; per year for x = calendar years).

    Needs at least two distinct x (otherwise NaN). A 1-D ``x`` is laid along ``axis``
    of ``y``.

    Source: least squares (registry verification "recalled").
    """
    sxx, sxy, _, _ = _moments(x, y, axis)
    pos = sxx > 0.0
    return _out(np.where(pos, sxy / np.where(pos, sxx, 1.0), np.nan))


def ols_total_change(x: ArrayLike, y: ArrayLike, axis: int = 0) -> Any:
    """Total change of the linear trend over the record, ``slope * (x_max - x_min)``
    (registry row support.ols_trend: the span, 44 for 1980-2024, not the count)."""
    xa, ya = _pair(x, y, axis)
    span = xa.max(axis=axis) - xa.min(axis=axis)
    return _out(np.asarray(ols_slope(xa, ya, axis)) * span)


@equation("support.pearson_r2")
def pearson_r(x: ArrayLike, y: ArrayLike, axis: int = 0) -> Any:
    """Pearson correlation ``r`` of ``x`` and ``y`` along ``axis``, in ``[-1, 1]``;
    ``R^2 = r^2`` of the least-squares line with intercept.

    Needs n >= 2 and neither series constant (otherwise NaN).

    Source: standard definition (registry verification "recalled").
    """
    sxx, sxy, syy, _ = _moments(x, y, axis)
    den2 = sxx * syy
    pos = den2 > 0.0
    r = sxy / np.sqrt(np.where(pos, den2, 1.0))
    return _out(np.where(pos, np.clip(r, -1.0, 1.0), np.nan))


def slope_p_value(x: ArrayLike, y: ArrayLike, axis: int = 0) -> Any:
    """Two-sided p-value of the least-squares slope (t test with n - 2 degrees of
    freedom, ``t = r sqrt((n - 2) / (1 - r^2))``), the test SDR-062 A prescribes for a
    trend or correlation (not a split-half Welch test). Needs n >= 3."""
    sxx, sxy, syy, n = _moments(x, y, axis)
    if n < 3:
        return _out(np.full(np.shape(sxx), np.nan))
    r = np.asarray(pearson_r(x, y, axis))
    one_minus = 1.0 - r * r
    with np.errstate(divide="ignore", invalid="ignore"):
        t = np.where(
            one_minus > 0.0, r * np.sqrt((n - 2) / one_minus), np.copysign(np.inf, r)
        )
    t = np.where(np.isnan(r), np.nan, t)
    return welch_p(t, float(n - 2))


# --------------------------------------------------------------------- smoothing


@equation("support.rolling_mean_5yr")
def rolling_mean(
    x: ArrayLike,
    window: int = 5,
    *,
    axis: int = 0,
    edges: Literal["nan", "truncate"] = "nan",
) -> Any:
    """Centred rolling mean over an odd ``window`` (default 5 years) along ``axis``.

    The result has the length of ``x``. Where the window would run past either end,
    ``edges="nan"`` gives NaN (the 'valid' values only) and ``edges="truncate"`` the
    mean of the values that exist (a shorter window). The series is never zero-padded
    (SDR-063 A: the legacy ``np.convolve(mode='same')`` gave 3c/5 and 4c/5 at the ends
    of a constant series c).

    Source: none; a plotting convention labelled "5-yr rolling mean" in the published
    figure (registry verification "unsourced"); edge rule SDR-063 A.
    """
    if window < 1 or window % 2 == 0:
        raise ValueError(f"window must be a positive odd integer, got {window}")
    if edges not in ("nan", "truncate"):
        raise ValueError(f"edges must be 'nan' or 'truncate', got {edges!r}")
    a = np.moveaxis(_float_array(x), axis, 0)
    n = a.shape[0]
    h = window // 2
    out = np.full(a.shape, np.nan, dtype=a.dtype)
    if n >= window:
        win = np.lib.stride_tricks.sliding_window_view(a, window, axis=0)
        out[h : n - h] = win.mean(axis=-1)
    if edges == "truncate":
        for i in range(n):
            if i < h or i >= n - h:
                out[i] = a[max(0, i - h) : min(n, i + h + 1)].mean(axis=0)
    return _out(np.moveaxis(out, 0, axis))
