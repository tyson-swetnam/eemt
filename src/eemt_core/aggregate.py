# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""EEMT core: temporal aggregation (registry family ``time``).

Monthly and annual totals and means of a daily series on the SDR-018 A calendars
(:mod:`eemt_core.calendar`), the day-weighted annual mean (SDR-039 A), and the share of
an annual rate that falls in a period (SDR-002 A).

A daily series is an array whose ``axis`` (default 0) runs over the days of one
calendar year, day 1 first: 365 entries for the non-leap and Daymet-leap calendars, 366
for the leap calendar. Totals and means are defined on complete periods only
(SDR-041 A): a NaN on any day of the period gives NaN for the period, as
``r.series -n`` does. Sums are left folds in ascending day (month) order, as the Lean
kernels write them, so results agree with the reference vectors to rounding.

Lean: ``lean4-verification/EEMTKernel/Time.lean`` (namespace ``EEMT.Time``).
"""

from __future__ import annotations

from typing import Any

import numpy as np
from numpy.typing import ArrayLike, NDArray

from eemt_core._arrays import reject_multi_output, value
from eemt_core._registry import equation
from eemt_core.calendar import days_in_year, month_days, month_ranges

__all__ = [
    "annual_mean_weighted",
    "annual_rate_to_period",
    "annual_sum",
    "monthly_mean",
    "monthly_sum",
]

Float = float | NDArray[np.floating]


def _scalar_index(x: ArrayLike, name: str) -> int:
    """One integer-valued index (calendar code, month); never truncates a fraction."""
    reject_multi_output(x)
    a = np.asarray(x)
    if a.ndim != 0:
        raise ValueError(f"{name} must be a single value here, got shape {a.shape}")
    if a.dtype.kind in "iu":
        return int(a)
    if a.dtype.kind != "f":
        raise TypeError(f"{name} must be an integer-valued number, got dtype {a.dtype}")
    if np.isnan(a):
        raise ValueError(f"{name} must not be NaN")
    if not np.isfinite(a) or a != np.trunc(a):
        # As eemt_core.calendar: 5.5 is not month 5.
        raise ValueError(f"{name} must be integer-valued, got {a[()]!r}")
    return int(a)


def _days(calendar: ArrayLike, daily: ArrayLike, axis: int) -> tuple[int, NDArray[Any]]:
    """The calendar code and the daily series with its day axis first (a view)."""
    code = _scalar_index(calendar, "calendar")
    reject_multi_output(daily)
    x = np.asarray(daily)
    if x.ndim == 0:
        raise TypeError("daily must be an array with a day axis, got a single value")
    x = np.moveaxis(x, axis, 0)
    n = int(days_in_year(code))
    if x.shape[0] != n:
        raise ValueError(
            f"daily series has {x.shape[0]} days on axis {axis}; "
            f"calendar {code} has {n}"
        )
    return code, x


def _fold(code: int, x: NDArray[Any], month: int) -> Any:
    first, last = month_ranges(code, month)
    acc: Any = 0.0
    for d in range(int(first), int(last) + 1):
        acc = acc + x[d - 1]
    return acc


def _weight(days: Any, like: Any) -> Any:
    """A day count in the float dtype of ``like``, so float32 means stay float32 even
    when the calendar code is a float64 value (NaN codes stay NaN)."""
    d = np.asarray(days)
    like_dtype = np.asarray(like).dtype
    if like_dtype.kind == "f":
        dt = like_dtype
    else:
        dt = d.dtype if d.dtype.kind == "f" else np.dtype(np.float64)
    return d.astype(dt)[()]


@equation("time.monthly_sum")
def monthly_sum(
    calendar: ArrayLike, daily: ArrayLike, month: ArrayLike, axis: int = 0
) -> Float:
    """Monthly total of a daily series, ``X_m = sum_{d = s_m}^{e_m} x_d``.

    For additive quantities (precipitation, irradiation, insolation hours, daily
    energy); the unit is the daily amount's unit (Wh m-2 per day gives Wh m-2 per
    month).

    Args:
        calendar: :class:`eemt_core.calendar.Calendar` code (one value).
        daily: daily series, one year on ``axis``.
        month: month 1..12 (one value).
        axis: day axis of ``daily``.

    Returns:
        ``X_m``, NaN wherever any day of the month is NaN (SDR-041 A).

    Source: OSGeo/grass 8.5.0 raster/r.series (sum, ``-n`` propagates NULL).
    Lean: ``EEMT.Time.monthlySum``.
    """
    code, x = _days(calendar, daily, axis)
    return _fold(code, x, _scalar_index(month, "month"))


@equation("time.monthly_mean")
def monthly_mean(
    calendar: ArrayLike, daily: ArrayLike, month: ArrayLike, axis: int = 0
) -> Float:
    """Monthly mean of a daily series, ``xbar_m = X_m / D_m``.

    For state variables (temperature, vapour pressure) and mean amounts per day
    (daylight hours per day). Arguments as :func:`monthly_sum`.

    Source: OSGeo/grass 8.5.0 raster/r.series (average, ``-n``).
    Lean: ``EEMT.Time.monthlyMean``.
    """
    code, x = _days(calendar, daily, axis)
    m = _scalar_index(month, "month")
    return _fold(code, x, m) / float(month_days(code, m))


@equation("time.annual_sum")
def annual_sum(calendar: ArrayLike, daily: ArrayLike, axis: int = 0) -> Float:
    """Annual total from daily values, ``X_yr = sum_{m=1}^{12} X_m`` (all days).

    Arguments as :func:`monthly_sum`. NaN wherever any day is NaN (SDR-041 A).

    Source: definition (the calendar partition of ``time.month_doy_range``).
    Lean: ``EEMT.Time.annualSum``.
    """
    code, x = _days(calendar, daily, axis)
    acc: Any = 0.0
    for m in range(1, 13):
        acc = acc + _fold(code, x, m)
    return acc


@equation("time.annual_mean_weighted")
def annual_mean_weighted(calendar: ArrayLike, *monthly_means: ArrayLike) -> Float:
    """Day-weighted annual mean, ``xbar_yr = sum_m D_m xbar_m / N`` (SDR-039 A).

    Args:
        calendar: :class:`eemt_core.calendar.Calendar` code (broadcasts with the means).
        *monthly_means: the twelve monthly means, January first, as twelve arguments, or
            one array whose first axis has length 12.

    Returns:
        ``xbar_yr`` in the unit of the monthly means.

    Source: definition (day-weighted arithmetic mean).
    Lean: ``EEMT.Time.annualMeanWeighted``.
    """
    reject_multi_output(calendar, *monthly_means)
    if len(monthly_means) == 1:
        stack = np.asarray(monthly_means[0])
        if stack.ndim == 0 or stack.shape[0] != 12:
            raise ValueError(
                "one monthly argument must have 12 entries on its first axis"
            )
        months: list[Any] = list(stack)
    elif len(monthly_means) == 12:
        months = [value(x) for x in monthly_means]
    else:
        raise TypeError(
            "expected 12 monthly means (or one stacked array), "
            f"got {len(monthly_means)}"
        )
    acc: Any = 0.0
    for m, xbar in enumerate(months, start=1):
        acc = acc + _weight(month_days(calendar, m), xbar) * xbar
    return acc / _weight(days_in_year(calendar), acc)


@equation("time.annual_rate_to_period")
def annual_rate_to_period(
    rate_per_year: ArrayLike, n_days: ArrayLike, days_per_year: ArrayLike
) -> Float:
    """Amount accrued in a period from an annual rate, ``A_p = R n_p / N`` (SDR-002 A).

    Args:
        rate_per_year: annual rate ``R`` (e.g. NPP in g m-2 yr-1).
        n_days: days in the period ``n_p`` (1 for a day, ``D_m`` for a month).
        days_per_year: ``N`` of the same calendar (365 for Daymet, 366 for the leap
            table).

    Source: Rasmussen et al. 2005 doi:10.2136/sssaj2003.0283, Eq. 3 p.1269 (days/365).
    Lean: ``EEMT.Time.annualRateToPeriod``.
    """
    return value(rate_per_year) * value(n_days) / value(days_per_year)
