# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""EEMT core: calendar tables and lookups (registry family ``time``, SDR-018 A).

Three month-length tables: the non-leap Gregorian year (365 days), the leap Gregorian
year (366 days; only where a 366-day series exists, e.g. rsun-cli ``--year``), and the
Daymet V4 leap year (February 29 present, December 31 dropped, 365 days). Months and
days are 1-based (January = 1, January 1 = day 1). The r.sun day number is the Daymet
``yday`` in 1..365 in every year (SDR-018 A).

A calendar is selected by its code, :class:`Calendar` (0 non-leap, 1 leap, 2 Daymet
leap), as in the reference vectors. Index arguments (calendar code, month, day of year,
year) are integers or integer-valued floats. With integer input the result is an
integer (or boolean) value; with floating input it has that float dtype and is NaN where
an input is NaN. A finite index outside the row's domain, or a non-integral one, raises
``ValueError``: the Lean kernels totalise those inputs with 0, which is not a result.

Lean: ``lean4-verification/EEMTKernel/Time.lean`` (namespace ``EEMT.Time``).
"""

from __future__ import annotations

from enum import IntEnum
from typing import Any, NamedTuple

import numpy as np
from numpy.typing import ArrayLike, NDArray

from eemt_core._arrays import reject_multi_output
from eemt_core._registry import equation

__all__ = [
    "MONTH_DAYS_DAYMET_LEAP",
    "MONTH_DAYS_LEAP",
    "MONTH_DAYS_NONLEAP",
    "Calendar",
    "MonthRange",
    "MonthTable",
    "days_in_year",
    "daymet_calendar",
    "doy_to_month",
    "is_leap_year",
    "month_days",
    "month_ranges",
]


class Calendar(IntEnum):
    """Calendar codes of SDR-018 A (the ``calendar`` input of the reference vectors)."""

    #: Non-leap Gregorian year, 365 days.
    NONLEAP = 0
    #: Leap Gregorian year, 366 days (not a Daymet calendar).
    LEAP = 1
    #: Daymet V4 leap year: February 29 present, December 31 dropped, 365 days.
    DAYMET_LEAP = 2


_DAYS = np.array(
    [
        [31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31],
        [31, 29, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31],
        [31, 29, 31, 30, 31, 30, 31, 31, 30, 31, 30, 30],
    ],
    dtype=np.int64,
)
_DAYS.flags.writeable = False
#: Last day of year of each month, ``e_m = sum_{k <= m} D_k`` (shape 3 x 12).
_END = np.cumsum(_DAYS, axis=1)
_END.flags.writeable = False
#: First day of year of each month, ``s_m = e_m - D_m + 1``.
_START = _END - _DAYS + 1
_START.flags.writeable = False
_YEAR = _END[:, -1].copy()
_YEAR.flags.writeable = False


class _Index(NamedTuple):
    value: NDArray[np.int64]
    nan: NDArray[np.bool_]
    dtype: np.dtype[Any] | None


def _index(x: ArrayLike, name: str) -> _Index:
    """An integer index argument; NaN positions are recorded and replaced by 0."""
    reject_multi_output(x)
    a = np.asarray(x)
    if a.dtype.kind in "iu":
        return _Index(a.astype(np.int64), np.zeros(a.shape, dtype=bool), None)
    if a.dtype.kind != "f":
        raise TypeError(f"{name} must be integer-valued numbers, got dtype {a.dtype}")
    nan = np.isnan(a)
    filled = np.where(nan, 0.0, a)
    if not np.all(np.isfinite(filled)) or np.any(filled != np.trunc(filled)):
        raise ValueError(f"{name} must be integer-valued (or NaN), got {a!r}")
    return _Index(filled.astype(np.int64), nan, a.dtype)


def _check(ok: NDArray[np.bool_], idx: _Index, name: str, domain: str) -> None:
    bad = ~ok & ~idx.nan
    if np.any(bad):
        values = np.broadcast_to(idx.value, bad.shape)[bad]
        raise ValueError(f"{name} outside {domain}: {values[:5].tolist()}")


def _calendar(x: ArrayLike) -> _Index:
    c = _index(x, "calendar")
    _check((c.value >= 0) & (c.value <= 2), c, "calendar", "{0, 1, 2}")
    return c


def _month(x: ArrayLike) -> _Index:
    m = _index(x, "month")
    _check((m.value >= 1) & (m.value <= 12), m, "month", "1..12")
    return m


def _result(values: NDArray[Any], *idx: _Index) -> Any:
    """``values`` as int (or bool), or in the inputs' float dtype with NaN set."""
    floats = [i.dtype for i in idx if i.dtype is not None]
    if not floats:
        return np.asarray(values)[()]
    out = np.array(values, dtype=np.result_type(*floats))
    nan = np.zeros(out.shape, dtype=bool)
    for i in idx:
        nan = nan | i.nan
    out[nan] = np.nan
    return out[()]


def _safe(c: _Index) -> NDArray[np.int64]:
    """Calendar codes with NaN positions mapped to 0 (their result is NaN anyway)."""
    return np.where(c.nan, 0, c.value)


class MonthTable:
    """Days per month of one calendar, as a function of the 1-based month:
    ``table(m) = D_m`` for ``m`` in 1..12, vectorised over arrays.

    It is deliberately not a sequence (no ``table[i]``, no iteration): a 0-based
    ``table[1]`` next to a 1-based ``table(1)`` invited off-by-one errors. The twelve
    values, January first, are the tuple :attr:`days`.
    """

    __slots__ = ("__eemt_equations__", "_code", "days")

    def __init__(self, code: Calendar) -> None:
        self._code = Calendar(code)
        #: The twelve month lengths [d], January first (``days[0]`` is January).
        self.days: tuple[int, ...] = tuple(int(d) for d in _DAYS[self._code])

    @property
    def calendar(self) -> Calendar:
        """The :class:`Calendar` code of this table."""
        return self._code

    def __call__(self, month: ArrayLike) -> Any:
        """``D_m`` [d] for the 1-based ``month`` (1..12)."""
        m = _month(month)
        return _result(_DAYS[self._code][np.where(m.nan, 1, m.value) - 1], m)

    def __repr__(self) -> str:
        return f"MonthTable({self._code.name}: days={self.days!r})"


#: ``time.month_days_nonleap``: (31,28,31,30,31,30,31,31,30,31,30,31), sum 365.
#: Source: CPython 3.13.0 Lib/calendar.py:87. Lean: ``EEMT.Time.monthDaysNonLeap``.
MONTH_DAYS_NONLEAP = equation("time.month_days_nonleap")(MonthTable(Calendar.NONLEAP))
#: ``time.month_days_leap``: February has 29 days, sum 366.
#: Source: CPython 3.13.0 Lib/calendar.py:141-143,167,172.
#: Lean: ``EEMT.Time.monthDaysLeap``.
MONTH_DAYS_LEAP = equation("time.month_days_leap")(MonthTable(Calendar.LEAP))
#: ``time.month_days_daymet_leap``: (31,29,31,30,31,30,31,31,30,31,30,30), sum 365.
#: Source: Daymet V4 R1 User Guide doi:10.3334/ORNLDAAC/2129 p.3 'The Daymet Calendar'.
#: Lean: ``EEMT.Time.monthDaysDaymetLeap``.
MONTH_DAYS_DAYMET_LEAP = equation("time.month_days_daymet_leap")(
    MonthTable(Calendar.DAYMET_LEAP)
)


def month_days(calendar: ArrayLike, month: ArrayLike) -> Any:
    """``D_m`` [d] of ``month`` (1..12) in ``calendar`` (Lean ``monthDays``)."""
    c, m = _calendar(calendar), _month(month)
    return _result(_DAYS[_safe(c), np.where(m.nan, 1, m.value) - 1], c, m)


def days_in_year(calendar: ArrayLike) -> Any:
    """Days in the year of ``calendar``: 365, 366, 365 (Lean ``daysInYearN``)."""
    c = _calendar(calendar)
    return _result(_YEAR[_safe(c)], c)


@equation("time.is_leap_year")
def is_leap_year(year: ArrayLike) -> Any:
    """Gregorian leap-year predicate.

    ``leap(y) <=> (y mod 4 = 0 and y mod 100 != 0) or y mod 400 = 0``. Integer input
    gives ``bool``; floating input gives 1.0 / 0.0 (NaN for NaN), as the Lean kernel's
    carrier value.

    Source: CPython 3.13.0 Lib/calendar.py:141-143 (``isleap``); the same rule as
    rsun-cli ``main.rs:109-112``. Lean: ``EEMT.Time.isLeapYear``.
    """
    y = _index(year, "year")
    v = y.value
    return _result(((v % 4 == 0) & (v % 100 != 0)) | (v % 400 == 0), y)


def daymet_calendar(year: int) -> Calendar:
    """Calendar of a Daymet-paired series in ``year`` (SDR-018 A; ``daymetCal``)."""
    return Calendar.DAYMET_LEAP if bool(is_leap_year(int(year))) else Calendar.NONLEAP


class MonthRange(NamedTuple):
    """First and last day of year of a month, inclusive (1-based)."""

    first_doy: Any
    last_doy: Any


@equation("time.month_doy_range")
def month_ranges(calendar: ArrayLike, month: ArrayLike) -> MonthRange:
    """First and last day of year of ``month``, inclusive.

    ``s_m = 1 + sum_{k<m} D_k`` and ``e_m = sum_{k<=m} D_k``.

    Inclusive bounds; non-leap May is days 121..151 (SDR-018 A).

    Args:
        calendar: :class:`Calendar` code (0, 1, 2).
        month: month 1..12.

    Returns:
        ``MonthRange(first_doy, last_doy)``.

    Source: definition (cumulative sums of the month-length table).
    Lean: ``EEMT.Time.monthRange``.
    """
    c, m = _calendar(calendar), _month(month)
    ci, mi = _safe(c), np.where(m.nan, 1, m.value) - 1
    return MonthRange(_result(_START[ci, mi], c, m), _result(_END[ci, mi], c, m))


@equation("time.doy_to_month")
def doy_to_month(calendar: ArrayLike, doy: ArrayLike) -> Any:
    """Month of day-of-year ``d``: ``month(d) = min{m : d <= e_m}``.

    Args:
        calendar: :class:`Calendar` code (0, 1, 2).
        doy: day of year, 1..N with N = 365 (non-leap, Daymet leap) or 366 (leap).

    Returns:
        Month 1..12.

    Source: definition (inverse lookup of :func:`month_ranges`).
    Lean: ``EEMT.Time.doyToMonth``.
    """
    c, d = _calendar(calendar), _index(doy, "doy")
    ci = _safe(c)
    dv = np.where(d.nan, 1, d.value)
    in_year = (d.value >= 1) & (d.value <= _YEAR[ci])
    _check(in_year | c.nan, d, "doy", "1..N of the calendar")
    month = 1 + np.sum(dv[..., None] > _END[ci], axis=-1)
    return _result(np.asarray(month, dtype=np.int64), c, d)
