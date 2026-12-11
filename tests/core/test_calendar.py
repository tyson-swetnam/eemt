# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""Properties of the calendar rows (SDR-018 A): month tables, leap rule, month day
ranges and the day-to-month lookup, plus the index-argument contract (integer in gives
integer out, float in gives float with NaN, out-of-domain raises)."""

from __future__ import annotations

import calendar as pycal

import numpy as np
import pytest
from hypothesis import given, settings
from hypothesis import strategies as st

from eemt_core.calendar import (
    MONTH_DAYS_DAYMET_LEAP,
    MONTH_DAYS_LEAP,
    MONTH_DAYS_NONLEAP,
    Calendar,
    daymet_calendar,
    days_in_year,
    doy_to_month,
    is_leap_year,
    month_days,
    month_ranges,
)

pytestmark = pytest.mark.property
PROP = settings(deadline=None, max_examples=200)

TABLES = {
    Calendar.NONLEAP: MONTH_DAYS_NONLEAP,
    Calendar.LEAP: MONTH_DAYS_LEAP,
    Calendar.DAYMET_LEAP: MONTH_DAYS_DAYMET_LEAP,
}
YEAR = {Calendar.NONLEAP: 365, Calendar.LEAP: 366, Calendar.DAYMET_LEAP: 365}


def test_tables() -> None:
    assert MONTH_DAYS_NONLEAP.days == (31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31)
    assert MONTH_DAYS_LEAP.days == (31, 29, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31)
    assert MONTH_DAYS_DAYMET_LEAP.days == (
        31, 29, 31, 30, 31, 30, 31, 31, 30, 31, 30, 30,
    )  # fmt: skip
    for code, table in TABLES.items():
        assert table.calendar is code
        assert sum(table.days) == YEAR[code] == days_in_year(code)
        assert all(28 <= d <= 31 for d in table.days)
        assert [table(m) for m in range(1, 13)] == list(table.days)
    for m in range(1, 13):
        assert MONTH_DAYS_LEAP(m) == MONTH_DAYS_NONLEAP(m) + (m == 2)
        assert MONTH_DAYS_DAYMET_LEAP(m) + (m == 12) == MONTH_DAYS_LEAP(m)
        assert MONTH_DAYS_NONLEAP(m) == pycal.monthrange(2023, m)[1]
        assert MONTH_DAYS_LEAP(m) == pycal.monthrange(2024, m)[1]


def test_table_is_only_one_based() -> None:
    # Before: MonthTable was also a 0-based tuple, so MONTH_DAYS_NONLEAP[1] == 28
    # (February) while MONTH_DAYS_NONLEAP(1) == 31 (January).
    for table in TABLES.values():
        assert not isinstance(table, tuple)
        with pytest.raises(TypeError):
            table[1]  # type: ignore[index]
        with pytest.raises(TypeError):
            iter(table)  # type: ignore[call-overload]
        with pytest.raises(TypeError):
            len(table)  # type: ignore[arg-type]
        assert table(1) == table.days[0] == 31
        assert "days=" in repr(table)


def test_table_call_dtypes() -> None:
    months = np.arange(1, 13)
    assert MONTH_DAYS_NONLEAP(months).dtype == np.int64
    got = MONTH_DAYS_NONLEAP(np.array([1.0, np.nan, 2.0], dtype=np.float32))
    assert got.dtype == np.float32
    assert np.isnan(got[1]) and got[0] == 31 and got[2] == 28
    for bad in (0, 13, 1.5, np.inf):
        with pytest.raises(ValueError):
            MONTH_DAYS_NONLEAP(bad)


@PROP
@given(st.integers(1, 9999))
def test_leap_rule_matches_python(y: int) -> None:
    assert is_leap_year(y) == pycal.isleap(y)
    assert is_leap_year(y + 400) == is_leap_year(y)
    assert is_leap_year(float(y)) == float(pycal.isleap(y))


def test_leap_witnesses() -> None:
    assert [bool(is_leap_year(y)) for y in (2000, 2020, 2024, 1900, 2023, 2100)] == [
        True, True, True, False, False, False,
    ]  # fmt: skip
    assert daymet_calendar(2020) is Calendar.DAYMET_LEAP
    assert daymet_calendar(2023) is Calendar.NONLEAP
    years = np.arange(1950, 2101)
    assert list(is_leap_year(years)) == [pycal.isleap(int(y)) for y in years]


@pytest.mark.parametrize("code", list(Calendar))
def test_month_ranges_partition_the_year(code: Calendar) -> None:
    first, last = month_ranges(code, np.arange(1, 13))
    assert first[0] == 1 and last[-1] == YEAR[code]
    assert np.all(first[1:] == last[:-1] + 1)
    assert np.all(last - first + 1 == np.array(TABLES[code].days))
    assert month_ranges(code, 5) == (
        (121, 151) if code == Calendar.NONLEAP else (122, 152)
    )


@pytest.mark.parametrize("code", list(Calendar))
def test_doy_to_month_inverts_the_ranges(code: Calendar) -> None:
    days = np.arange(1, YEAR[code] + 1)
    months = doy_to_month(code, days)
    assert np.all(np.diff(months) >= 0)
    assert months[0] == 1 and months[-1] == 12
    first, last = month_ranges(code, months)
    assert np.all((first <= days) & (days <= last))
    counts = np.bincount(months, minlength=13)[1:]
    assert np.array_equal(counts, np.array(TABLES[code].days))


def test_daymet_leap_differs_on_ten_days() -> None:
    days = np.arange(1, 366)
    differ = days[doy_to_month(Calendar.NONLEAP, days) != doy_to_month(2, days)]
    assert list(differ) == [60, 91, 121, 152, 182, 213, 244, 274, 305, 335]
    assert doy_to_month(2, 60) == 2 and doy_to_month(2, 365) == 12


@PROP
@given(st.integers(0, 2), st.integers(1, 12))
def test_month_days_consistent(code: int, m: int) -> None:
    first, last = month_ranges(code, m)
    assert last - first + 1 == month_days(code, m) == TABLES[Calendar(code)](m)


def test_index_contract() -> None:
    with pytest.raises(ValueError):
        doy_to_month(0, 366)  # day 366 does not exist in a 365-day calendar
    with pytest.raises(ValueError):
        doy_to_month(3, 1)
    with pytest.raises(ValueError):
        month_ranges(0, 0)
    with pytest.raises(TypeError):
        month_ranges(0, "1")
    assert doy_to_month(1, 366) == 12
    got = doy_to_month(np.array([0.0, np.nan, 2.0]), np.array([np.nan, 366.0, 60.0]))
    assert np.isnan(got[0]) and np.isnan(got[1]) and got[2] == 2.0
    first, last = month_ranges(
        np.float32(1.0), np.array([2.0, np.nan], dtype=np.float32)
    )
    assert first.dtype == last.dtype == np.float32
    assert first[0] == 32 and last[0] == 60 and np.isnan(first[1]) and np.isnan(last[1])
    cal = np.array([0, 1, 2])
    assert list(month_days(cal[:, None], np.array([2, 12])[None, :]).ravel()) == [
        28, 31, 29, 31, 29, 30,
    ]  # fmt: skip
