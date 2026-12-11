# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""Row npp_eemt.eemt_annual_from_monthly_totals (new in wave 3): annual EEMT as the sum
of the twelve monthly totals, MJ m-2 yr-1 (SDR-023 A), which the multi-year report
(eemt_workflow.report.annual_values) used to compute itself with math.fsum."""

from __future__ import annotations

import math

import numpy as np
import pytest
from hypothesis import given, settings
from hypothesis import strategies as st

from eemt_core import equations as eq

PROP = settings(deadline=None, max_examples=200)
MONTHS = st.lists(st.floats(0.0, 60.0), min_size=12, max_size=12)


def test_hand_value() -> None:
    # VZJ Table 1 order of magnitude: twelve months of a 33.7 MJ m-2 yr-1 site
    months = [0.5, 0.6, 1.2, 2.4, 4.1, 5.0, 6.3, 5.9, 4.0, 2.2, 1.0, 0.5]
    assert eq.eemt_annual_from_monthly_totals(*months) == pytest.approx(33.7, rel=1e-14)
    assert eq.eemt_annual_from_monthly_totals(*[0.5] * 12) == 6.0


def test_twelve_months_required() -> None:
    """SDR-063 A: exactly twelve monthly rows."""
    with pytest.raises(TypeError):
        eq.eemt_annual_from_monthly_totals(*[1.0] * 11)
    with pytest.raises(TypeError):
        eq.eemt_annual_from_monthly_totals(*[1.0] * 13)


def test_nan_month_gives_nan_and_arrays_broadcast() -> None:
    months = [1.0] * 12
    months[6] = float("nan")
    assert math.isnan(eq.eemt_annual_from_monthly_totals(*months))
    cells = [np.array([1.0, 2.0], dtype=np.float32)] * 12
    got = eq.eemt_annual_from_monthly_totals(*cells)
    assert got.dtype == np.float32
    np.testing.assert_array_equal(got, [12.0, 24.0])


def test_registered() -> None:
    fn = eq.eemt_annual_from_monthly_totals
    assert "npp_eemt.eemt_annual_from_monthly_totals" in fn.__eemt_equations__
    assert fn.__module__ == "eemt_core._npp_eemt"


@PROP
@given(MONTHS)
def test_characterisation_against_the_report_fsum(months: list[float]) -> None:
    """Refactor check: the report summed with math.fsum (correctly rounded); the core
    sums left to right. They agree to rel 1e-12 (12 non-negative terms)."""
    got = eq.eemt_annual_from_monthly_totals(*months)
    assert got == pytest.approx(math.fsum(months), rel=1e-12, abs=1e-300)


@PROP
@given(MONTHS, MONTHS)
def test_same_as_eemt_annual_of_the_components(
    ppt: list[float], bio: list[float]
) -> None:
    """With EEMT_m = E_PPT,m + E_BIO,m (MJ m-2), the sum of the monthly totals is the
    annual EEMT of npp_eemt.eemt_annual (same summation order, so bit-equal)."""
    monthly = [p + b for p, b in zip(ppt, bio, strict=True)]
    assert eq.eemt_annual_from_monthly_totals(*monthly) == eq.eemt_annual(*ppt, *bio)
