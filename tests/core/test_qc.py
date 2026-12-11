# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""eemt_core quality control (src/eemt_core/qc.py)."""

from __future__ import annotations

import numpy as np
import pytest
from hypothesis import given, settings
from hypothesis import strategies as st

from eemt_core.qc import EEMT_QC_MAX, EEMT_QC_MIN, eemt_in_range


def test_constants() -> None:
    assert (EEMT_QC_MIN, EEMT_QC_MAX) == (0.1, 500.0)


def test_bounds_inclusive_and_nan() -> None:
    x = np.array([0.0, 0.1, 290.0, 500.0, 500.1, np.nan, -1.0])
    before = x.copy()
    assert eemt_in_range(x).tolist() == [False, True, True, True, False, False, False]
    assert np.array_equal(x, before, equal_nan=True)


def test_scalar_float32_int_and_custom_limits() -> None:
    assert eemt_in_range(70.0) is np.True_
    assert eemt_in_range(np.float32(600.0)) is np.False_
    assert eemt_in_range(np.array([1, 501])).tolist() == [True, False]
    assert eemt_in_range(600.0, hi=1069.2)
    assert eemt_in_range(np.ones((2, 3))).shape == (2, 3)
    with pytest.raises(TypeError):
        eemt_in_range(np.array(["a"]))


@pytest.mark.property
@settings(max_examples=300, deadline=None)
@given(st.floats(allow_nan=True, allow_infinity=True))
def test_matches_definition(x: float) -> None:
    assert bool(eemt_in_range(x)) == (0.1 <= x <= 500.0)
