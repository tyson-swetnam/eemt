# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""eemt_workflow.stats.describe: group summary of the multi-year reports (SDR-063 A).

Expectations are computed by hand from the definitions, not by the code under test.
"""

from __future__ import annotations

import math

import numpy as np
import pytest

from eemt_workflow import stats as S


def test_describe_hand_values() -> None:
    # [30, 34, 38]: mean 34, deviations -4, 0, 4, sum of squares 32,
    # sample variance 32 / 2 = 16 -> s = 4 (the population formula gives 3.266).
    s = S.describe([30.0, 34.0, 38.0])
    assert s.n == 3
    assert s.mean == 34.0
    assert s.median == 34.0
    assert s.sd == 4.0
    assert (s.min, s.max) == (30.0, 38.0)
    # Linear interpolation: q25 at position 0.5 -> 32, q75 at position 1.5 -> 36.
    assert (s.q25, s.q75, s.iqr) == (32.0, 36.0, 4.0)


def test_describe_even_count_and_order_free() -> None:
    # [4, 1, 3, 2] sorted 1..4: median 2.5; q25 at position 0.75 -> 1.75,
    # q75 at position 2.25 -> 3.25; s^2 = (2.25 + 0.25 + 0.25 + 2.25) / 3 = 5/3.
    s = S.describe([4.0, 1.0, 3.0, 2.0])
    assert s.median == 2.5
    assert s.q25 == pytest.approx(1.75, abs=1e-15)
    assert s.q75 == pytest.approx(3.25, abs=1e-15)
    assert s.sd == pytest.approx(math.sqrt(5.0 / 3.0), rel=1e-15)


def test_describe_single_value_and_errors() -> None:
    s = S.describe([7.0])
    assert s.n == 1 and s.mean == 7.0 and s.iqr == 0.0
    assert math.isnan(s.sd)  # no sample standard deviation from one value
    with pytest.raises(ValueError):
        S.describe([])


def test_describe_nan_propagates() -> None:
    s = S.describe(np.array([1.0, np.nan, 3.0]))
    assert math.isnan(s.mean) and math.isnan(s.sd)
