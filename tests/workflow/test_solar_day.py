# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""eemt_workflow.solar.solar_day_for_yday (registry row time.solar_day_index)."""

from __future__ import annotations

import math

import numpy as np
import pytest

from eemt_workflow.solar import solar_day_for_yday


@pytest.mark.parametrize("d", [1, 59, 60, 151, 365])
def test_identity_on_daymet_days(d: int) -> None:
    assert solar_day_for_yday(d) == d
    assert isinstance(solar_day_for_yday(d), int)
    assert solar_day_for_yday(float(d)) == float(d)


def test_arrays_keep_dtype_and_nan() -> None:
    x = np.array([1.0, np.nan, 365.0], dtype=np.float32)
    got = solar_day_for_yday(x)
    assert got.dtype == np.float32
    assert got[0] == 1 and math.isnan(got[1]) and got[2] == 365
    ints = solar_day_for_yday(np.arange(1, 366))
    assert ints.dtype.kind == "i" and ints.tolist() == list(range(1, 366))


@pytest.mark.parametrize("bad", [0, 366, 151.5, -1])
def test_rejects_days_r_sun_cannot_take(bad: float) -> None:
    with pytest.raises(ValueError):
        solar_day_for_yday(bad)
