# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""Row climate.s_topo (new in wave 3): S_topo = r.sun beam_rad + diff_rad (SDR-009 A),
moved from eemt_workflow.drivers into eemt_core."""

from __future__ import annotations

import numpy as np
import pytest
from hypothesis import given, settings
from hypothesis import strategies as st

from eemt_core import equations as eq

PROP = settings(deadline=None, max_examples=200)
WH = st.floats(0.0, 5.0e5)


def test_hand_values() -> None:
    # July sums at one pixel (Wh m-2 month-1): beam 152 340.5 + diffuse 21 007.25
    assert eq.s_topo(152340.5, 21007.25) == 173347.75
    assert eq.s_topo(0.0, 0.0) == 0.0  # polar night or a fully shaded cell
    # S_i of SDR-009 A is formed from it: (beam + diffuse) / flat
    assert eq.solar_index(eq.s_topo(300.0, 100.0), 500.0) == 0.8


def test_registered() -> None:
    assert "climate.s_topo" in eq.s_topo.__eemt_equations__
    assert eq.s_topo.__module__ == "eemt_core._climate"


def test_characterisation_matches_the_drivers_expression() -> None:
    """The drivers' pre-move s_topo (np.asarray(b, float64) + np.asarray(d, float64))
    and the core function agree bit for bit on float64 rasters."""
    rng = np.random.default_rng(9)
    b = rng.uniform(0.0, 2.5e5, (40, 50))
    d = rng.uniform(0.0, 4.0e4, (40, 50))
    b[3, 4] = np.nan
    legacy = np.asarray(b, dtype=np.float64) + np.asarray(d, dtype=np.float64)
    np.testing.assert_array_equal(eq.s_topo(b, d), legacy)


@PROP
@given(WH, WH)
def test_bounds_and_symmetry(b: float, d: float) -> None:
    s = eq.s_topo(b, d)
    assert s >= b and s >= d and s >= 0.0
    assert s == eq.s_topo(d, b)


@PROP
@given(WH, WH, st.floats(1e-3, 1e4))
def test_unit_scaling(b: float, d: float, k: float) -> None:
    """Additive in one unit (Wh m-2 or J m-2 per period)."""
    assert eq.s_topo(k * b, k * d) == pytest.approx(k * eq.s_topo(b, d), rel=1e-12)


def test_contract() -> None:
    b32 = np.array([1.0, np.nan, 3.0], dtype=np.float32)
    s = eq.s_topo(b32, np.float32(2.0))
    assert s.dtype == np.float32 and np.isnan(s[1]) and s[2] == 5.0
    assert eq.s_topo(np.ones((2, 1)), np.ones(3)).shape == (2, 3)
    assert isinstance(eq.s_topo(1.0, 2.0), np.floating)
