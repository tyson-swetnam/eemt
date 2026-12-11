# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""Reference elevation of the lapse adjustment (src/eemt_workflow/grids.py), SDR-046 A.

Agreement with the Lean vectors (climate.reference_elevation, bit-exact) is tested in
tests/refvec/test_python_core.py.
"""

from __future__ import annotations

import warnings

import numpy as np
import pytest
from hypothesis import given, settings
from hypothesis import strategies as st

from eemt_workflow.grids import reference_elevation

prop = pytest.mark.property
SET = settings(max_examples=300, deadline=None)

weights4 = st.lists(st.floats(0.0, 1.0), min_size=4, max_size=4).filter(
    lambda w: sum(w) > 1e-6
)
elev4 = st.lists(st.floats(-430.0, 9000.0), min_size=4, max_size=4)


def _normalised(w: list[float]) -> list[float]:
    s = sum(w)
    return [x / s for x in w]


@prop
@SET
@given(weights4, elev4)
def test_convex_combination_bounds(w: list[float], z: list[float]) -> None:
    zr = reference_elevation(*_normalised(w), *z)
    tol = 1e-9 * (1.0 + max(abs(v) for v in z))
    assert min(z) - tol <= zr <= max(z) + tol


@prop
@SET
@given(weights4, st.floats(-430.0, 9000.0))
def test_equal_cell_elevations(w: list[float], c: float) -> None:
    zr = reference_elevation(*_normalised(w), c, c, c, c)
    assert abs(zr - c) <= 1e-12 * (1.0 + abs(c))


def test_fixture_values_and_order() -> None:
    z = [2545.0, 2610.0, 2480.0, 2700.0]
    assert reference_elevation(1.0, 0.0, 0.0, 0.0, *z) == 2545.0
    assert reference_elevation(0.25, 0.25, 0.25, 0.25, *z) == 2583.75
    # Left fold from 0: ((0 + w1 z1) + w2 z2) + ...
    w = [0.42, 0.18, 0.28, 0.12]
    want = 0.0
    for wi, zi in zip(w, z, strict=True):
        want = want + wi * zi
    assert reference_elevation(*w, *z) == want


def test_rasters_dtype_nan_and_no_mutation() -> None:
    w = [np.full((2, 3), 0.25, dtype=np.float32) for _ in range(4)]
    z = np.array([2545.0, 2610.0, 2480.0, 2700.0], dtype=np.float32)
    zbar = [np.full((2, 3), v, dtype=np.float32) for v in z]
    before = [a.copy() for a in w + zbar]
    with warnings.catch_warnings(), np.errstate(all="raise"):
        warnings.simplefilter("error")
        out = reference_elevation(*w, *zbar)
    assert out.shape == (2, 3) and out.dtype == np.float32
    assert all(np.array_equal(a, b) for a, b in zip(w + zbar, before, strict=True))
    zbar[2][1, 1] = np.nan
    out = reference_elevation(*w, *zbar)
    assert np.isnan(out[1, 1]) and np.isfinite(np.delete(out.ravel(), 4)).all()
    # Python-float weights with float32 elevations stay float32; lists work too.
    assert reference_elevation(0.5, 0.5, *zbar[:2]).dtype == np.float32
    assert reference_elevation(
        [0.5, 1.0], [0.5, 0.0], [10.0, 20.0], [30.0, 40.0]
    ).tolist() == [
        20.0,
        20.0,
    ]
    assert reference_elevation(1, 0, 2545, 2610) == 2545.0  # ints -> float64


@pytest.mark.parametrize("n", [0, 1, 7])
def test_needs_pairs(n: int) -> None:
    with pytest.raises(TypeError):
        reference_elevation(*([1.0] * n))
