# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""Tests for eemt_core._arrays, the shared dtype/scalar helpers of the core modules."""

from __future__ import annotations

from collections import namedtuple

import numpy as np
import pytest

from eemt_core import _arrays, _npp_eemt, _water, qc, terrain


def test_modules_share_one_helper() -> None:
    # The helpers exist once; the modules that need them import them.
    for mod in (_water, _npp_eemt, terrain):
        assert mod._floats is _arrays.floats
        assert mod._out is _arrays.out
    for mod in (_water, _npp_eemt):
        assert mod._any_nan is _arrays.any_nan
    assert qc._out is _arrays.out


def test_floats_keeps_float32_with_python_scalars() -> None:
    a = np.ones(3, dtype=np.float32)
    x, y = _arrays.floats(a, 2.0)
    assert x.dtype == np.float32 and y.dtype == np.float32
    assert x is a  # no copy of an input that already has the common dtype


def test_floats_promotes_integers_and_lists_to_float64() -> None:
    x, y = _arrays.floats(3, [1, 2])
    assert x.dtype == np.float64 and y.dtype == np.float64
    np.testing.assert_array_equal(y, [1.0, 2.0])


def test_floats_rejects_a_whole_namedtuple_result() -> None:
    pair = namedtuple("Pair", "a b")(1.0, 2.0)
    with pytest.raises(TypeError, match="pass one of its fields"):
        _arrays.floats(pair)


def test_out_and_any_nan() -> None:
    s = _arrays.out(np.asarray(2.5))
    assert isinstance(s, np.float64) and s == 2.5
    a = np.array([1.0, 2.0])
    assert _arrays.out(a) is a
    m = _arrays.any_nan(np.array([np.nan, 1.0, 1.0]), np.array([1.0, np.nan, 1.0]))
    np.testing.assert_array_equal(m, [True, True, False])
