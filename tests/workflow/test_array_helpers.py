# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""eemt_workflow.grids and eemt_workflow.stats use the core's array helpers
(eemt_core._arrays.floats / out) instead of their own copies (wave 3). The copies are
kept here, literally, as the characterisation oracle: same dtype and same values for
every input kind the modules accept."""

from __future__ import annotations

from typing import Any

import numpy as np
import pytest

from eemt_core import _arrays
from eemt_workflow import grids, stats


def _old_float_array(x: Any) -> Any:  # stats.py before wave 3
    a = np.asarray(x)
    if not np.issubdtype(a.dtype, np.floating):
        a = a.astype(np.float64)
    return a


def _old_floats(*xs: Any) -> list[Any]:  # stats.py / grids.py before wave 3
    ys = [
        x if isinstance(x, (int, float, np.ndarray, np.generic)) else np.asarray(x)
        for x in xs
    ]
    dt = np.result_type(*ys)
    if not np.issubdtype(dt, np.floating):
        dt = np.dtype(np.float64)
    return [np.asarray(y, dtype=dt) for y in ys]


def _old_out(a: Any) -> Any:
    a = np.asarray(a)
    return a[()] if a.ndim == 0 else a


def _old_reference_elevation(*args: Any) -> Any:  # grids.py before wave 3
    xs = _old_floats(*args)
    k = len(xs) // 2
    acc: Any = 0.0
    for w, z in zip(xs[:k], xs[k:], strict=True):
        acc = acc + w * z
    return _old_out(np.asarray(acc, dtype=xs[0].dtype))


INPUTS = [
    3,
    2.5,
    True,
    [1, 2, 3],
    [1.5, np.nan],
    np.arange(4),
    np.arange(4, dtype=np.float32),
    np.float32(1.5),
    np.float16(2.0),
    np.array([[1.0, 2.0]], dtype=np.float64),
]


def _same(a: Any, b: Any) -> bool:
    a, b = np.asarray(a), np.asarray(b)
    return (
        a.dtype == b.dtype
        and a.shape == b.shape
        and np.array_equal(a, b, equal_nan=True)
    )


@pytest.mark.parametrize("x", INPUTS, ids=repr)
def test_single_input_helpers_agree(x: Any) -> None:
    assert _same(stats._float_array(x), _old_float_array(x))
    assert _same(_arrays.floats(x)[0], _old_floats(x)[0])
    assert type(_arrays.out(np.asarray(x))) is type(_old_out(np.asarray(x)))


@pytest.mark.parametrize("i", range(len(INPUTS)))
def test_pairs_agree(i: int) -> None:
    for y in INPUTS:
        new = _arrays.floats(INPUTS[i], y)
        old = _old_floats(INPUTS[i], y)
        assert all(_same(a, b) for a, b in zip(new, old, strict=True))


def test_modules_use_the_core_helpers() -> None:
    assert stats._floats is _arrays.floats and stats._out is _arrays.out
    assert grids.floats is _arrays.floats and grids.out is _arrays.out


def test_reference_elevation_is_unchanged() -> None:
    rng = np.random.default_rng(3)
    w = rng.dirichlet(np.ones(4), size=(30, 20)).transpose(2, 0, 1)
    z = [np.float64(1500.0), 1720.5, rng.uniform(1000, 3000, (30, 20)), 2100.0]
    for args in (
        (*w, *z),
        (*w.astype(np.float32), *z),
        (0.25, 0.25, 0.25, 0.25, 100.0, 200.0, 300.0, 400.0),
        ([0.5], [0.5], [10.0], [20.0]),
    ):
        assert _same(grids.reference_elevation(*args), _old_reference_elevation(*args))
