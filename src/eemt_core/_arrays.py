# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""EEMT core: shared array helpers (no equations).

Every core function takes scalars or arrays, broadcasts them, keeps the inputs' float
dtype (float32 rasters stay float32) and returns a NumPy scalar for scalar input. These
helpers implement that contract once, for the modules that need it.
"""

from __future__ import annotations

from typing import Any

import numpy as np
from numpy.typing import ArrayLike, NDArray

__all__ = ["any_nan", "floats", "out", "reject_multi_output", "value"]


def reject_multi_output(*xs: Any) -> None:
    """Raise if an input is a whole multi-output result (a NamedTuple).

    ``np.asarray`` turns a NamedTuple such as ``HamonPet`` or ``SunriseSunset`` into
    an array with one extra leading axis (one row per field), so a function given the
    whole result would silently return one result per field. Plain tuples and lists
    are ordinary array inputs and pass.

    Raises:
        TypeError: naming the result type and its fields.
    """
    for x in xs:
        if isinstance(x, tuple) and hasattr(x, "_fields"):
            raise TypeError(
                f"got a {type(x).__name__} result with fields {x._fields}; "
                "pass one of its fields, not the whole result"
            )


def value(x: ArrayLike) -> Any:
    """``x`` as a NumPy value (0-d inputs become NumPy scalars), dtype unchanged.

    Raises:
        TypeError: ``x`` is a multi-output result (see :func:`reject_multi_output`).
    """
    reject_multi_output(x)
    return np.asarray(x)[()]


def floats(*xs: ArrayLike) -> list[NDArray[np.floating[Any]]]:
    """The inputs as arrays of one common floating dtype.

    Never modifies an input, and never copies a float input that already has the
    common dtype. Integer and boolean inputs give float64.

    Raises:
        TypeError: an input is a multi-output result (a NamedTuple such as
            ``Slope`` or ``Northness``); NumPy would broadcast all of its fields as an
            extra leading axis without any error.
    """
    reject_multi_output(*xs)
    # Python scalars stay weak (a float32 array with a Python float stays float32);
    # lists and other sequences become arrays first: np.result_type would read a list
    # as a structured-dtype description.
    ys = [
        x if isinstance(x, (int, float, np.ndarray, np.generic)) else np.asarray(x)
        for x in xs
    ]
    dt = np.result_type(*ys)
    if not np.issubdtype(dt, np.floating):
        dt = np.dtype(np.float64)
    return [np.asarray(y, dtype=dt) for y in ys]


def out(a: Any) -> Any:
    """A 0-d result as a NumPy scalar, anything else unchanged."""
    a = np.asarray(a)
    return a[()] if a.ndim == 0 else a


def any_nan(*xs: NDArray[np.floating[Any]]) -> NDArray[np.bool_]:
    """Elementwise: is any of the (broadcast) inputs NaN?"""
    m = np.isnan(xs[0])
    for x in xs[1:]:
        m = m | np.isnan(x)
    return m
