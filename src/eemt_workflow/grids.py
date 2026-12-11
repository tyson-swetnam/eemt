# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""EEMT workflow: grid alignment and reference elevation."""

from __future__ import annotations

from typing import Any

import numpy as np
from numpy.typing import ArrayLike

from eemt_core._registry import equation

__all__ = ["reference_elevation"]


@equation("climate.reference_elevation")
def reference_elevation(*weights_then_elevations: ArrayLike) -> Any:
    """Reference elevation of the lapse adjustment at a fine-grid point,
    ``z_ref = sum_k w_k zbar_k`` (m).

    Positional arguments: the K interpolation weights ``w_1..w_K`` of the point, then
    the K elevations ``zbar_1..zbar_K`` (m) that Daymet assigns to the same 1-km cells
    (inputs, e.g. the "Elevation" of the single-pixel service; never computed from the
    fine DEM). The weights must be the ones used to resample the temperatures (bilinear:
    K = 4, order 00, 10, 01, 11), non-negative and summing to 1; then
    ``min zbar <= z_ref <= max zbar``. Summed left to right from 0. Arrays broadcast, so
    each argument can be a whole weight or elevation raster.

    Source: SDR-046 A (approved 2026-11-15; no literature source: consistency with the
    temperature product). The Daymet cell elevation is reported by the single-pixel
    service header ("Elevation: 2545 meters", S1 artifact centre_2020.csv:4).
    """
    args = weights_then_elevations
    if not args or len(args) % 2:
        raise TypeError(
            "reference_elevation takes K weights then K elevations (2K positional "
            f"arguments, K >= 1); got {len(args)}"
        )
    # Python scalars stay weak (float32 rasters with Python-float weights stay float32);
    # sequences become arrays first (np.result_type would read a list as a dtype).
    ys = [
        a if isinstance(a, (int, float, np.ndarray, np.generic)) else np.asarray(a)
        for a in args
    ]
    dt = np.result_type(*ys)
    if not np.issubdtype(dt, np.floating):
        dt = np.dtype(np.float64)
    xs = [np.asarray(y, dtype=dt) for y in ys]
    k = len(xs) // 2
    acc: Any = 0.0
    for w, z in zip(xs[:k], xs[k:], strict=True):
        acc = acc + w * z
    out = np.asarray(acc, dtype=dt)
    return out[()] if out.ndim == 0 else out
