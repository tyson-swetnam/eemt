# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""EEMT workflow: pairing of the r.sun day number with the Daymet day of year."""

from __future__ import annotations

from typing import Any

import numpy as np
from numpy.typing import ArrayLike

from eemt_core._arrays import reject_multi_output
from eemt_core._registry import equation

__all__ = ["solar_day_for_yday"]


@equation("time.solar_day_index")
def solar_day_for_yday(yday: ArrayLike) -> Any:
    """r.sun day number (``day=``, 1..365) paired with a Daymet ``yday``:
    ``d_sun = yday``.

    Daymet years always have 365 days: in a leap year 31 December is dropped, so
    ``yday`` runs 1..365 in every year, and r.sun accepts 1..365 only. The pairing is
    therefore the identity on 1..365. A convention, not a derivation: it is the pairing
    the daily pipelines use (SDR-018 A, approved).

    Integer input gives integer output; float input keeps its float dtype and NaN
    propagates. A finite value outside 1..365 or a non-integral value raises
    ``ValueError`` rather than being passed to r.sun.

    Source: GRASS-r.sun, OSGeo/grass tag 8.5.0 ``raster/r.sun/main.c:454-455`` (day
    option 1-365) and ``raster/r.sun/r.sun.md:64-65``; Lean kernel
    ``EEMT.Time.solarDayOfYday``.
    """
    reject_multi_output(yday)
    arr = np.asarray(yday)
    if arr.dtype.kind not in "iuf":
        raise TypeError(f"yday must be numeric, got dtype {arr.dtype}")
    finite = arr[np.isfinite(arr)] if arr.dtype.kind == "f" else arr
    if finite.size and (
        np.any(finite < 1) or np.any(finite > 365) or np.any(finite != np.floor(finite))
    ):
        raise ValueError("yday must be an integer day in 1..365 (Daymet calendar)")
    if np.ndim(yday) == 0 and not isinstance(yday, np.ndarray):
        return yday if arr.dtype.kind == "f" else int(arr)
    return arr.copy()
