# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""EEMT core: quality-control equations (see equations/registry.toml)."""

from __future__ import annotations

from typing import Any

import numpy as np
from numpy.typing import ArrayLike

from eemt_core._arrays import out as _out
from eemt_core._arrays import reject_multi_output
from eemt_core._registry import equation

__all__ = ["EEMT_QC_MAX", "EEMT_QC_MIN", "eemt_in_range"]

#: Lower end of the plausible annual EEMT, MJ m-2 yr-1 (QC convention, unsourced).
EEMT_QC_MIN = 0.1
#: Upper end of the plausible annual EEMT, MJ m-2 yr-1 (QC convention, unsourced).
EEMT_QC_MAX = 500.0


@equation("npp_eemt.eemt_qc_range")
def eemt_in_range(
    eemt_mj_m2_yr: ArrayLike, lo: float = EEMT_QC_MIN, hi: float = EEMT_QC_MAX
) -> Any:
    """``lo <= EEMT_yr <= hi`` (default 0.1 to 500 MJ m-2 yr-1), elementwise, as
    booleans.

    A plausibility check for quality control, not a physical bound: no formula implies
    500 (the registry row records a conditional bound of about 1069 MJ m-2 yr-1). NaN
    (nodata) is never in range, so it gives False.

    Source: none (registry verification "unsourced"); the only range statement read is
    Rasmussen et al. 2011, doi:10.1007/s10533-010-9476-8 p. 22: global values "range
    from near zero to over 290 MJ m-2 yr-1".
    """
    reject_multi_output(eemt_mj_m2_yr, lo, hi)
    x = np.asarray(eemt_mj_m2_yr)
    if not (np.issubdtype(x.dtype, np.floating) or np.issubdtype(x.dtype, np.integer)):
        raise TypeError(f"eemt_in_range needs numbers, got dtype {x.dtype}")
    return _out((x >= lo) & (x <= hi))
