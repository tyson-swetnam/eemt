#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""Download Daymet V4 R1 daily tmin, tmax, prcp and vp for Pinaleno (or any DEM or box).

A thin command line over :func:`eemt_workflow.daymet.download_main`: the cell window
is the hull of the DEM boundary (``--dem``) or of the longitude/latitude box
(``--bbox``; default the Pinaleno box below) in the Daymet LCC, with a fixed 1000 m
grid and nearest-centre indexing (SDR-064 A), plus ``--buffer`` cells. Files are
``<out-dir>/{var}_{year}.nc``; the returned x/y coordinates are checked against the
requested window; incomplete or unreadable files are fetched again; the exit status is
1 when any file failed. Backends: ``single-pixel`` (no credentials, up to 121 cells),
``earthdata`` (``EARTHDATA_TOKEN`` or a netrc entry found by ``requests``), ``auto``.

    python3 pinaleno/scripts/download_pinaleno_daymet.py --out-dir DAYMET \\
        --start-year 1980 --end-year 2024 [--dem pinaleno_dem_10m.tif]
"""

from __future__ import annotations

from collections.abc import Sequence

from eemt_workflow.daymet import download_main

#: Pinaleno + Santa Teresa Mountains with buffer (W, S, E, N).
PINALENO_BBOX = (-110.40, 32.50, -109.75, 33.15)


def main(argv: Sequence[str] | None = None) -> int:
    return download_main(
        argv, prog="download_pinaleno_daymet.py", default_bbox=PINALENO_BBOX
    )


if __name__ == "__main__":
    raise SystemExit(main())
