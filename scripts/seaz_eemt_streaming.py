#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""EEMT for one year, computed day by day and summed to months (any DEM).

Formerly the SE Arizona streaming script. Called directly it defaults to the daily
basis; the runners (scripts/run_seaz_eemt.sh, run_all_years.sh) pass ``--mode
monthly``, the default basis of SDR-015 C, unless ``EEMT_MODE=daily``. A thin command
line over
:func:`eemt_workflow.drivers.run_year` in ``daily`` mode with the canonical formulas of
``eemt_core``: each Daymet day is paired with r.sun day ``yday`` on the Daymet calendar
of the year (leap years keep 29 February and drop 31 December), one month's
accumulators are held in memory, and Daymet is resampled from its native grid day by
day (no warped-day cache on disk).

Arguments, inputs, outputs and exit statuses are those of ``scripts/eemt_smoke_test.py``
(``--help``);
the daily driver additionally reads ``global/daily/{beam,diff}_sun_day_{d}.tif``.
Run with the ``eemt`` package installed (the workflow image) or ``PYTHONPATH=src``::

    python3 scripts/seaz_eemt_streaming.py --dem DEM --solar-dir SOLAR \\
        --daymet-dir DAYMET --output-dir OUT/2020 --year 2020
"""

from __future__ import annotations

from collections.abc import Sequence

from eemt_workflow.drivers import cli_main


def main(argv: Sequence[str] | None = None) -> int:
    return cli_main(
        argv,
        prog="seaz_eemt_streaming.py",
        description="EEMT_TRAD and EEMT_TOPO for one year (daily basis, summed).",
        default_mode="daily",
    )


if __name__ == "__main__":
    raise SystemExit(main())
