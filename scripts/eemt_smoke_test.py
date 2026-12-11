#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""EEMT for one year on any DEM (formerly the Gordon Gulch "smoke test").

A thin command line over :func:`eemt_workflow.drivers.run_year` with the canonical
formulas of ``eemt_core`` (approved science decisions; see the module docstring of
``eemt_workflow.drivers``). Monthly basis by default (the published method); ``--mode
daily`` computes day by day and sums to months.

Inputs (no built-in paths):

* ``--dem``: projected DEM GeoTIFF;
* ``--solar-dir``: r.sun outputs in the pipeline layout (``global/monthly[_leap]/
  {beam,diff}_sun_{mon}_sum.tif``, whose sum is S_topo (SDR-009 A),
  ``flat/monthly[_leap]/flat_total_sun_{mon}_sum.tif`` and, for ``--mode daily``,
  ``global/daily/{beam,diff}_sun_day_{d}.tif``), e.g. from
  ``scripts/run_seaz_solar.sh`` or ``eemt-workflow solar``;
* ``--daymet-dir``: ``{var}_{year}.nc`` for tmin, tmax, prcp, vp and ``elevation.nc``
  (``eemt_workflow.daymet.fetch``, ``scripts/download_seaz_daymet.py``).

Outputs in ``--output-dir``: ``eemt/EEMT_{Trad,Topo}_{mon}_{year}.tif``,
``monthly_stats_{year}.csv``, ``eemt_report_{year}.txt`` and
``eemt_provenance_{year}.json``; ``inputs/twi.tif`` unless ``--twi`` is given. Existing
outputs of another provenance are never mixed in (exit 3; ``--force`` recomputes).

Exit status: 0 when every check passes; 2 when a check fails; 3 when existing outputs
in ``--output-dir`` were made with other inputs or code; 4 when an input is refused
before anything is computed or written (a DEM not in a projected CRS in metres, no
``elevation.nc`` with ``--zref-source daymet``, or Daymet files or the reference
elevation that do not cover every valid DEM cell).

Run with the ``eemt`` package installed (the workflow image) or ``PYTHONPATH=src``::

    python3 scripts/eemt_smoke_test.py --dem sol/examples/mcn_10m.tif \\
        --solar-dir SOLAR --daymet-dir tests/fixtures/daymet \\
        --output-dir OUT --year 2020
"""

from __future__ import annotations

from collections.abc import Sequence

from eemt_workflow.drivers import cli_main


def main(argv: Sequence[str] | None = None) -> int:
    return cli_main(
        argv,
        prog="eemt_smoke_test.py",
        description="EEMT_TRAD and EEMT_TOPO for one year (monthly basis by default).",
        default_mode="monthly",
    )


if __name__ == "__main__":
    raise SystemExit(main())
