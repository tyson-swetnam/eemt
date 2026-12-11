#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""EEMT for one Pinaleno year (daily basis summed to months).

A thin command line over :func:`eemt_workflow.drivers.run_year` (``daily`` mode, the
canonical ``eemt_core`` formulas), identical in science to
``scripts/seaz_eemt_streaming.py``: NPP_TRAD is the published Lieth temperature NPP
in periods with P > PET (SDR-055 A: no precipitation branch in any pipeline) and the
Penman PET is computed (the former constant 1.0 is gone). Called directly it defaults
to the daily basis; the Pinaleno runners pass ``--mode monthly`` (SDR-015 C default)
unless ``EEMT_MODE=daily``. Paths come from the command
line (or the environment variables the Pinaleno runners set); nothing points at a
particular checkout or data volume. Arguments, outputs and exit statuses are those of
``scripts/eemt_smoke_test.py`` (0, 2 a check failed, 3 other provenance, 4 input
refused).

Run with the ``eemt`` package installed (the workflow image) or ``PYTHONPATH=src``::

    python3 pinaleno/scripts/eemt_pinaleno_year.py --dem DEM --solar-dir SOLAR \\
        --daymet-dir DAYMET --output-dir OUT/1980 --year 1980 --skip-existing
"""

from __future__ import annotations

from collections.abc import Sequence

from eemt_workflow.drivers import cli_main


def main(argv: Sequence[str] | None = None) -> int:
    return cli_main(
        argv,
        prog="eemt_pinaleno_year.py",
        description="EEMT_TRAD and EEMT_TOPO for one Pinaleno year (daily basis).",
        default_mode="daily",
    )


if __name__ == "__main__":
    raise SystemExit(main())
