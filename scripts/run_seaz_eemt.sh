#!/usr/bin/env bash
# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
#
# EEMT for the SE Arizona DEM, every year from START_YEAR to END_YEAR (default
# 1980-2024): scripts/run_all_years.sh with scripts/seaz_eemt_streaming.py as the
# year CLI.
# Basis: monthly by default (SDR-015 C: the driver chooses monthly, the default and
# published basis, or daily); EEMT_MODE=daily selects the daily basis, whose results
# differ (mcn_10m 2020 annual mean EEMT_Trad 7.47 daily vs 4.62 monthly MJ m-2 yr-1).
#
# Usage:
#   EEMT_DEM=seaz_dem_10m.tif EEMT_SOLAR_DIR=solar EEMT_DAYMET_DIR=daymet \
#   EEMT_OUTPUT_DIR=eemt scripts/run_seaz_eemt.sh [MAX_PARALLEL]
# All variables of scripts/run_all_years.sh apply. MAX_PARALLEL defaults to 4.
# Memory per year (tracemalloc on small grids, not measured at SEAZ scale): about 35
# grid-sized float64 arrays at peak on the daily basis and about 55 on the monthly
# basis (file I/O and set-up included), plus up to about 1.3 GB of day-length
# blocks; one 8004 x 9989 SEAZ grid array is 0.64 GB, so a year needs about 22-35 GB
# and MAX_PARALLEL=4 about 90-140 GB. Not in those peaks: the input coverage check at
# set-up warps one Daymet footprint at a time onto the DEM grid, a transient of about
# 1.1 grid arrays (tracemalloc on mcn_10m; about 0.7 GB at SEAZ size) freed before
# the next variable. It runs before the monthly arrays exist, so it should not raise
# the peak (not measured at SEAZ scale).
set -euo pipefail
SCRIPT_DIR=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
export EEMT_CLI=${EEMT_CLI:-$SCRIPT_DIR/seaz_eemt_streaming.py}
export EEMT_LABEL=${EEMT_LABEL:-SE Arizona}
export EEMT_MODE=${EEMT_MODE:-monthly}
exec "$SCRIPT_DIR/run_all_years.sh" "$@"
