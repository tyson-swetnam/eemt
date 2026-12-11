#!/usr/bin/env bash
# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
#
# EEMT for the 16 km Gordon Gulch DEM, every year from START_YEAR to END_YEAR
# (default 1980-2024), daily basis: scripts/run_all_years.sh with
# scripts/eemt_smoke_test.py as the year CLI.
#
# Usage:
#   EEMT_DEM=gordon_gulch_16km_dem_10m.tif EEMT_SOLAR_DIR=solar \
#   EEMT_DAYMET_DIR=daymet EEMT_OUTPUT_DIR=eemt scripts/run_16km_eemt.sh [MAX_PARALLEL]
# All variables of scripts/run_all_years.sh apply.
set -euo pipefail
SCRIPT_DIR=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
export EEMT_LABEL=${EEMT_LABEL:-Gordon Gulch 16 km}
export EEMT_MODE=${EEMT_MODE:-daily}
exec "$SCRIPT_DIR/run_all_years.sh" "$@"
