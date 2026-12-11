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
# All variables of scripts/run_all_years.sh apply. MAX_PARALLEL defaults to 4: one
# year holds about 15 grid-sized float64 arrays at a time (about 10 GB for the
# 8004 x 9989 SEAZ grid).
set -euo pipefail
SCRIPT_DIR=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
export EEMT_CLI=${EEMT_CLI:-$SCRIPT_DIR/seaz_eemt_streaming.py}
export EEMT_LABEL=${EEMT_LABEL:-SE Arizona}
export EEMT_MODE=${EEMT_MODE:-monthly}
exec "$SCRIPT_DIR/run_all_years.sh" "$@"
