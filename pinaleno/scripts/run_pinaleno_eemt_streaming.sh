#!/usr/bin/env bash
# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
#
# EEMT for the Pinaleno + Santa Teresa DEM, START_YEAR..END_YEAR (default 1980-2024),
# monthly basis by default (SDR-015 C; EEMT_MODE=daily for the daily basis), with
# pinaleno/scripts/eemt_pinaleno_year.py as the year CLI. The three
# former Pinaleno runners (run_pinaleno_eemt.sh, run_pinaleno_eemt_all.sh,
# run_pinaleno_eemt_streaming.sh) ran three different models into the same output
# paths; all three now run the same canonical driver through scripts/run_all_years.sh
# (provenance-checked: a year made by other code is refused, never mixed).
#
# Usage: PINALENO_ROOT=/data/pinaleno pinaleno/scripts/run_pinaleno_eemt_streaming.sh [MAX_PARALLEL]
#   (or EEMT_DEM, EEMT_SOLAR_DIR, EEMT_DAYMET_DIR, EEMT_OUTPUT_DIR; all variables of
#   scripts/run_all_years.sh apply: START_YEAR, END_YEAR, MAX_PARALLEL, ...)
set -euo pipefail
source "$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)/_pinaleno_env.sh"
exec "$EEMT_REPO/scripts/run_all_years.sh" "$@"
