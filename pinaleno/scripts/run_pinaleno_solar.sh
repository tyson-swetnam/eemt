#!/usr/bin/env bash
# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
#
# r.sun daily radiation and monthly sums for the Pinaleno DEM: scripts/run_seaz_solar.sh
# (step 0.25 h = 15 min, Linke 1.9, flat-surface run, leap-year sums, provenance) with
# the Pinaleno paths.
#
# Usage: PINALENO_ROOT=/data/pinaleno pinaleno/scripts/run_pinaleno_solar.sh
#   (or EEMT_DEM and EEMT_SOLAR_DIR; STEP_HOURS, LINKE, ALBEDO, NPROCS, MAX_PARALLEL as
#   in scripts/run_seaz_solar.sh)
set -euo pipefail
source "$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)/_pinaleno_env.sh"
exec "$EEMT_REPO/scripts/run_seaz_solar.sh"
