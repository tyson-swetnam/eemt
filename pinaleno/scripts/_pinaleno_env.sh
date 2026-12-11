# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
# shellcheck shell=bash
#
# Sourced by the Pinaleno runners: input and output paths from PINALENO_ROOT (the data
# root) unless set individually; no checkout or data volume is hard-wired.
#   $PINALENO_ROOT/dem/pinaleno_dem_10m.tif   EEMT_DEM
#   $PINALENO_ROOT/solar/10m/dem              EEMT_SOLAR_DIR
#   $PINALENO_ROOT/daymet/daily               EEMT_DAYMET_DIR  ({var}_{year}.nc)
#   $PINALENO_ROOT/eemt                       EEMT_OUTPUT_DIR
# EEMT_REPO (default: this checkout) locates scripts/ and the year CLI.
PINALENO_SCRIPTS=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
EEMT_REPO=${EEMT_REPO:-$(cd "$PINALENO_SCRIPTS/../.." && pwd)}
if [ -z "${PINALENO_ROOT:-}" ]; then
    for v in EEMT_DEM EEMT_SOLAR_DIR EEMT_DAYMET_DIR EEMT_OUTPUT_DIR; do
        if [ -z "${!v:-}" ]; then
            echo "ERROR: set PINALENO_ROOT (data root) or $v" >&2
            exit 2
        fi
    done
fi
export EEMT_DEM=${EEMT_DEM:-$PINALENO_ROOT/dem/pinaleno_dem_10m.tif}
export EEMT_SOLAR_DIR=${EEMT_SOLAR_DIR:-$PINALENO_ROOT/solar/10m/dem}
export EEMT_DAYMET_DIR=${EEMT_DAYMET_DIR:-$PINALENO_ROOT/daymet/daily}
export EEMT_OUTPUT_DIR=${EEMT_OUTPUT_DIR:-$PINALENO_ROOT/eemt}
export EEMT_CLI=${EEMT_CLI:-$PINALENO_SCRIPTS/eemt_pinaleno_year.py}
export EEMT_LABEL=${EEMT_LABEL:-Pinaleno}
# monthly basis by default (SDR-015 C); EEMT_MODE=daily for the daily basis
export EEMT_MODE=${EEMT_MODE:-monthly}
