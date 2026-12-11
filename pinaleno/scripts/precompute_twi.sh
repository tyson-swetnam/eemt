#!/usr/bin/env bash
# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
#
# Topographic wetness index of the Pinaleno DEM (SDR-016 A: GRASS r.watershed MFD
# accumulation, specific catchment area with the DEM's cell size, true slope tangent
# in radians, 0.001 floor): python -m eemt_workflow.twi. The result is reused only
# when its sidecar names the same DEM and code.
#
# Usage: PINALENO_ROOT=/data/pinaleno pinaleno/scripts/precompute_twi.sh
#   (or EEMT_DEM and EEMT_OUTPUT_DIR; output: $EEMT_OUTPUT_DIR/inputs/twi.tif, the
#   path scripts/run_all_years.sh uses)
set -euo pipefail
source "$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)/_pinaleno_env.sh"
OUT="$EEMT_OUTPUT_DIR/inputs/twi.tif"
mkdir -p "$(dirname "$OUT")"
"${EEMT_PYTHON:-python3}" -m eemt_workflow.twi --dem "$EEMT_DEM" --out "$OUT" --reuse
echo "TWI: $OUT"
