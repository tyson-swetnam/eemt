#!/bin/bash
# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
#
# rsun_prep.sh: slope and aspect of the DEM, once per run, for every r.sun task.
#
#   grass --tmp-project DEM --exec bash rsun_prep.sh DEM SLOPE_OUT ASPECT_OUT
#
# Run by `eemt-task rsun-prep` inside a temporary GRASS project created from the DEM
# (its CRS and grid), which GRASS deletes when the script ends. Writes:
#   SLOPE_OUT   r.slope.aspect slope [degrees]
#   ASPECT_OUT  r.slope.aspect aspect [degrees, counter-clockwise from East: the
#               convention r.sun reads]
# The outputs are written to temporary names next to the targets and renamed only
# after a successful export, so a failed task never leaves a partial or stale raster
# under a declared output name.
set -euo pipefail

if [[ $# -ne 3 ]]; then
    echo "usage: rsun_prep.sh DEM SLOPE_OUT ASPECT_OUT" >&2
    exit 64
fi
dem="$1"
slope_out="$2"
aspect_out="$3"

parts=()
cleanup() {
    if [[ ${#parts[@]} -gt 0 ]]; then rm -f -- "${parts[@]}"; fi
}
trap cleanup EXIT

export GRASS_OVERWRITE=1

# export_map MAP TARGET: GeoTIFF (LZW) to a temporary name, then rename.
export_map() {
    local part
    part="$(dirname -- "$2")/.$(basename -- "$2" .tif).part-$$.tif"
    parts+=("${part}")
    mkdir -p -- "$(dirname -- "$2")"
    r.out.gdal -c --quiet input="$1" output="${part}" format=GTiff createopt="COMPRESS=LZW"
    mv -f -- "${part}" "$2"
}

r.in.gdal --quiet input="${dem}" output=dem
g.region raster=dem
r.slope.aspect elevation=dem slope=slope_dec aspect=aspect_dec
export_map slope_dec "${slope_out}"
export_map aspect_dec "${aspect_out}"
