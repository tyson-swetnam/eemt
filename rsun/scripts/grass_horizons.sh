#!/usr/bin/env bash
# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: GPL-2.0-or-later
#
# Inside the GRASS workflow image: run r.horizon (raster mode, radians, angles counter-
# clockwise from east) on a GeoTIFF DEM in a temporary project with the DEM's CRS and write
# one GeoTIFF per direction, OUTDIR/hz_<angle>.tif. Called by compare_horizons_grass.sh.
#
#   grass_horizons.sh DEM OUTDIR STEP_DEG
set -euo pipefail

dem="$1"
outdir="$2"
step="$3"
mkdir -p "$outdir"
grass --tmp-project "$dem" --exec bash -c '
    set -euo pipefail
    r.in.gdal input="$1" output=dem --quiet
    g.region raster=dem
    r.horizon elevation=dem step="$3" start=0 end=360 output=hz --quiet
    for m in $(g.list type=raster pattern="hz_*"); do
        r.out.gdal input="$m" output="$2/$m.tif" type=Float32 format=GTiff --quiet -f -c
    done
' grass_horizons "$dem" "$outdir" "$step"
