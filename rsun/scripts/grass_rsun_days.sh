#!/usr/bin/env bash
# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: GPL-2.0-or-later
#
# Inside the GRASS workflow image: run r.sun on a GeoTIFF DEM in three shading modes for the
# given days and write OUTDIR/grass_<mode>_d<day>_{glob,insol}.tif. Called by
# compare_radiation_grass.sh.
#
#   noshade  r.sun -p (no terrain shading)
#   los      r.sun's default line-of-sight shadow test along the exact solar azimuth
#   hzmap    r.sun with r.horizon maps every STEP_DEG degrees (horizon_basename mode, the
#            GRASS mode rsun's pre-computed horizons correspond to, SDR-037)
#
#   grass_rsun_days.sh DEM OUTDIR STEP_H LINKE ALBEDO HZ_STEP_DEG DAY...
set -euo pipefail

dem="$1"
outdir="$2"
step="$3"
linke="$4"
albedo="$5"
hz_step="$6"
shift 6
mkdir -p "$outdir"
grass --tmp-project "$dem" --exec bash -c '
    set -euo pipefail
    dem="$1"; outdir="$2"; step="$3"; linke="$4"; albedo="$5"; hz_step="$6"; shift 6
    r.in.gdal input="$dem" output=dem --quiet
    g.region raster=dem
    r.slope.aspect elevation=dem slope=slp aspect=asp --quiet
    r.horizon elevation=dem step="$hz_step" start=0 end=360 output=hz --quiet
    for d in "$@"; do
        for mode in noshade los hzmap; do
            extra=()
            [ "$mode" = noshade ] && extra=(-p)
            [ "$mode" = hzmap ] && extra=(horizon_basename=hz horizon_step="$hz_step")
            r.sun "${extra[@]}" elevation=dem slope=slp aspect=asp day="$d" step="$step" \
                linke_value="$linke" albedo_value="$albedo" glob_rad=g insol_time=i \
                --overwrite --quiet
            for v in glob insol; do
                src=g
                [ "$v" = insol ] && src=i
                r.out.gdal -c -f input="$src" output="$outdir/grass_${mode}_d${d}_$v.tif" \
                    format=GTiff type=Float32 --quiet --overwrite
            done
        done
    done
' grass_rsun_days "$dem" "$outdir" "$step" "$linke" "$albedo" "$hz_step" "$@"
