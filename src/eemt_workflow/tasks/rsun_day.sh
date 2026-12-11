#!/bin/bash
# SPDX-FileCopyrightText: 2017 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
#
# rsun_day.sh: daily r.sun irradiation for one day, with the slope and aspect that
# rsun_prep.sh computed once.
#
#   grass --tmp-project DEM --exec bash rsun_day.sh \
#       DEM SLOPE ASPECT DAY STEP_HOURS LINKE ALBEDO NPROCS TOTAL_OUT HOURS_OUT \
#       BEAM_OUT DIFF_OUT [FLAT_OUT]
#
# Run by `eemt-task rsun-day` inside a temporary GRASS project created from the DEM,
# which GRASS deletes when the script ends. STEP_HOURS goes to `r.sun step=` unchanged:
# r.sun reads it as decimal hours (GRASS 8.5.0 raster/r.sun/main.c:463-464); the
# caller converts from minutes. Writes:
#   TOTAL_OUT  glob_rad [Wh m-2 d-1] on the terrain, with cast shadows
#   HOURS_OUT  insol_time [h]
#   BEAM_OUT   beam_rad [Wh m-2 d-1] on the terrain, with cast shadows
#   DIFF_OUT   diff_rad [Wh m-2 d-1] on the terrain
#              (S_topo of SDR-009 A is BEAM + DIFF: glob_rad also holds the
#              ground-reflected part; the EEMT driver adds the two)
#   FLAT_OUT   (optional) glob_rad of a horizontal, unshaded surface at the same
#              elevation: slope = aspect = 0 wherever the DEM has a value, r.sun -p
# Each output is written to a temporary name and renamed after a successful export.
set -euo pipefail

if [[ $# -ne 12 && $# -ne 13 ]]; then
    echo "usage: rsun_day.sh DEM SLOPE ASPECT DAY STEP_HOURS LINKE ALBEDO NPROCS" \
        "TOTAL_OUT HOURS_OUT BEAM_OUT DIFF_OUT [FLAT_OUT]" >&2
    exit 64
fi
dem="$1"
slope="$2"
aspect="$3"
day="$4"
step="$5"
linke="$6"
albedo="$7"
nprocs="$8"
total_out="$9"
hours_out="${10}"
beam_out="${11}"
diff_out="${12}"
flat_out="${13:-}"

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
r.in.gdal --quiet input="${slope}" output=slope_dec
r.in.gdal --quiet input="${aspect}" output=aspect_dec
g.region raster=dem

echo "rsun_day.sh: day=${day} step=${step} linke_value=${linke} albedo_value=${albedo}"
r.sun elevation=dem aspect=aspect_dec slope=slope_dec day="${day}" step="${step}" \
    linke_value="${linke}" albedo_value="${albedo}" nprocs="${nprocs}" \
    insol_time=hours_sun glob_rad=total_sun beam_rad=beam_sun diff_rad=diff_sun
export_map total_sun "${total_out}"
export_map hours_sun "${hours_out}"
export_map beam_sun "${beam_out}"
export_map diff_sun "${diff_out}"

if [[ -n "${flat_out}" ]]; then
    r.mapcalc expression="flat0 = if(isnull(dem), null(), 0)"
    r.sun -p elevation=dem aspect=flat0 slope=flat0 day="${day}" step="${step}" \
        linke_value="${linke}" albedo_value="${albedo}" nprocs="${nprocs}" \
        glob_rad=flat_total_sun
    export_map flat_total_sun "${flat_out}"
fi
