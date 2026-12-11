#!/bin/bash
# SPDX-FileCopyrightText: 2017 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
#
# rsum.sh: per-cell sums of daily rasters (monthly solar totals).
#
#   grass --tmp-project FIRST_INPUT --exec bash rsum.sh \
#       -o OUT1 IN1 IN2 ... [-o OUT2 IN1 IN2 ...] ...
#
# Run by `eemt-task rsum` inside a temporary GRASS project created from the first
# input, which GRASS deletes when the script ends. Every OUT is `r.series -n
# method=sum` over exactly the INs listed after it (-n: a cell that is NULL in any
# input is NULL in the sum, so a sum never silently covers fewer days). The caller
# chooses the days of each month; nothing is matched by pattern. Each output is
# written to a temporary name and renamed after a successful export.
set -euo pipefail

usage() {
    echo "usage: rsum.sh -o OUT IN... [-o OUT IN...]..." >&2
    exit 64
}
[[ $# -ge 3 && "$1" == "-o" ]] || usage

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

region_set=0
# sum_group OUT IN...: import the inputs, sum them, export, drop the imports.
sum_group() {
    local out="$1"
    shift
    [[ $# -ge 1 ]] || usage
    local maps=() i=0 f
    for f in "$@"; do
        i=$((i + 1))
        r.in.gdal --quiet input="${f}" output="in_${i}"
        maps+=("in_${i}")
    done
    if [[ "${region_set}" -eq 0 ]]; then
        g.region raster=in_1
        region_set=1
    fi
    local list
    list="$(IFS=,; echo "${maps[*]}")"
    echo "rsum.sh: ${out} = sum of $# rasters"
    r.series -n input="${list}" output=sum method=sum
    export_map sum "${out}"
    g.remove -f --quiet type=raster name="${list},sum"
}

out=""
inputs=()
while [[ $# -gt 0 ]]; do
    if [[ "$1" == "-o" ]]; then
        if [[ -n "${out}" ]]; then sum_group "${out}" "${inputs[@]}"; fi
        [[ $# -ge 2 ]] || usage
        out="$2"
        inputs=()
        shift 2
    else
        inputs+=("$1")
        shift
    fi
done
sum_group "${out}" "${inputs[@]}"
