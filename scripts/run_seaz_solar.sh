#!/usr/bin/env bash
# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
#
# r.sun daily radiation and monthly sums for one DEM (SE Arizona, Pinaleno or any
# other projected DEM), in the layout the EEMT drivers read (eemt_workflow.drivers):
#
#   $OUTDIR/global/daily/beam_sun_day_{d}.tif    r.sun beam_rad, cast shadows on the
#                                                real slope/aspect
#   $OUTDIR/global/daily/diff_sun_day_{d}.tif    r.sun diff_rad on the real slope/aspect
#                                                (S_topo = beam_sun + diff_sun, SDR-009 A;
#                                                the drivers add the two)
#   $OUTDIR/global/daily/total_sun_day_{d}.tif   r.sun glob_rad (includes the ground-
#                                                reflected part; NOT S_topo; diagnostic)
#   $OUTDIR/global/daily/hours_sun_day_{d}.tif   r.sun insol_time (diagnostic only)
#   $OUTDIR/flat/daily/flat_total_sun_day_{d}.tif S_flat: beam + diffuse on a flat
#                                                surface (slope = aspect = 0, -p)
# This is the pipeline lane's layout (eemt_workflow.layout).
#   $OUTDIR/{global,flat}/monthly/*_{mon}_sum.tif       non-leap month table
#   $OUTDIR/{global,flat}/monthly_leap/*_{mon}_sum.tif  Daymet leap table: Feb 29
#                                                kept, Dec 31 dropped (SDR-018 A)
#   $OUTDIR/solar_provenance.json                parameters, DEM sha256, GRASS version
#
# r.sun step= is in decimal HOURS (SDR-017 A): STEP_HOURS=0.25 is 15 minutes. The
# Linke turbidity default is 1.9 (SDR-069 A). Monthly sums use `r.series -n`, so a
# NULL day makes the month NULL (SDR-041 A), and are built only when all 365 days
# exist.
#
# Usage (environment variables; nothing is hard-wired):
#   EEMT_DEM=dem.tif EEMT_SOLAR_DIR=out/solar scripts/run_seaz_solar.sh
# Optional: STEP_HOURS (0.25; 1/60..1), LINKE (1.9; 1..8), ALBEDO (0.2; 0..1),
#   NPROCS (r.sun threads, 4), MAX_PARALLEL (days at once, 8),
#   EEMT_SOLAR_DAYS ("1-365" or a list such as "172 355"), GRASS (grass),
#   FORCE=1 (recompute the listed days even when outputs and provenance exist).
# A directory with outputs but another (or no) provenance is refused (exit 3): r.sun
# outputs of different steps or Linke values must never be summed together. With
# FORCE=1 such a directory's solar GeoTIFFs (daily and monthly) are deleted first, so
# a partial EEMT_SOLAR_DAYS list can never leave old days next to new ones.
# Exit status: 0 all done, 1 a day or month failed, 2 bad arguments, 3 provenance.
# Needs GRASS >= 8.4 (`grass --tmp-project`), as in the workflow image.
set -euo pipefail

die() { echo "ERROR: $*" >&2; exit "${2:-2}"; }

DEM=${EEMT_DEM:-}
OUTDIR=${EEMT_SOLAR_DIR:-}
[ -n "$DEM" ] || die "set EEMT_DEM to the DEM GeoTIFF"
[ -n "$OUTDIR" ] || die "set EEMT_SOLAR_DIR to the output directory"
[ -f "$DEM" ] || die "DEM not found: $DEM"
STEP_HOURS=${STEP_HOURS:-0.25}
LINKE=${LINKE:-1.9}
ALBEDO=${ALBEDO:-0.2}
NPROCS=${NPROCS:-4}
MAX_PARALLEL=${MAX_PARALLEL:-8}
DAYS=${EEMT_SOLAR_DAYS:-1-365}
GRASS=${GRASS:-grass}
FORCE=${FORCE:-0}

num_in() {  # value min max: numeric and within [min, max]
    awk -v v="$1" -v lo="$2" -v hi="$3" \
        'BEGIN { exit !(v ~ /^[0-9]*\.?[0-9]+([eE][-+]?[0-9]+)?$/ && v + 0 >= lo && v + 0 <= hi) }'
}
num_in "$STEP_HOURS" 0.016666 1 || die "STEP_HOURS=$STEP_HOURS: r.sun step is in hours; use 1/60..1 (0.25 = 15 min)"
num_in "$LINKE" 1 8 || die "LINKE=$LINKE outside 1..8"
num_in "$ALBEDO" 0 1 || die "ALBEDO=$ALBEDO outside 0..1"
[[ "$NPROCS" =~ ^[1-9][0-9]*$ ]] || die "NPROCS must be a positive integer"
[[ "$MAX_PARALLEL" =~ ^[1-9][0-9]*$ ]] || die "MAX_PARALLEL must be a positive integer"

if [[ "$DAYS" =~ ^([0-9]+)-([0-9]+)$ ]]; then
    DAY_LIST=$(seq "${BASH_REMATCH[1]}" "${BASH_REMATCH[2]}")
else
    DAY_LIST=$DAYS
fi
for d in $DAY_LIST; do
    [[ "$d" =~ ^[0-9]+$ ]] && [ "$d" -ge 1 ] && [ "$d" -le 365 ] || die "day $d outside 1..365"
done

DEM=$(cd "$(dirname "$DEM")" && pwd)/$(basename "$DEM")
mkdir -p "$OUTDIR"/global/daily "$OUTDIR"/flat/daily
OUTDIR=$(cd "$OUTDIR" && pwd)

# --- provenance --------------------------------------------------------------------
DEM_SHA=$(sha256sum "$DEM" | cut -d' ' -f1)
GRASS_VERSION=$("$GRASS" --version 2>/dev/null | head -1 || true)
PROV="$OUTDIR/solar_provenance.json"
WANT=$(printf '{"schema": "eemt-solar-provenance/2", "dem_sha256": "%s", "step_hours": %s, "linke": %s, "albedo": %s, "grass": "%s", "total_sun": "r.sun glob_rad", "s_topo": "beam_sun + diff_sun: r.sun beam_rad + diff_rad, cast shadows, real slope and aspect", "s_flat": "r.sun -p beam_rad + diff_rad, slope = aspect = 0"}' \
    "$DEM_SHA" "$STEP_HOURS" "$LINKE" "$ALBEDO" "$GRASS_VERSION")
other=""
if [ -f "$PROV" ]; then
    [ "$(cat "$PROV")" = "$WANT" ] || other="$PROV differs"
elif compgen -G "$OUTDIR/global/daily/*.tif" > /dev/null \
    || compgen -G "$OUTDIR/flat/daily/*.tif" > /dev/null; then
    other="no $PROV (older runs used step=15 hours)"
fi
if [ -n "$other" ]; then
    if [ "$FORCE" != 1 ]; then
        die "$OUTDIR holds r.sun outputs of another run ($other); refusing to mix them; use another EEMT_SOLAR_DIR or FORCE=1" 3
    fi
    echo "FORCE=1: deleting the solar GeoTIFFs of the other run in $OUTDIR ($other)"
    find "$OUTDIR/global" "$OUTDIR/flat" -mindepth 2 -maxdepth 2 -type f \
        \( -name '*_sun_day_*.tif' -o -name '*_sun_*_sum.tif' \) -delete
fi
printf '%s' "$WANT" > "$PROV"

echo "r.sun: DEM $DEM -> $OUTDIR"
echo "step $STEP_HOURS h, Linke $LINKE, albedo $ALBEDO, $MAX_PARALLEL days in parallel"

# --- one day -----------------------------------------------------------------------
run_day() {
    local d=$1
    local t="$OUTDIR/global/daily/total_sun_day_${d}.tif"
    local h="$OUTDIR/global/daily/hours_sun_day_${d}.tif"
    local b="$OUTDIR/global/daily/beam_sun_day_${d}.tif"
    local df="$OUTDIR/global/daily/diff_sun_day_${d}.tif"
    local f="$OUTDIR/flat/daily/flat_total_sun_day_${d}.tif"
    if [ "$FORCE" != 1 ] && [ -f "$t" ] && [ -f "$h" ] && [ -f "$b" ] \
        && [ -f "$df" ] && [ -f "$f" ]; then
        return 0
    fi
    local tmp
    tmp=$(mktemp -d "$OUTDIR/.day${d}.XXXXXX")
    if EEMT_D=$d EEMT_TMP=$tmp "$GRASS" --tmp-project "$DEM" --exec bash -euo pipefail -c '
        r.in.gdal input="$DEM" output=dem --quiet
        g.region raster=dem
        r.slope.aspect elevation=dem slope=slope aspect=aspect --quiet
        r.mapcalc "zero = if(isnull(dem), null(), 0)" --quiet
        r.sun elevation=dem slope=slope aspect=aspect day="$EEMT_D" step="$STEP_HOURS" \
            linke_value="$LINKE" albedo_value="$ALBEDO" beam_rad=b diff_rad=df \
            glob_rad=t insol_time=h nprocs="$NPROCS" --quiet
        r.sun -p elevation=dem slope=zero aspect=zero day="$EEMT_D" step="$STEP_HOURS" \
            linke_value="$LINKE" albedo_value="$ALBEDO" beam_rad=fb diff_rad=fd \
            nprocs="$NPROCS" --quiet
        r.mapcalc "f = fb + fd" --quiet
        for m in t h b df f; do
            r.out.gdal input=$m output="$EEMT_TMP/$m.tif" type=Float32 \
                createopt=COMPRESS=LZW --quiet
        done
    ' > "$tmp/log" 2>&1; then
        mv "$tmp/t.tif" "$t" && mv "$tmp/h.tif" "$h" && mv "$tmp/b.tif" "$b" \
            && mv "$tmp/df.tif" "$df" && mv "$tmp/f.tif" "$f"
        rm -rf "$tmp"
        echo "  day $d: done"
    else
        echo "  day $d: FAILED" >&2
        sed 's/^/    /' "$tmp/log" >&2 || true
        rm -rf "$tmp"
        return 1
    fi
}
export -f run_day
export DEM OUTDIR STEP_HOURS LINKE ALBEDO NPROCS GRASS FORCE

failed=0
# xargs runs at most MAX_PARALLEL days at a time and returns 123 when any day failed
printf '%s\n' $DAY_LIST | xargs -P "$MAX_PARALLEL" -I{} bash -c 'run_day "$1"' _ {} \
    || failed=1

missing=0
for d in $(seq 1 365); do
    for spec in global/daily/total_sun_day global/daily/hours_sun_day \
                global/daily/beam_sun_day global/daily/diff_sun_day \
                flat/daily/flat_total_sun_day; do
        if [ ! -f "$OUTDIR/${spec}_${d}.tif" ]; then
            missing=$((missing + 1))
            break
        fi
    done
done
echo "daily: $((365 - missing))/365 days present"
if [ "$failed" != 0 ]; then
    echo "ERROR: at least one day failed; monthly sums not built" >&2
    exit 1
fi
if [ "$missing" != 0 ]; then
    echo "monthly sums need all 365 days ($missing missing): not built"
    exit 0
fi

# --- monthly sums (non-leap and Daymet-leap tables) ------------------------------------
MONTHS=(jan feb mar apr may jun jul aug sep oct nov dec)
NONLEAP=(31 28 31 30 31 30 31 31 30 31 30 31)
LEAP=(31 29 31 30 31 30 31 31 30 31 30 30)

sum_month() {  # sub index first last
    local sub=$1 mi=$2 first=$3 last=$4 mon=${MONTHS[$2]}
    local spec
    for spec in "global total_sun_day total_sun_${mon}_sum" \
                "global hours_sun_day hours_sun_${mon}_sum" \
                "global beam_sun_day beam_sun_${mon}_sum" \
                "global diff_sun_day diff_sun_${mon}_sum" \
                "flat flat_total_sun_day flat_total_sun_${mon}_sum"; do
        set -- $spec
        local top=$1 day=$2 out="$OUTDIR/$1/$sub/$3.tif"
        mkdir -p "$OUTDIR/$top/$sub"
        if [ "$FORCE" != 1 ] && [ -f "$out" ]; then continue; fi
        local files="" d
        for d in $(seq "$first" "$last"); do
            files="$files $OUTDIR/$top/daily/${day}_${d}.tif"
        done
        EEMT_FILES=$files EEMT_OUT=$out.tmp.tif "$GRASS" --tmp-project "$DEM" --exec \
            bash -euo pipefail -c '
            i=0; names=""
            for f in $EEMT_FILES; do
                i=$((i + 1)); r.in.gdal input="$f" output="d$i" --quiet
                names="$names${names:+,}d$i"
            done
            g.region raster=d1
            r.series -n input="$names" output=s method=sum --quiet
            r.out.gdal input=s output="$EEMT_OUT" type=Float32 \
                createopt=COMPRESS=LZW --quiet
        '
        mv "$out.tmp.tif" "$out"
    done
}

for table in monthly monthly_leap; do
    start=1
    for mi in $(seq 0 11); do
        if [ "$table" = monthly ]; then n=${NONLEAP[$mi]}; else n=${LEAP[$mi]}; fi
        sum_month "$table" "$mi" "$start" $((start + n - 1))
        start=$((start + n))
    done
    echo "$table: 12 months summed"
done
echo "done: $OUTDIR"
