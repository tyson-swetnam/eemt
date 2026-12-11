#!/usr/bin/env bash
# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
#
# Multi-year EEMT runner: one year-CLI run per year (scripts/eemt_smoke_test.py by
# default), at most MAX_PARALLEL at a time, each in its own output directory
# $EEMT_OUTPUT_DIR/<year>. Used directly and by scripts/run_seaz_eemt.sh,
# scripts/run_16km_eemt.sh and the Pinaleno runners.
#
# Usage (environment variables; nothing is hard-wired):
#   EEMT_DEM=dem.tif EEMT_SOLAR_DIR=solar EEMT_DAYMET_DIR=daymet \
#   EEMT_OUTPUT_DIR=out scripts/run_all_years.sh [MAX_PARALLEL]
# Optional: START_YEAR (1980), END_YEAR (2024), MAX_PARALLEL (4), EEMT_MODE (monthly,
#   the default basis of SDR-015 C; or daily), EEMT_LABEL, EEMT_TWI (precomputed TWI; default: computed once into
#   $EEMT_OUTPUT_DIR/inputs/twi.tif and reused only for the same DEM and code),
#   EEMT_CLI (the year script), EEMT_PYTHON (python3), EEMT_ZREF_SOURCE (the year
#   CLI's --zref-source: daymet, the default and approved option SDR-046 A, needs
#   elevation.nc in EEMT_DAYMET_DIR; dem-block-mean is the explicit fallback for
#   Daymet windows over 121 cells, whose Earthdata downloads carry no elevation.nc;
#   the choice of a source for those windows is open, F-C-545), EEMT_EXTRA_ARGS (more
#   CLI arguments, e.g. "--lapse-rate 0.0065"), EEMT_REPORT_CMD (a command run after
#   all years succeeded, e.g. the multi-year report).
# With the default zref source and no elevation.nc every year exits 4 at once (the
# year CLI refuses before computing) with a message naming both ways out.
#
# Each year runs with --skip-existing: a year whose outputs exist with the same
# provenance (code, parameters, input hashes) is not recomputed; outputs of another
# provenance make that year fail (exit 3 of the year CLI) instead of being mixed.
# Per-year logs: $EEMT_OUTPUT_DIR/logs/eemt_<year>.log (appended); the monthly CSV is
# also copied to $EEMT_OUTPUT_DIR/yearly_stats/stats_<year>.csv.
# Exit status: 0 when every requested year succeeded, 1 otherwise, 2 bad arguments.
set -euo pipefail

die() { echo "ERROR: $*" >&2; exit 2; }

SCRIPT_DIR=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
DEM=${EEMT_DEM:-}
SOLAR=${EEMT_SOLAR_DIR:-}
DAYMET=${EEMT_DAYMET_DIR:-}
OUT=${EEMT_OUTPUT_DIR:-}
for v in DEM SOLAR DAYMET OUT; do
    [ -n "${!v}" ] || die "set EEMT_DEM, EEMT_SOLAR_DIR, EEMT_DAYMET_DIR and EEMT_OUTPUT_DIR"
done
START_YEAR=${START_YEAR:-1980}
END_YEAR=${END_YEAR:-2024}
MAX_PARALLEL=${1:-${MAX_PARALLEL:-4}}
MODE=${EEMT_MODE:-monthly}
PYTHON=${EEMT_PYTHON:-python3}
CLI=${EEMT_CLI:-$SCRIPT_DIR/eemt_smoke_test.py}
LABEL=${EEMT_LABEL:-}
TWI=${EEMT_TWI:-}
ZREF=${EEMT_ZREF_SOURCE:-}
EXTRA=${EEMT_EXTRA_ARGS:-}
[[ "$START_YEAR" =~ ^[0-9]{4}$ && "$END_YEAR" =~ ^[0-9]{4}$ ]] || die "years must be YYYY"
[ "$START_YEAR" -le "$END_YEAR" ] || die "START_YEAR > END_YEAR"
[[ "$MAX_PARALLEL" =~ ^[1-9][0-9]*$ ]] || die "MAX_PARALLEL must be a positive integer"
[[ "$MODE" = daily || "$MODE" = monthly ]] || die "EEMT_MODE must be daily or monthly"
[ -f "$DEM" ] || die "DEM not found: $DEM"
[ -f "$CLI" ] || die "year CLI not found: $CLI"
case "$ZREF" in
    "" | daymet | dem-block-mean) ;;
    *) die "EEMT_ZREF_SOURCE must be daymet or dem-block-mean, got '$ZREF'" ;;
esac
if [ -n "$ZREF" ]; then
    EXTRA="--zref-source $ZREF${EXTRA:+ $EXTRA}"
fi

mkdir -p "$OUT/logs" "$OUT/yearly_stats" "$OUT/inputs"
echo "EEMT ${LABEL:-run} ${START_YEAR}-${END_YEAR} ($MODE basis), $MAX_PARALLEL in parallel"
echo "start: $(date)"

# The TWI once, before the parallel years (no race on a shared cache).
if [ -z "$TWI" ]; then
    TWI="$OUT/inputs/twi.tif"
    "$PYTHON" -m eemt_workflow.twi --dem "$DEM" --out "$TWI" --reuse
fi

run_year() {
    local year=$1 rc=0
    local log="$OUT/logs/eemt_${year}.log"
    echo "=== $(date '+%F %T') year $year" >> "$log"
    # shellcheck disable=SC2086  # EXTRA is a list of arguments
    "$PYTHON" "$CLI" --dem "$DEM" --solar-dir "$SOLAR" --daymet-dir "$DAYMET" \
        --output-dir "$OUT/$year" --year "$year" --twi "$TWI" --mode "$MODE" \
        ${LABEL:+--label "$LABEL"} --skip-existing --quiet $EXTRA >> "$log" 2>&1 || rc=$?
    echo "$rc" > "$OUT/logs/status_${year}"
    if [ "$rc" -eq 0 ]; then
        cp "$OUT/$year/monthly_stats_${year}.csv" "$OUT/yearly_stats/stats_${year}.csv"
        grep "^${year}:" "$log" | tail -1 || true
    else
        echo "[FAIL] $year (exit $rc, see $log)" >&2
    fi
    return "$rc"
}
export -f run_year
export DEM SOLAR DAYMET OUT PYTHON CLI LABEL TWI EXTRA MODE

for y in $(seq "$START_YEAR" "$END_YEAR"); do rm -f "$OUT/logs/status_$y"; done
seq "$START_YEAR" "$END_YEAR" | xargs -P "$MAX_PARALLEL" -I{} bash -c 'run_year "$1"' _ {} \
    || true

ok=0
failed=()
for y in $(seq "$START_YEAR" "$END_YEAR"); do
    if [ "$(cat "$OUT/logs/status_$y" 2>/dev/null || echo missing)" = 0 ]; then
        ok=$((ok + 1))
    else
        failed+=("$y")
    fi
done
total=$((END_YEAR - START_YEAR + 1))
echo "finished: $(date)"
echo "completed: $ok/$total years"
if [ "${#failed[@]}" -gt 0 ]; then
    echo "failed years: ${failed[*]}" >&2
    exit 1
fi
if [ -n "${EEMT_REPORT_CMD:-}" ]; then
    echo "report: $EEMT_REPORT_CMD"
    bash -c "$EEMT_REPORT_CMD"
fi
