#!/usr/bin/env bash
# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
#
# Load-aware EEMT year dispatcher for Pinaleno (shared multi-user hosts).
#
# Every TICK seconds it launches the next pending year when this dispatcher's own
# workers are fewer than MAX_OWN, at least MIN_FREE_CORES cores are idle and at least
# MIN_FREE_GB of memory is available. Gates fail closed: an unreadable load or memory
# figure holds the launch. Workers are tracked by the PIDs this dispatcher started (no
# command-line matching, nothing of other users is counted). A worker's exit status is
# recorded; a failed year is not relaunched (it is reported and the dispatcher moves on
# to later years), logs are appended. The year CLI runs with --skip-existing, so years
# already complete with the same provenance finish at once.
#
# Usage:
#   PINALENO_ROOT=/data/pinaleno pinaleno/scripts/pinaleno_dispatcher.sh \
#       [START_YEAR END_YEAR MAX_OWN MIN_FREE_CORES MIN_FREE_GB TICK]
#   defaults: 1980 2024 8 10 40 30
# Paths: as pinaleno/scripts/_pinaleno_env.sh (PINALENO_ROOT or EEMT_*).
# Logs: $EEMT_OUTPUT_DIR/yearly_stats/dispatcher.log, $EEMT_OUTPUT_DIR/logs/eemt_<y>.log
# Exit status: 0 when every year succeeded, 1 when a year failed, 2 bad arguments.
#
# Year CLI options (environment, as scripts/run_all_years.sh): EEMT_ZREF_SOURCE
# (--zref-source: daymet, the default and approved option SDR-046 A, needs
# elevation.nc in EEMT_DAYMET_DIR, which the Earthdata download of the Pinaleno window
# does not write; dem-block-mean is the explicit fallback; F-C-545 is open) and
# EEMT_EXTRA_ARGS (more year-CLI arguments, split on blanks).
# Test hooks (environment): EEMT_PYTHON (python3), PROC_LOADAVG (/proc/loadavg),
# PROC_MEMINFO (/proc/meminfo), EEMT_NPROC (nproc), MAX_TICKS (no limit).
set -euo pipefail
source "$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)/_pinaleno_env.sh"

die() { echo "ERROR: $*" >&2; exit 2; }
START_YEAR=${1:-1980}
END_YEAR=${2:-2024}
MAX_OWN=${3:-8}
MIN_FREE_CORES=${4:-10}
MIN_FREE_GB=${5:-40}
TICK=${6:-30}
for v in START_YEAR END_YEAR MAX_OWN MIN_FREE_CORES MIN_FREE_GB TICK; do
    [[ "${!v}" =~ ^[0-9]+$ ]] || die "$v must be a non-negative integer, got '${!v}'"
done
[ "$MAX_OWN" -ge 1 ] || die "MAX_OWN must be >= 1"
ZREF=${EEMT_ZREF_SOURCE:-}
case "$ZREF" in
    "" | daymet | dem-block-mean) ;;
    *) die "EEMT_ZREF_SOURCE must be daymet or dem-block-mean, got '$ZREF'" ;;
esac
read -r -a EXTRA_ARGS <<< "${EEMT_EXTRA_ARGS:-}"
[ -z "$ZREF" ] || EXTRA_ARGS=(--zref-source "$ZREF" ${EXTRA_ARGS[@]+"${EXTRA_ARGS[@]}"})
PYTHON=${EEMT_PYTHON:-python3}
LOADAVG=${PROC_LOADAVG:-/proc/loadavg}
MEMINFO=${PROC_MEMINFO:-/proc/meminfo}
NCORES=${EEMT_NPROC:-$(nproc)}
MAX_TICKS=${MAX_TICKS:-0}

OUT=$EEMT_OUTPUT_DIR
STATS_DIR="$OUT/yearly_stats"
STATE="$OUT/dispatcher"
mkdir -p "$STATS_DIR" "$OUT/logs" "$STATE"
DISP_LOG="$STATS_DIR/dispatcher.log"
TWI=${EEMT_TWI:-$OUT/inputs/twi.tif}

log() { echo "$(date '+%F %T') $*" | tee -a "$DISP_LOG" >&2; }

# per-year state: $STATE/<y>.pid (running), $STATE/<y>.rc (finished, exit status)
for y in $(seq "$START_YEAR" "$END_YEAR"); do rm -f "$STATE/$y.pid" "$STATE/$y.rc"; done

log "=== dispatcher start: years ${START_YEAR}-${END_YEAR}, max_own=${MAX_OWN}, min_free_cores=${MIN_FREE_CORES}, min_free_gb=${MIN_FREE_GB}, tick=${TICK}s, host_cores=${NCORES}"

if [ ! -f "$TWI" ] || [ -z "${EEMT_TWI:-}" ]; then
    mkdir -p "$(dirname "$TWI")"
    "$PYTHON" -m eemt_workflow.twi --dem "$EEMT_DEM" --out "$TWI" --reuse
fi

launch_year() {
    local y=$1
    (
        rc=0
        "$PYTHON" "$EEMT_CLI" --dem "$EEMT_DEM" --solar-dir "$EEMT_SOLAR_DIR" \
            --daymet-dir "$EEMT_DAYMET_DIR" --output-dir "$OUT/$y" --year "$y" \
            --twi "$TWI" --mode "$EEMT_MODE" --label "$EEMT_LABEL" --skip-existing \
            --quiet ${EXTRA_ARGS[@]+"${EXTRA_ARGS[@]}"} \
            >> "$OUT/logs/eemt_${y}.log" 2>&1 || rc=$?
        if [ "$rc" -eq 0 ]; then
            cp "$OUT/$y/monthly_stats_${y}.csv" "$STATS_DIR/stats_${y}.csv" || rc=1
        fi
        echo "$rc" > "$STATE/$y.rc.tmp" && mv "$STATE/$y.rc.tmp" "$STATE/$y.rc"
    ) &
    echo $! > "$STATE/$y.pid"
    log "launched year=${y} pid=$!"
}

own_running() {
    local n=0 y pid
    for y in $(seq "$START_YEAR" "$END_YEAR"); do
        [ -f "$STATE/$y.pid" ] || continue
        if [ -f "$STATE/$y.rc" ]; then
            rm -f "$STATE/$y.pid"
            log "finished year=${y} exit=$(cat "$STATE/$y.rc")"
            continue
        fi
        pid=$(cat "$STATE/$y.pid")
        if kill -0 "$pid" 2> /dev/null; then
            n=$((n + 1))
        elif [ -f "$STATE/$y.rc" ]; then  # finished between the two checks
            rm -f "$STATE/$y.pid"
            log "finished year=${y} exit=$(cat "$STATE/$y.rc")"
        else  # gone without a status: count as failed
            echo 1 > "$STATE/$y.rc"
            rm -f "$STATE/$y.pid"
            log "finished year=${y} without status: failed"
        fi
    done
    echo "$n"
}

next_year() {
    local y
    for y in $(seq "$START_YEAR" "$END_YEAR"); do
        if [ ! -f "$STATE/$y.pid" ] && [ ! -f "$STATE/$y.rc" ]; then
            echo "$y"
            return 0
        fi
    done
    return 1
}

all_finished() {
    local y
    for y in $(seq "$START_YEAR" "$END_YEAR"); do
        [ -f "$STATE/$y.rc" ] || return 1
    done
}

ticks=0
while true; do
    own=$(own_running)
    if all_finished; then
        # a worker may have written its status after own_running looked at it:
        # reap the workers and log every finish before leaving
        wait
        own_running > /dev/null
        break
    fi
    load1=$(awk 'NR == 1 { print $1 }' "$LOADAVG" 2> /dev/null || true)
    avail_kb=$(awk '/^MemAvailable:/ { print $2 }' "$MEMINFO" 2> /dev/null || true)
    reason=""
    if ! [[ "$load1" =~ ^[0-9]+(\.[0-9]+)?$ ]]; then
        reason="unreadable-load "
    elif ! [[ "$avail_kb" =~ ^[0-9]+$ ]]; then
        reason="unreadable-memory "
    else
        free_cores=$(awk -v c="$NCORES" -v l="$load1" 'BEGIN { printf "%d", c - l }')
        free_gb=$((avail_kb / 1024 / 1024))
        [ "$own" -ge "$MAX_OWN" ] && reason="${reason}max_own "
        [ "$free_cores" -lt "$MIN_FREE_CORES" ] && reason="${reason}cores "
        [ "$free_gb" -lt "$MIN_FREE_GB" ] && reason="${reason}ram "
    fi
    if [ -z "$reason" ]; then
        if y=$(next_year); then
            log "ok own=${own} free_cores=${free_cores} free_gb=${free_gb} -> launch ${y}"
            launch_year "$y"
        fi
    else
        log "hold own=${own} load=${load1:-?} reason=${reason}"
    fi
    ticks=$((ticks + 1))
    if [ "$MAX_TICKS" -gt 0 ] && [ "$ticks" -ge "$MAX_TICKS" ]; then
        log "stopping after MAX_TICKS=${MAX_TICKS}"
        wait
        own_running > /dev/null
        break
    fi
    sleep "$TICK"
done

failed=()
for y in $(seq "$START_YEAR" "$END_YEAR"); do
    rc=$(cat "$STATE/$y.rc" 2> /dev/null || echo pending)
    [ "$rc" = 0 ] || failed+=("$y:$rc")
done
if [ "${#failed[@]}" -gt 0 ]; then
    log "done with failed or pending years: ${failed[*]}"
    exit 1
fi
log "all years complete"
