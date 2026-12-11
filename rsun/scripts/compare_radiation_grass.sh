#!/usr/bin/env bash
# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: GPL-2.0-or-later
#
# Compare rsun's daily global irradiation and insolation time with GRASS r.sun on a DEM
# (default sol/examples/mcn_10m.tif), days 1, 80, 172, 266 and 355, step 0.25 h, Linke 1.9,
# albedo 0.2:
#   rsun without horizons      vs r.sun -p
#   rsun with N horizons       vs r.sun with r.horizon maps every 360/N degrees (SDR-037 A)
#   rsun with N horizons       vs r.sun's default line-of-sight shading
#   r.sun line of sight        vs r.sun with r.horizon maps (GRASS's two modes)
#
#   rsun/scripts/compare_radiation_grass.sh OUTDIR [DEM] [N_DIRECTIONS]
#
# Environment: RSUN_RUST_IMAGE (rsun toolchain + GDAL, builds the rsun CLI) and
# EEMT_WORKFLOW_IMAGE (GRASS; default eemt:$(cat docker/VERSION)). Results:
# OUTDIR/radiation.json and the printed table.
set -euo pipefail

here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
repo="$(cd "$here/../.." && pwd)"
out="${1:?usage: $0 OUTDIR [DEM] [N_DIRECTIONS]}"
dem="${2:-$repo/sol/examples/mcn_10m.tif}"
n="${3:-36}"
days="1 80 172 266 355"
grass_image="${EEMT_WORKFLOW_IMAGE:-eemt:$(cat "$repo/docker/VERSION")}"
: "${RSUN_RUST_IMAGE:?set RSUN_RUST_IMAGE (rsun toolchain + GDAL)}"
if (( 360 % n != 0 )); then
    echo "N_DIRECTIONS must divide 360 (r.horizon step = 360/N whole degrees)" >&2
    exit 2
fi

mkdir -p "$out/home"
out="$(cd "$out" && pwd)"
cp "$dem" "$out/dem.tif"

docker_run() {
    local image="$1"
    shift
    docker run --rm --name "eemt-rsun-radcmp-$$-$RANDOM" --label eemt-work=1 \
        --user "$(id -u):$(id -g)" -e HOME=/out/home \
        -v "$repo:/repo:ro" -v "$out:/out" -w /out "$image" "$@"
}

docker_run "$RSUN_RUST_IMAGE" bash -c "set -euo pipefail
    export CARGO_HOME=/out/cargo-home CARGO_TARGET_DIR=/out/target
    cd /repo/rsun
    cargo build --release --locked -q -p rsun-cli --no-default-features
    for h in 0 $n; do
        for d in $days; do
            /out/target/release/rsun compute --dem /out/dem.tif --day \$d --step 0.25 \
                --linke 1.9 --albedo 0.2 --horizons \$h --gpu cpu \
                --glob-rad /out/rsun_h\${h}_d\${d}_glob.tif \
                --insol-time /out/rsun_h\${h}_d\${d}_insol.tif > /dev/null
        done
    done"

docker_run "$grass_image" bash -c "set -euo pipefail
    grass --version | head -1
    bash /repo/rsun/scripts/grass_rsun_days.sh /out/dem.tif /out 0.25 1.9 0.2 $((360 / n)) $days
    python -I /repo/rsun/scripts/compare_radiation_grass.py /out $n $days"
