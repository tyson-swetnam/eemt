#!/usr/bin/env bash
# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: GPL-2.0-or-later
#
# Compare rsun-core's horizon angles with GRASS r.horizon (raster mode): the check SDR-037 A
# asks for, tolerance 1/300 rad plus the known sampling differences (rsun/README.md,
# "Horizons").
#
#   rsun/scripts/compare_horizons_grass.sh OUTDIR [DEM] [N_DIRECTIONS]
#
#   DEM          default sol/examples/mcn_10m.tif
#   N_DIRECTIONS default 36 (r.horizon step = 360 / N degrees; N must divide 360)
#
# Environment:
#   RSUN_RUST_IMAGE      image with the rsun toolchain, GDAL headers and libclang, used to
#                        build and run the dump_horizons example; or
#   RSUN_HORIZONS        an existing dump_horizons output (.f32 next to its .json)
#   EEMT_WORKFLOW_IMAGE  GRASS image (default eemt:$(cat docker/VERSION))
#
# GRASS runs twice: on the DEM in its own CRS, where r.horizon turns each direction to true
# north (r.horizon main.c:1170-1206) while rsun marches in grid directions (as r.sun's own
# line-of-sight test does), and on the same cells relabelled to a Mercator CRS (meridian
# convergence 0 everywhere), which leaves only the sampling differences. Results:
# OUTDIR/native.json, OUTDIR/mercator.json and the printed summaries.
set -euo pipefail

here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
repo="$(cd "$here/../.." && pwd)"
out="${1:?usage: $0 OUTDIR [DEM] [N_DIRECTIONS]}"
dem="${2:-$repo/sol/examples/mcn_10m.tif}"
n="${3:-36}"
grass_image="${EEMT_WORKFLOW_IMAGE:-eemt:$(cat "$repo/docker/VERSION")}"
if (( 360 % n != 0 )); then
    echo "N_DIRECTIONS must divide 360 (r.horizon step = 360/N whole degrees)" >&2
    exit 2
fi
step=$(( 360 / n ))

mkdir -p "$out/home"
out="$(cd "$out" && pwd)"
cp "$dem" "$out/dem.tif"

docker_run() {
    local image="$1"
    shift
    docker run --rm --name "eemt-rsun-hzcmp-$$-$RANDOM" --label eemt-work=1 \
        --user "$(id -u):$(id -g)" -e HOME=/out/home \
        -v "$repo:/repo:ro" -v "$out:/out" -w /out "$image" "$@"
}

if [[ -n "${RSUN_HORIZONS:-}" ]]; then
    cp "$RSUN_HORIZONS" "$out/rsun.f32"
    cp "$RSUN_HORIZONS.json" "$out/rsun.f32.json"
else
    : "${RSUN_RUST_IMAGE:?set RSUN_RUST_IMAGE (rsun toolchain + GDAL) or RSUN_HORIZONS}"
    docker_run "$RSUN_RUST_IMAGE" bash -c "set -euo pipefail
        export CARGO_HOME=/out/cargo-home CARGO_TARGET_DIR=/out/target
        cd /repo/rsun
        cargo run --release --locked -q -p rsun-core --features io --example dump_horizons \
            -- /out/dem.tif /out/rsun.f32 $n"
fi

docker_run "$grass_image" bash -c '
    set -euo pipefail
    python -I - <<"EOF"
from osgeo import gdal, osr
gdal.UseExceptions()
ds = gdal.Open("/out/dem.tif")
gt = ds.GetGeoTransform()
src = osr.SpatialReference(wkt=ds.GetProjection())
src.SetAxisMappingStrategy(osr.OAMS_TRADITIONAL_GIS_ORDER)
ll = osr.SpatialReference()
ll.ImportFromEPSG(4326)
ll.SetAxisMappingStrategy(osr.OAMS_TRADITIONAL_GIS_ORDER)
cx = gt[0] + gt[1] * ds.RasterXSize / 2
cy = gt[3] + gt[5] * ds.RasterYSize / 2
lon, lat, _ = osr.CoordinateTransformation(src, ll).TransformPoint(cx, cy)
# Meridian convergence at the centre: grid azimuth of true north (positive = east of grid
# north), from a point 0.01 degree further north.
import math
x2, y2, _ = osr.CoordinateTransformation(ll, src).TransformPoint(lon, lat + 0.01)
gamma = math.degrees(math.atan2(x2 - cx, y2 - cy))
# Same cells and coordinates, CRS relabelled to Mercator: grid north = true north.
gdal.Translate("/out/dem_mercator.tif", ds,
               outputSRS=f"+proj=merc +lon_0={lon:.6f} +datum=WGS84 +units=m +no_defs")
print(f"DEM centre {lat:.4f} N {lon:.4f} E; true north is {gamma:+.3f} deg from grid north")
EOF
    grass --version | head -1
    bash /repo/rsun/scripts/grass_horizons.sh /out/dem.tif /out/grass_native '"$step"'
    bash /repo/rsun/scripts/grass_horizons.sh /out/dem_mercator.tif /out/grass_mercator '"$step"'
    for crs in native mercator; do
        python -I /repo/rsun/scripts/compare_horizons_grass.py /out/rsun.f32 \
            /out/grass_$crs /out/dem.tif "rsun vs r.horizon ($crs CRS)" /out/$crs.json \
            > /out/$crs.txt
        head -5 /out/$crs.txt
    done
'
