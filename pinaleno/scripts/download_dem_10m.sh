#!/usr/bin/env bash
# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
#
# Download the USGS 3DEP 1/3 arc-second (~10 m) DEM tiles for the Pinaleno + Santa
# Teresa Mountains and build pinaleno_dem_10m.tif (UTM 12N COG, 10 m).
#
#   Pinaleno Mountains:     32.55-32.85 N, -110.10 to -109.80 W (Mt Graham 3267 m)
#   Santa Teresa Mountains: 32.85-33.10 N, -110.30 to -110.05 W (NW extension)
#   bbox with buffer:       32.50-33.15 N, -110.40 to -109.75 W
#   1 x 1 degree tiles:     n33w110, n34w110, n33w111, n34w111
#
# Usage: PINALENO_ROOT=/data/pinaleno pinaleno/scripts/download_dem_10m.sh
#   (or PINALENO_DEM_DIR; output $PINALENO_DEM_DIR/pinaleno_dem_10m.tif)
# Every tile must download and open with GDAL, or the script stops with exit 1 before
# the mosaic is built; downloads go to a .part file first, so an interrupted download
# is never taken for a complete tile.
set -euo pipefail

DATA_DIR=${PINALENO_DEM_DIR:-${PINALENO_ROOT:?set PINALENO_ROOT or PINALENO_DEM_DIR}/dem}
TILES_DIR="$DATA_DIR/tiles"
mkdir -p "$TILES_DIR"

NORTH=33.15
SOUTH=32.50
WEST=-110.40
EAST=-109.75
TARGET_SRS="EPSG:32612"
TARGET_RES=10
USGS_BASE="https://prd-tnm.s3.amazonaws.com/StagedProducts/Elevation/13/TIFF/current"
TILES=(n33w110 n34w110 n33w111 n34w111)

echo "Pinaleno 10 m DEM: W=$WEST S=$SOUTH E=$EAST N=$NORTH -> $TARGET_SRS @ ${TARGET_RES} m"

tile_ok() { [ -s "$1" ] && gdalinfo "$1" > /dev/null 2>&1; }

for tile in "${TILES[@]}"; do
    out="$TILES_DIR/USGS_13_${tile}.tif"
    if tile_ok "$out"; then
        echo "[CACHE] $tile"
        continue
    fi
    url="$USGS_BASE/${tile}/USGS_13_${tile}.tif"
    echo "[DOWNLOAD] $tile"
    rm -f "$out.part"
    if ! curl -fsSL --retry 3 -o "$out.part" "$url"; then
        rm -f "$out.part"
        echo "ERROR: download failed: $url" >&2
        exit 1
    fi
    mv "$out.part" "$out"
    tile_ok "$out" || { echo "ERROR: not a readable raster: $out" >&2; exit 1; }
done

VRT="$DATA_DIR/pinaleno_mosaic.vrt"
TILE_FILES=()
for tile in "${TILES[@]}"; do TILE_FILES+=("$TILES_DIR/USGS_13_${tile}.tif"); done
gdalbuildvrt -overwrite "$VRT" "${TILE_FILES[@]}" > /dev/null

OUT_TIF="$DATA_DIR/pinaleno_dem_10m.tif"
gdalwarp -overwrite -t_srs "$TARGET_SRS" -te_srs EPSG:4326 \
    -te "$WEST" "$SOUTH" "$EAST" "$NORTH" -tr "$TARGET_RES" "$TARGET_RES" \
    -r bilinear -of COG -co COMPRESS=LZW -co BLOCKSIZE=512 -co OVERVIEWS=AUTO \
    -co RESAMPLING=AVERAGE -co NUM_THREADS=ALL_CPUS "$VRT" "$OUT_TIF.part.tif"
mv "$OUT_TIF.part.tif" "$OUT_TIF"
gdalinfo "$OUT_TIF" | head -25
echo "DEM: $OUT_TIF"
