#!/usr/bin/env bash
# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
#
# Regenerate tests/fixtures/grass/grass_outputs.json: build the synthetic fixtures and run
# GRASS on them inside the workflow image.
#
# usage: tests/fixtures/grass/run_grass_fixtures.sh [IMAGE]
#   IMAGE defaults to $EEMT_WORKFLOW_IMAGE, else eemt:$(cat docker/VERSION).
# The fixture rasters go to a temporary directory and are not committed; fixtures.json
# (inside grass_outputs.json) records the sha256 of every raster's float32 values.
set -euo pipefail

here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
repo="$(cd "$here/../../.." && pwd)"
image="${1:-${EEMT_WORKFLOW_IMAGE:-eemt:$(cat "$repo/docker/VERSION")}}"
image_id="$(docker image inspect "$image" --format '{{.Id}}')"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
mkdir -p "$work/home" "$work/fx"

docker run --rm --name "eemt-grass-fixtures-$$" --label eemt-work=1 \
    --user "$(id -u):$(id -g)" -e HOME=/scratch/home \
    -e EEMT_GRASS_IMAGE_ID="$image_id" -e EEMT_GRASS_IMAGE_TAG="$image" \
    -v "$here:/fixtures-src:ro" -v "$work:/scratch" -w /scratch "$image" \
    bash -c 'set -euo pipefail
        python /fixtures-src/make_fixtures.py /scratch/fx >/dev/null
        grass --tmp-project EPSG:32612 --exec \
            python /fixtures-src/grass_capture.py /scratch/fx /scratch/grass_outputs.json'
cp "$work/grass_outputs.json" "$here/grass_outputs.json"
echo "wrote $here/grass_outputs.json (image $image, $image_id)"
