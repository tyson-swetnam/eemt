#!/usr/bin/env bash
# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: GPL-2.0-or-later
#
# Fetch the Gordon Gulch 10 m DEM that the io-gated rsun tests use, verify its SHA-256, and
# print the line that points the tests at it.
#
#   rsun/scripts/fetch_gordon_gulch_dem.sh [DIR]      (default DIR: ${XDG_CACHE_HOME:-~/.cache}/rsun)
#   eval "$(rsun/scripts/fetch_gordon_gulch_dem.sh)"  # sets RSUN_GORDON_GULCH_DEM
#
# The DEM is USGS 3DEP data (U.S. public domain), 434 x 296 cells, UTM zone 13N, published
# on the project's anonymously readable CyVerse folder. It is not committed to the
# repository. A copy already in DIR is reused when its digest matches.
set -euo pipefail

URL="https://data.cyverse.org/dav-anon/iplant/home/tswetnam/projects/eemt/gordon_gulch/gordongulch_dem_10m_3dep_cog.tif"
SHA256="2a0a5f0b9a3a74550c208a1ecd54e1c3c26993e6c670928f8c5a1c73880644b9"
NAME="gordongulch_dem_10m_3dep_cog.tif"

dir="${1:-${XDG_CACHE_HOME:-$HOME/.cache}/rsun}"
mkdir -p "$dir"
dest="$dir/$NAME"

digest() { sha256sum "$1" | cut -d' ' -f1; }

if [[ -f "$dest" ]] && [[ "$(digest "$dest")" == "$SHA256" ]]; then
    echo "reusing $dest (sha256 ok)" >&2
else
    tmp="$(mktemp "$dir/.$NAME.XXXXXX")"
    trap 'rm -f "$tmp"' EXIT
    curl --fail --silent --show-error --location --retry 3 --output "$tmp" "$URL"
    got="$(digest "$tmp")"
    if [[ "$got" != "$SHA256" ]]; then
        echo "sha256 mismatch for $URL: got $got, expected $SHA256" >&2
        exit 1
    fi
    chmod 644 "$tmp"
    mv "$tmp" "$dest"
    trap - EXIT
    echo "fetched $dest (sha256 ok)" >&2
fi
printf 'export RSUN_GORDON_GULCH_DEM=%q\n' "$(cd "$dir" && pwd)/$NAME"
