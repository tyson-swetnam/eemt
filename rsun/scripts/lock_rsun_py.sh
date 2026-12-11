#!/usr/bin/env bash
# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: GPL-2.0-or-later
#
# Regenerate rsun/rsun-py/requirements-ci.txt (hashed) from requirements-ci.in with uv, in
# the digest-pinned uv image of scripts/locks/lib.sh, for CPython 3.14 on x86_64 Linux
# (manylinux_2_28), as scripts/locks/refresh.sh does for the other pip locks. Without
# --upgrade, pins already in the lock are kept wherever the input allows them, so a second
# run with no upstream change leaves the file unchanged.
#
#   rsun/scripts/lock_rsun_py.sh [--upgrade]
#
# Runs as the calling user; needs Docker and network access to PyPI.
set -euo pipefail

ROOT="$(git -C "$(dirname "${BASH_SOURCE[0]}")" rev-parse --show-toplevel)"
cd "$ROOT"
# shellcheck source=scripts/locks/lib.sh
source scripts/locks/lib.sh

upgrade=()
case "${1:-}" in
    "") ;;
    --upgrade) upgrade=(--upgrade) ;;
    *)
        echo "usage: $0 [--upgrade]" >&2
        exit 2
        ;;
esac

cache="$(mktemp -d)"
trap 'rm -rf "$cache"' EXIT
docker run --rm --name "eemt-lock-rsun-py-$$" --label eemt-work=1 \
    --user "$(id -u):$(id -g)" -e HOME=/cache -e UV_CACHE_DIR=/cache/uv \
    -v "$ROOT:/repo" -v "$cache:/cache" -w /repo "$UV_IMAGE" \
    uv pip compile rsun/rsun-py/requirements-ci.in -o rsun/rsun-py/requirements-ci.txt \
    --generate-hashes \
    --python-version 3.14 \
    --python-platform x86_64-manylinux_2_28 \
    --no-strip-extras \
    --custom-compile-command "rsun/scripts/lock_rsun_py.sh" \
    "${upgrade[@]}"
