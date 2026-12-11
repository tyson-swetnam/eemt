# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
#
# CI-only test image for the notebooks and the report helpers: the environment of
# notebooks/conda-lock.yml (GRASS GIS 8.5, GDAL, netCDF4, SciPy, pandas, matplotlib,
# nbclient, pytest; every package pinned by URL and sha256) installed with micromamba.
# It runs tests/notebooks, tests/reports and tests/workflow/test_stats_describe.py
# (.github/workflows/tests.yml, job "notebooks"); the source is bind-mounted read-only
# and nothing of the repository is copied in. It is never pushed or shipped.
#
# Build from the repository root (the build context):
#   docker build -f docker/notebooks/Dockerfile -t eemt-notebooks:ci .
FROM mambaorg/micromamba:2.10.0-ubuntu24.04@sha256:c3897a06f87c1c13f038188b3665a8c4162da62eac5109ae6a939d1e290dcefa

USER root
COPY notebooks/conda-lock.yml /tmp/nb/conda-lock.yml
COPY scripts/locks/assert-conda-env.sh /tmp/nb/assert-conda-env.sh

# The lock file name ends in "-lock.yml" (micromamba reads any other name as a plain
# environment file); assert-conda-env.sh fails the build unless exactly the locked
# name-version-build set (and the locked pip packages) is installed.
RUN set -eu; \
    export CONDA_PKGS_DIRS=/tmp/nb/pkgs; \
    micromamba create -y -p /opt/nbenv -f /tmp/nb/conda-lock.yml; \
    rm -rf /tmp/nb/pkgs; \
    bash /tmp/nb/assert-conda-env.sh /tmp/nb/conda-lock.yml /opt/nbenv; \
    micromamba run -p /opt/nbenv /bin/sh -c \
      'for v in GDAL_DATA GDAL_DRIVER_PATH PROJ_DATA; do printf "%s=%s\n" "$v" "$(printenv "$v")"; done' \
      > /opt/nbenv/activation.env; \
    cat /opt/nbenv/activation.env

# Static environment (no activation script runs under `docker run ... python`). The
# RUN step below fails the build if it disagrees with the activation scripts.
# PROJ_NETWORK=OFF: tests never fetch PROJ grids from the network.
ENV PATH=/opt/nbenv/bin:/usr/local/sbin:/usr/local/bin:/usr/sbin:/usr/bin:/sbin:/bin \
    GISBASE=/opt/nbenv/lib/grass85 \
    GDAL_DATA=/opt/nbenv/share/gdal \
    GDAL_DRIVER_PATH=/opt/nbenv/lib/gdalplugins \
    PROJ_DATA=/opt/nbenv/share/proj \
    PROJ_NETWORK=OFF \
    MPLBACKEND=Agg \
    HOME=/tmp/home

RUN set -eu; \
    mkdir -p "$HOME" && chmod 1777 "$HOME"; \
    printf 'GDAL_DATA=%s\nGDAL_DRIVER_PATH=%s\nPROJ_DATA=%s\n' \
      "$GDAL_DATA" "$GDAL_DRIVER_PATH" "$PROJ_DATA" > /tmp/nb/static.env; \
    diff /opt/nbenv/activation.env /tmp/nb/static.env; \
    test -d "$GISBASE/bin"; \
    grass --version | head -1; \
    python -c "import osgeo.gdal, netCDF4, scipy, pandas, matplotlib, nbclient, pytest; print('imports OK')"; \
    rm -rf /tmp/nb "$HOME"/.grass* && chmod 1777 "$HOME"

WORKDIR /repo
