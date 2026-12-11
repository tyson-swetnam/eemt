# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
#
# SPDX-License-Identifier: BSD-3-Clause

# EEMT web interface image: eemt-web:<docker/VERSION>.
#
# FastAPI app (web-interface/) that launches workflow containers (eemt:<VERSION>)
# through the host Docker socket. Build from the repository root:
#
#   docker/build.sh web                  # -> eemt-web:<docker/VERSION>
#
# Every base is pinned by digest (scripts/locks/check.sh images); Python packages come
# from the hashed lock web-interface/requirements.txt (pip --require-hashes).

# Docker CLI (static Go binary, Apache-2.0); only the binary is copied.
FROM docker:29.9.3-cli@sha256:5a7af0dcb0e46c803efe9b45371dd21cb500e5b4453250394ac6f06d49b6e6f1 AS docker-cli

FROM python:3.14.10-slim-trixie@sha256:9aaa474097d094040649f2162a627c0049b408f52138d980916788d80f04802f

# Non-root runtime user. EEMT_DOCKER_GID must equal the group of the host's
# /var/run/docker.sock (stat -c %g /var/run/docker.sock) for the image's own user to
# reach the daemon; docker-compose.yml also adds that group at run time (group_add),
# so a container started with another --user works too.
ARG EEMT_UID=1000
ARG EEMT_GID=1000
ARG EEMT_DOCKER_GID=999

ENV PYTHONDONTWRITEBYTECODE=1 \
    PYTHONUNBUFFERED=1 \
    PIP_DISABLE_PIP_VERSION_CHECK=1 \
    PIP_NO_CACHE_DIR=1

COPY --from=docker-cli /usr/local/bin/docker /usr/local/bin/docker
# The Docker CLI is Apache-2.0; its licence and notice travel with the binary (F-A-034).
# Copied verbatim from docker/cli v29.9.3, the release of the docker-cli stage.
COPY docker/web-interface/third-party/docker-cli/LICENSE docker/web-interface/third-party/docker-cli/NOTICE /usr/share/doc/docker-cli/

# Python dependencies first (own layer, changes only with the lock).
COPY web-interface/requirements.txt /tmp/requirements.txt
RUN pip install --require-hashes --root-user-action=ignore -r /tmp/requirements.txt \
    && rm /tmp/requirements.txt \
    && pip check

RUN groupadd --gid "${EEMT_GID}" eemt \
    && if getent group "${EEMT_DOCKER_GID}" >/dev/null; then \
           docker_group="$(getent group "${EEMT_DOCKER_GID}" | cut -d: -f1)"; \
       else \
           groupadd --gid "${EEMT_DOCKER_GID}" docker && docker_group=docker; \
       fi \
    && useradd --uid "${EEMT_UID}" --gid eemt --groups "${docker_group}" \
           --home-dir /home/eemt --create-home --shell /bin/bash eemt

# Only what the web app needs: the FastAPI app, its settings, job store and execution
# backend, templates and static files, and the cleanup CLI.
WORKDIR /app
COPY web-interface/app.py web-interface/cleanup_jobs.py web-interface/settings.py web-interface/store.py /app/
COPY web-interface/containers/ /app/containers/
COPY web-interface/templates/ /app/templates/
COPY web-interface/static/ /app/static/

# Data directory (EEMT_DATA_DIR): jobs.db, uploads/, results/ and the generated
# api-token. Writable for any UID, because compose may run the container with
# --user UID:GID; compose bind-mounts the host data directory at the same absolute
# path instead and points EEMT_DATA_DIR at it. The code files stay root-owned and
# read-only. Importing the app has no side effects, so it is checked here.
RUN mkdir -p /app/data \
    && chown "${EEMT_UID}:${EEMT_GID}" /app/data \
    && chmod 1777 /app/data \
    && python -c "import fastapi, starlette, uvicorn, jinja2, multipart" \
    && python -c "import app, cleanup_jobs, settings, store" \
    && docker --version \
    && state="$(find /app \( -name '*.db' -o -name '*.sqlite' -o -name '*.tif' -o -name '*.tiff' \
           -o -name '*.password' -o -name '.eemt-makeflow-password' -o -name '.env' \
           -o -name 'api-token' -o -name 'cleanup_summary_*.json' -o -name '*.log' \
           -o -name '__pycache__' \) -print)" \
    && if [ -n "${state}" ]; then \
           echo "local state or credentials in the image (validation/findings.toml F-A-012):" >&2; \
           echo "${state}" >&2; exit 1; \
       fi

# Inside the container the server binds all interfaces; docker-compose.yml publishes
# the port on 127.0.0.1 only. Outside a container the app defaults to 127.0.0.1.
ENV PYTHONPATH=/app \
    HOME=/home/eemt \
    EEMT_DATA_DIR=/app/data \
    EEMT_HOST=0.0.0.0 \
    EEMT_PORT=5000 \
    EEMT_SUCCESS_RETENTION_DAYS=7 \
    EEMT_FAILED_RETENTION_HOURS=12

ARG EEMT_VERSION=unset
ARG EEMT_REVISION=unknown
# Commit date of EEMT_REVISION (docker/build.sh), not the build time, so labels are
# reproducible.
ARG EEMT_CREATED=unknown
LABEL org.opencontainers.image.title="eemt-web" \
      org.opencontainers.image.description="EEMT web interface: FastAPI job submission and monitoring; runs eemt workflow containers through the Docker CLI or as Kubernetes Jobs" \
      org.opencontainers.image.version="${EEMT_VERSION}" \
      org.opencontainers.image.revision="${EEMT_REVISION}" \
      org.opencontainers.image.created="${EEMT_CREATED}" \
      org.opencontainers.image.source="https://github.com/tyson-swetnam/eemt" \
      org.opencontainers.image.url="https://tyson-swetnam.github.io/eemt/" \
      org.opencontainers.image.licenses="BSD-3-Clause" \
      org.opencontainers.image.base.name="docker.io/library/python:3.14.10-slim-trixie"

# Numeric UID only (no ":GID"): Docker then takes the primary and supplementary groups
# from /etc/group, so the user is in the docker group; "UID:GID" would drop it.
USER ${EEMT_UID}

# 5000: web interface.
EXPOSE 5000

# No curl in the image: probe /health with the standard library.
HEALTHCHECK --interval=30s --timeout=10s --start-period=40s --retries=3 \
    CMD ["python", "-c", "import sys, urllib.request; sys.exit(0 if urllib.request.urlopen('http://127.0.0.1:5000/health', timeout=5).status == 200 else 1)"]

CMD ["python", "/app/app.py"]
