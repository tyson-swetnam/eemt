# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""Configuration of the EEMT web app and its cleanup CLI.

One data directory holds everything the service writes::

    $EEMT_DATA_DIR/
        jobs.db          job table (EEMT_DB_PATH overrides the location)
        uploads/         uploaded DEMs, stored as <upload id>.tif
        results/<job>/   workflow output of one job, mounted into its container

The web app and ``cleanup_jobs.py`` read the same settings, so they always open the
same database. Nothing here touches the file system: :meth:`Settings.from_env` only
reads the environment.

Environment variables (default in brackets):

- ``EEMT_DATA_DIR``: data directory, absolute [see below]
- ``EEMT_DB_PATH``: job database [``$EEMT_DATA_DIR/jobs.db``]
- ``EEMT_WORKFLOW_IMAGE``: workflow container image [``eemt:<docker/VERSION>``]
- ``EEMT_API_TOKEN``: token required on upload, submit, cancel, delete and
  cleanup; surrounding white space (a file's trailing newline) is stripped, and a
  blank value is an error [unset: a random token is written once to
  ``$EEMT_DATA_DIR/api-token``, mode 0600, and reused]
- ``EEMT_HOST``, ``EEMT_PORT``: address and port the server binds [127.0.0.1, 5000]
- ``EEMT_MAX_UPLOAD_MB``: largest accepted DEM upload in MiB [2048]
- ``EEMT_JOB_MEMORY``: ``docker run --memory`` of a workflow container [8g]
- ``EEMT_CONTAINER_USER``: ``docker run --user`` of a workflow container, or the
  ``runAsUser``/``runAsGroup`` of a Kubernetes Job pod [the web process's own uid:gid]
- ``EEMT_BACKEND``: how jobs run: ``docker`` (one ``docker run`` per job) or
  ``kubernetes`` (one Kubernetes Job per job, see
  ``containers/kubernetes_backend.py`` for its ``EEMT_K8S_*`` variables) [docker]

The default data directory is ``$XDG_DATA_HOME/eemt-web`` (``~/.local/share/eemt-web``),
never the source tree and never a shared ``/tmp`` path.
"""

from __future__ import annotations

import os
from collections.abc import Mapping
from dataclasses import dataclass, field
from pathlib import Path

# Release of the workflow image this web app is built against; keep equal to
# docker/VERSION (tests/web/test_workflow_image.py checks it).
EEMT_VERSION = "3.0.0"
DEFAULT_WORKFLOW_IMAGE = f"eemt:{EEMT_VERSION}"
BACKENDS = ("docker", "kubernetes")


class SettingsError(ValueError):
    """The environment describes an unusable configuration."""


def _default_data_dir(env: Mapping[str, str]) -> Path:
    base = env.get("XDG_DATA_HOME") or str(Path.home() / ".local" / "share")
    return Path(base) / "eemt-web"


def _bind_safe(path: Path, what: str) -> Path:
    """Paths end up in ``docker run --mount``: absolute, no ',' (field separator)."""
    if not path.is_absolute():
        raise SettingsError(f"{what} must be an absolute path, got {path}")
    if "," in str(path):
        raise SettingsError(f"{what} must not contain ',': {path}")
    return path


@dataclass(frozen=True)
class Settings:
    """Resolved configuration; build it with :meth:`from_env` or directly in tests."""

    data_dir: Path
    db_path: Path
    workflow_image: str = DEFAULT_WORKFLOW_IMAGE
    host: str = "127.0.0.1"
    port: int = 5000
    max_upload_mb: int = 2048
    job_memory: str = "8g"
    container_user: str | None = None
    api_token: str | None = field(default=None, repr=False)
    backend: str = "docker"

    def __post_init__(self) -> None:
        _bind_safe(self.data_dir, "EEMT_DATA_DIR")
        if self.backend not in BACKENDS:
            raise SettingsError(
                f"EEMT_BACKEND must be one of {', '.join(BACKENDS)}, "
                f"got {self.backend!r}"
            )
        if not self.db_path.is_absolute():
            raise SettingsError(f"EEMT_DB_PATH must be absolute, got {self.db_path}")

    @property
    def max_upload_bytes(self) -> int:
        return self.max_upload_mb * (1 << 20)

    @property
    def token_file(self) -> Path:
        return self.data_dir / "api-token"

    @property
    def uploads_dir(self) -> Path:
        return self.data_dir / "uploads"

    @property
    def results_dir(self) -> Path:
        return self.data_dir / "results"

    @classmethod
    def for_data_dir(
        cls, data_dir: Path, db_path: Path | None = None, **kwargs: object
    ) -> Settings:
        """Settings with every path under ``data_dir`` (tests, cleanup CLI)."""
        data_dir = data_dir.resolve()
        db = (db_path or data_dir / "jobs.db").resolve()
        return cls(data_dir=data_dir, db_path=db, **kwargs)  # type: ignore[arg-type]

    @classmethod
    def from_env(cls, env: Mapping[str, str] | None = None) -> Settings:
        env = os.environ if env is None else env
        data_dir = Path(env.get("EEMT_DATA_DIR") or _default_data_dir(env))
        db_path = Path(env.get("EEMT_DB_PATH") or data_dir / "jobs.db")
        try:
            port = int(env.get("EEMT_PORT", "5000"))
            max_upload_mb = int(env.get("EEMT_MAX_UPLOAD_MB", "2048"))
        except ValueError:
            raise SettingsError(
                "EEMT_PORT and EEMT_MAX_UPLOAD_MB must be integers"
            ) from None
        # A Secret created with `kubectl create secret --from-file` keeps the file's
        # trailing newline; a header can never carry one, so it is stripped here
        # (as load_or_create_token strips the generated token file).
        api_token = env.get("EEMT_API_TOKEN")
        if api_token is not None and api_token != "":
            api_token = api_token.strip()
            if not api_token:
                raise SettingsError("EEMT_API_TOKEN is set but blank")
        return cls(
            data_dir=data_dir,
            db_path=db_path,
            workflow_image=env.get("EEMT_WORKFLOW_IMAGE") or DEFAULT_WORKFLOW_IMAGE,
            host=env.get("EEMT_HOST") or "127.0.0.1",
            port=port,
            max_upload_mb=max_upload_mb,
            job_memory=env.get("EEMT_JOB_MEMORY") or "8g",
            container_user=env.get("EEMT_CONTAINER_USER") or None,
            api_token=api_token or None,
            backend=(env.get("EEMT_BACKEND") or "docker").strip().lower(),
        )
