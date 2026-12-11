# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""SQLite job table shared by the web app and the cleanup CLI.

Every operation opens its own connection and runs in one transaction that is
committed or rolled back before the connection closes, so an error can never leave
the database locked. Timestamps are written by Python in UTC with an explicit offset
(``2026-12-10T17:55:00+00:00``), so browsers and cleanup compare them correctly.

Status transitions are conditional updates: a job leaves ``pending``/``running`` once
(to ``completed``, ``failed`` or ``cancelled``), and nothing can move it back.

``container_gone`` is 0 from the job's creation until the app knows its workflow
container (or Kubernetes Job) has exited or never existed. A finished job with
``container_gone = 0`` (a cancel whose stop failed, a job failed by a restart whose
leftover container could not be listed or stopped) may still be writing its
results: delete and clean-up leave it alone.
"""

from __future__ import annotations

import json
import re
import sqlite3
import uuid
from collections.abc import Iterator
from contextlib import closing, contextmanager
from datetime import UTC, datetime
from enum import StrEnum
from pathlib import Path
from typing import Any

ID_RE = re.compile(r"^[0-9a-f]{32}$")


class JobStatus(StrEnum):
    PENDING = "pending"
    RUNNING = "running"
    COMPLETED = "completed"
    FAILED = "failed"
    CANCELLED = "cancelled"


ACTIVE = (JobStatus.PENDING, JobStatus.RUNNING)
TERMINAL = (JobStatus.COMPLETED, JobStatus.FAILED, JobStatus.CANCELLED)


def new_id() -> str:
    """Random 32-hex id (job ids and upload ids): safe as a file and container name."""
    return uuid.uuid4().hex


def is_id(value: str) -> bool:
    return bool(ID_RE.fullmatch(value))


def utc_now() -> str:
    return datetime.now(UTC).isoformat(timespec="seconds")


def parse_time(value: str | None) -> datetime | None:
    if not value:
        return None
    t = datetime.fromisoformat(value)
    return t if t.tzinfo else t.replace(tzinfo=UTC)


_SCHEMA = """
CREATE TABLE IF NOT EXISTS jobs (
    id            TEXT PRIMARY KEY,
    workflow_type TEXT NOT NULL,
    status        TEXT NOT NULL,
    created_at    TEXT NOT NULL,
    started_at    TEXT,
    completed_at  TEXT,
    parameters    TEXT NOT NULL,
    upload_id     TEXT,
    dem_name      TEXT,
    error_message TEXT,
    exit_code     INTEGER,
    progress      INTEGER NOT NULL DEFAULT 0,
    container_gone INTEGER NOT NULL DEFAULT 1
);
CREATE TABLE IF NOT EXISTS uploads (
    id            TEXT PRIMARY KEY,
    original_name TEXT NOT NULL,
    size          INTEGER NOT NULL,
    created_at    TEXT NOT NULL
);
"""

_JOB_FIELDS = (
    "id, workflow_type, status, created_at, started_at, completed_at, parameters, "
    "upload_id, dem_name, error_message, exit_code, progress, container_gone"
)


def _job(row: sqlite3.Row) -> dict[str, Any]:
    job = dict(row)
    job["parameters"] = json.loads(job["parameters"])
    return job


class JobStore:
    """Job and upload records in one SQLite file."""

    def __init__(self, db_path: Path) -> None:
        self.db_path = db_path

    @contextmanager
    def _tx(self) -> Iterator[sqlite3.Connection]:
        with closing(sqlite3.connect(self.db_path, timeout=10)) as conn:
            conn.row_factory = sqlite3.Row
            with conn:  # commit on success, roll back on error
                yield conn

    def init(self) -> None:
        self.db_path.parent.mkdir(parents=True, exist_ok=True)
        with self._tx() as conn:
            conn.executescript(_SCHEMA)
            # One write transaction for the check and the migration, so a
            # concurrent start (the app and the cleanup CLI) cannot add the
            # column twice, and a crash cannot leave it added but not set.
            conn.execute("BEGIN IMMEDIATE")
            columns = {r["name"] for r in conn.execute("PRAGMA table_info(jobs)")}
            if "container_gone" not in columns:
                # A database of an earlier version. Only a completed job's
                # container is known to have exited: a pending or running job
                # (still running when that version stopped), a cancelled one
                # (its stop may have failed) or a failed one (e.g. failed by a
                # restart that could not list its container) may still have a
                # container writing results. Those stay protected until the
                # start-up reconciliation confirms their containers are gone.
                conn.execute(
                    "ALTER TABLE jobs ADD COLUMN "
                    "container_gone INTEGER NOT NULL DEFAULT 1"
                )
                conn.execute(
                    "UPDATE jobs SET container_gone = 0 WHERE status != ?",
                    (JobStatus.COMPLETED,),
                )

    def writable(self) -> bool:
        """True if a write transaction can be opened (health check)."""
        try:
            with closing(sqlite3.connect(self.db_path, timeout=2)) as conn:
                conn.execute("BEGIN IMMEDIATE")
                conn.execute("SELECT count(*) FROM jobs").fetchone()
                conn.rollback()
            return True
        except sqlite3.Error:
            return False

    # --- uploads -------------------------------------------------------------

    def add_upload(self, upload_id: str, original_name: str, size: int) -> None:
        with self._tx() as conn:
            conn.execute(
                "INSERT INTO uploads (id, original_name, size, created_at) "
                "VALUES (?, ?, ?, ?)",
                (upload_id, original_name, size, utc_now()),
            )

    def get_upload(self, upload_id: str) -> dict[str, Any] | None:
        with self._tx() as conn:
            row = conn.execute("SELECT * FROM uploads WHERE id = ?", (upload_id,))
            found = row.fetchone()
        return dict(found) if found else None

    def list_uploads(self) -> list[dict[str, Any]]:
        with self._tx() as conn:
            rows = conn.execute("SELECT * FROM uploads").fetchall()
        return [dict(r) for r in rows]

    def upload_in_use(self, upload_id: str, *, besides: str | None = None) -> bool:
        """True if a job other than ``besides`` references the upload."""
        with self._tx() as conn:
            row = conn.execute(
                "SELECT 1 FROM jobs WHERE upload_id = ? AND id IS NOT ? LIMIT 1",
                (upload_id, besides),
            ).fetchone()
        return row is not None

    def delete_upload(self, upload_id: str) -> None:
        with self._tx() as conn:
            conn.execute("DELETE FROM uploads WHERE id = ?", (upload_id,))

    # --- jobs ----------------------------------------------------------------

    def create_job(
        self,
        workflow_type: str,
        parameters: dict[str, Any],
        *,
        upload_id: str | None,
        dem_name: str | None,
    ) -> str:
        job_id = new_id()
        with self._tx() as conn:
            conn.execute(
                "INSERT INTO jobs (id, workflow_type, status, created_at, parameters, "
                "upload_id, dem_name, container_gone) VALUES (?, ?, ?, ?, ?, ?, ?, 0)",
                (
                    job_id,
                    workflow_type,
                    JobStatus.PENDING,
                    utc_now(),
                    json.dumps(parameters),
                    upload_id,
                    dem_name,
                ),
            )
        return job_id

    def get(self, job_id: str) -> dict[str, Any] | None:
        with self._tx() as conn:
            row = conn.execute(
                f"SELECT {_JOB_FIELDS} FROM jobs WHERE id = ?", (job_id,)
            ).fetchone()
        return _job(row) if row else None

    def list(
        self, status: str | None = None, limit: int | None = None
    ) -> list[dict[str, Any]]:
        sql = f"SELECT {_JOB_FIELDS} FROM jobs"
        args: list[Any] = []
        if status:
            sql += " WHERE status = ?"
            args.append(status)
        sql += " ORDER BY created_at DESC, rowid DESC"
        if limit:
            sql += " LIMIT ?"
            args.append(limit)
        with self._tx() as conn:
            rows = conn.execute(sql, args).fetchall()
        return [_job(r) for r in rows]

    def _transition(
        self, job_id: str, frm: tuple[str, ...], sets: str, args: tuple[Any, ...]
    ) -> bool:
        marks = ", ".join("?" for _ in frm)
        with self._tx() as conn:
            cur = conn.execute(
                f"UPDATE jobs SET {sets} WHERE id = ? AND status IN ({marks})",
                (*args, job_id, *frm),
            )
            return cur.rowcount == 1

    def mark_running(self, job_id: str) -> bool:
        return self._transition(
            job_id,
            (JobStatus.PENDING,),
            "status = ?, started_at = ?",
            (JobStatus.RUNNING, utc_now()),
        )

    def set_progress(self, job_id: str, progress: int) -> bool:
        return self._transition(
            job_id,
            (JobStatus.RUNNING,),
            "progress = ?",
            (max(0, min(100, int(progress))),),
        )

    def finish(
        self,
        job_id: str,
        status: JobStatus,
        *,
        exit_code: int | None = None,
        error: str | None = None,
    ) -> bool:
        """Move an active job to a terminal status; False if it already left."""
        assert status in TERMINAL
        progress_sql = ", progress = 100" if status == JobStatus.COMPLETED else ""
        return self._transition(
            job_id,
            ACTIVE,
            "status = ?, completed_at = ?, exit_code = ?, error_message = ?"
            + progress_sql,
            (status, utc_now(), exit_code, error),
        )

    def fail_interrupted(self) -> list[str]:
        """Fail every pending/running job (called once at start-up)."""
        ids = self.active_ids()
        for job_id in ids:
            self.finish(
                job_id,
                JobStatus.FAILED,
                error="interrupted by a restart of the web service",
            )
        return ids

    def cancel(self, job_id: str) -> bool:
        """pending/running -> cancelled; False if the job had already finished."""
        return self.finish(job_id, JobStatus.CANCELLED, error="cancelled by user")

    def mark_container_gone(self, job_id: str) -> None:
        """The job's container has exited, was removed, or never existed."""
        with self._tx() as conn:
            conn.execute("UPDATE jobs SET container_gone = 1 WHERE id = ?", (job_id,))

    def unconfirmed_ids(self) -> list[str]:
        """Jobs whose container is not known to be gone."""
        with self._tx() as conn:
            rows = conn.execute(
                "SELECT id FROM jobs WHERE container_gone = 0"
            ).fetchall()
        return [r["id"] for r in rows]

    def active_ids(self) -> list[str]:
        with self._tx() as conn:
            rows = conn.execute(
                "SELECT id FROM jobs WHERE status IN (?, ?)", ACTIVE
            ).fetchall()
        return [r["id"] for r in rows]

    def delete(self, job_id: str) -> None:
        with self._tx() as conn:
            conn.execute("DELETE FROM jobs WHERE id = ?", (job_id,))
