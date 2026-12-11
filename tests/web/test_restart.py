# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""Start-up reconciliation after a restart (F-C-273, F-C-318)."""

from __future__ import annotations

from pathlib import Path

import pytest
from fakes import FakeBackend
from web_helpers import AUTH, TOKEN

pytestmark = pytest.mark.web


def seed(settings) -> dict[str, str]:
    from store import JobStatus, JobStore

    store = JobStore(settings.db_path)
    settings.data_dir.mkdir(parents=True)
    store.init()
    ids = {
        name: store.create_job("solar", {}, upload_id=None, dem_name="x.tif")
        for name in ("pending", "running", "done")
    }
    store.mark_running(ids["running"])
    store.mark_running(ids["done"])
    store.finish(ids["done"], JobStatus.COMPLETED, exit_code=0)
    return ids


def test_active_jobs_fail_and_orphans_are_removed(tmp_path: Path) -> None:
    from app import create_app
    from fastapi.testclient import TestClient
    from settings import Settings

    settings = Settings.for_data_dir(tmp_path / "data", api_token=TOKEN)
    ids = seed(settings)
    stray = "e" * 32  # a container of this instance whose row is gone
    backend = FakeBackend()
    backend.orphans = {ids["running"], stray}
    app = create_app(settings, backend)
    with TestClient(app, headers=AUTH) as c:
        jobs = {j["id"]: j for j in c.get("/api/jobs").json()}
        for name in ("pending", "running"):
            assert jobs[ids[name]]["status"] == "failed"
            assert "restart" in jobs[ids[name]]["error_message"]
        assert jobs[ids["done"]]["status"] == "completed"
        assert backend.stopped == {ids["running"], stray}
        assert sorted(backend.removed) == sorted([ids["running"], stray])
        # An interrupted job can be deleted afterwards.
        assert c.delete(f"/api/jobs/{ids['running']}").status_code == 200


def test_reconciliation_tolerates_an_unavailable_backend(tmp_path: Path) -> None:
    from app import create_app
    from containers.workflow_manager import BackendError
    from settings import Settings

    class Down(FakeBackend):
        def list_jobs(self):
            raise BackendError("docker unavailable")

    settings = Settings.for_data_dir(tmp_path / "data", api_token=TOKEN)
    ids = seed(settings)
    app = create_app(settings, Down())
    assert app.state.store.get(ids["running"])["status"] == "failed"


class FlakyList(FakeBackend):
    """list_jobs fails ``failures`` times, then answers."""

    def __init__(self, failures: int, **kw) -> None:
        super().__init__(**kw)
        self.failures = failures
        self.list_calls = 0

    def list_jobs(self):
        from containers.workflow_manager import BackendError

        self.list_calls += 1
        if self.list_calls <= self.failures:
            raise BackendError("API unreachable")
        return super().list_jobs()


class GatedList(FakeBackend):
    """list_jobs fails until ``answer`` is set."""

    def __init__(self, **kw) -> None:
        import threading

        super().__init__(**kw)
        self.answer = threading.Event()
        self.list_calls = 0

    def list_jobs(self):
        from containers.workflow_manager import BackendError

        self.list_calls += 1
        if not self.answer.is_set():
            raise BackendError("API unreachable")
        return super().list_jobs()


def test_reconciliation_is_retried_until_the_backend_answers(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """F-C-554: the backend cannot be listed at start-up. Until it can, a job
    failed by the restart is treated as "container may be running" (no delete);
    then its leftover container is stopped and removed, and only then can the
    job be deleted. Jobs this process started meanwhile are not touched."""
    import app as app_module
    from app import create_app
    from fastapi.testclient import TestClient
    from settings import Settings
    from web_helpers import submit as submit_job
    from web_helpers import upload, wait_for

    monkeypatch.setattr(app_module, "RECONCILE_RETRY_SECONDS", (0.3, 0.3))
    settings = Settings.for_data_dir(tmp_path / "data", api_token=TOKEN)
    ids = seed(settings)
    backend = FlakyList(failures=3, hold=True)
    backend.orphans = {ids["running"]}
    with TestClient(create_app(settings, backend), headers=AUTH) as c:
        assert c.get(f"/api/jobs/{ids['running']}").json()["status"] == "failed"
        assert c.delete(f"/api/jobs/{ids['running']}").status_code == 409
        fresh = submit_job(c, upload(c))  # started while reconciliation retries
        wait_for(lambda: fresh in backend.running)
        wait_for(lambda: ids["running"] in backend.removed, timeout=10)
        assert backend.list_calls >= 4
        assert ids["running"] in backend.stopped
        assert fresh not in backend.stopped and fresh in backend.running
        assert c.delete(f"/api/jobs/{ids['running']}").status_code == 200
        # The pending row never had a container: deletable once listed.
        assert c.delete(f"/api/jobs/{ids['pending']}").status_code == 200
        backend.release.set()
        wait_for(lambda: c.get(f"/api/jobs/{fresh}").json()["status"] == "completed")


def test_unconfirmed_rows_survive_a_second_restart(tmp_path: Path) -> None:
    """F-C-554: a row whose container was never confirmed gone stays protected
    across restarts until a reconciliation succeeds."""
    from app import create_app
    from settings import Settings

    settings = Settings.for_data_dir(tmp_path / "data", api_token=TOKEN)
    ids = seed(settings)
    create_app(settings, FlakyList(failures=1))  # first restart: cannot list
    backend = FakeBackend()
    backend.orphans = {ids["running"]}
    app = create_app(settings, backend)  # second restart: lists, removes
    assert backend.stopped == {ids["running"]}
    assert app.state.store.get(ids["running"])["container_gone"] == 1


OLD_STATUSES = ("pending", "running", "cancelled", "failed", "completed")


def old_database(db: Path) -> dict[str, str]:
    """A jobs table as the version before container_gone wrote it, one row per
    status; returns status -> job id."""
    import sqlite3

    ids = {status: c * 32 for status, c in zip(OLD_STATUSES, "abcde", strict=True)}
    db.parent.mkdir(parents=True, exist_ok=True)
    with sqlite3.connect(db) as conn:
        conn.execute(
            "CREATE TABLE jobs (id TEXT PRIMARY KEY, workflow_type TEXT NOT NULL, "
            "status TEXT NOT NULL, created_at TEXT NOT NULL, started_at TEXT, "
            "completed_at TEXT, parameters TEXT NOT NULL, upload_id TEXT, "
            "dem_name TEXT, error_message TEXT, exit_code INTEGER, "
            "progress INTEGER NOT NULL DEFAULT 0)"
        )
        for status, job_id in ids.items():
            conn.execute(
                "INSERT INTO jobs (id, workflow_type, status, created_at, "
                "parameters) VALUES (?, 'solar', ?, '2026-01-01T00:00:00+00:00', "
                "'{}')",
                (job_id, status),
            )
    return ids


def test_database_of_an_earlier_version_gains_the_column(tmp_path: Path) -> None:
    """F-C-554: rows written before container_gone existed. Only a completed
    row's container is known to have exited; a pending, running, cancelled
    (its stop may have failed) or failed (e.g. interrupted by a restart whose
    reconciliation could not list) row may still have a running container."""
    from store import JobStore

    db = tmp_path / "jobs.db"
    ids = old_database(db)
    store = JobStore(db)
    store.init()
    store.init()  # idempotent: a second start does not reset the column
    gone = {s: store.get(ids[s])["container_gone"] for s in OLD_STATUSES}
    assert gone == {
        "pending": 0,
        "running": 0,
        "cancelled": 0,
        "failed": 0,
        "completed": 1,
    }
    store.mark_container_gone(ids["running"])
    store.init()
    assert store.get(ids["running"])["container_gone"] == 1
    new = store.create_job("solar", {}, upload_id=None, dem_name=None)
    assert store.get(new)["container_gone"] == 0


def test_upgrade_restart_that_cannot_list_protects_old_rows(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """F-C-554 on the upgrade restart: the first start of this version cannot
    list the backend while a job of the old version still runs. Its row must
    not be deletable (nor its results removed) until the container is gone."""
    import app as app_module
    from app import create_app
    from fastapi.testclient import TestClient
    from settings import Settings
    from web_helpers import wait_for

    monkeypatch.setattr(app_module, "RECONCILE_RETRY_SECONDS", (0.3, 0.3))
    settings = Settings.for_data_dir(tmp_path / "data", api_token=TOKEN)
    ids = old_database(settings.db_path)
    for job_id in ids.values():
        (settings.results_dir / job_id).mkdir(parents=True)
    backend = GatedList()
    backend.orphans = {ids["running"]}  # its container still runs
    old = [ids[s] for s in ("pending", "running", "cancelled", "failed")]
    with TestClient(create_app(settings, backend), headers=AUTH) as c:
        row = c.get(f"/api/jobs/{ids['running']}").json()
        assert row["status"] == "failed" and row["container_gone"] == 0
        wait_for(lambda: backend.list_calls >= 2)  # a retry failed as well
        for status in ("pending", "running", "cancelled", "failed"):
            assert c.delete(f"/api/jobs/{ids[status]}").status_code == 409, status
        assert (settings.results_dir / ids["running"]).is_dir()
        assert ids["running"] not in backend.stopped
        assert c.delete(f"/api/jobs/{ids['completed']}").status_code == 200
        # Once the backend answers, the leftover container is stopped and
        # removed, and every old row becomes deletable.
        backend.answer.set()
        wait_for(
            lambda: all(
                c.get(f"/api/jobs/{j}").json()["container_gone"] == 1 for j in old
            ),
            timeout=10,
        )
        assert ids["running"] in backend.stopped
        assert ids["running"] in backend.removed
        for status in ("pending", "running", "cancelled", "failed"):
            assert c.delete(f"/api/jobs/{ids[status]}").status_code == 200, status
