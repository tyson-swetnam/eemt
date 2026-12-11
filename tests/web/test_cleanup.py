# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""One cleanup function, shared by the CLI and POST /api/cleanup, on the app's DB."""

from __future__ import annotations

import os
import sqlite3
from datetime import UTC, datetime, timedelta
from pathlib import Path

import pytest
from fakes import FakeBackend
from web_helpers import AUTH, REPO, TIFF, TOKEN, upload, wait_for
from web_helpers import submit as submit_job

pytestmark = pytest.mark.web

NOW = datetime(2026, 12, 10, 12, 0, tzinfo=UTC)


def ago(**kw) -> str:
    return (NOW - timedelta(**kw)).isoformat(timespec="seconds")


@pytest.fixture
def env(tmp_path: Path):
    """An app with finished jobs; returns (client, settings, ids)."""
    from app import create_app
    from fastapi.testclient import TestClient
    from settings import Settings

    settings = Settings.for_data_dir(tmp_path / "data", api_token=TOKEN)
    backend = FakeBackend(exit_code=0)
    with TestClient(create_app(settings, backend), headers=AUTH) as c:
        ids = {}
        for name in ("old_ok", "new_ok", "old_bad", "new_bad", "shared_ok"):
            backend.exit_code = 1 if "bad" in name else 0
            up = upload(c) if name != "shared_ok" else None
            ids[name] = up_job = submit_job(c, up or ids["up_old_ok"])
            ids["up_" + name] = up or ids["up_old_ok"]
            wait_for(
                lambda j=up_job: (
                    c.get(f"/api/jobs/{j}").json()["status"] in ("completed", "failed")
                )
            )
        for name in ids:
            if not name.startswith("up_"):
                (settings.results_dir / ids[name] / "out.tif").write_bytes(b"x" * 100)
        c.get(f"/api/jobs/{ids['old_ok']}/results")  # creates the zip
        stamps = {
            "old_ok": ago(days=8),
            "new_ok": ago(days=6),
            "old_bad": ago(hours=13),
            "new_bad": ago(hours=1),  # same calendar day as the cutoff
            "shared_ok": ago(days=1),
        }
        with sqlite3.connect(settings.db_path) as db:
            for name, ts in stamps.items():
                db.execute(
                    "UPDATE jobs SET completed_at = ? WHERE id = ?", (ts, ids[name])
                )
            db.execute("UPDATE uploads SET created_at = ?", (ago(days=30),))
        yield c, settings, ids


def run_cli(settings, *args: str) -> int:
    from cleanup_jobs import main

    return main(["--data-dir", str(settings.data_dir), *args], now=NOW)


def test_cli_requires_data_dir(capsys) -> None:
    from cleanup_jobs import main

    with pytest.raises(SystemExit) as exc:
        main([])
    assert exc.value.code != 0
    assert "--data-dir" in capsys.readouterr().err


def test_cli_and_app_share_one_database(env) -> None:
    """F-C-271, F-A-029 (database part): the CLI sees the app's jobs."""
    from cleanup_jobs import cleanup
    from settings import Settings

    c, settings, ids = env
    cli_settings = Settings.for_data_dir(settings.data_dir)
    assert cli_settings.db_path == settings.db_path
    report = cleanup(cli_settings, apply=False, now=NOW)
    assert ids["old_ok"] in report.results_removed


def test_default_is_a_dry_run(env) -> None:
    """F-C-286: nothing is deleted without --apply."""
    c, settings, ids = env
    before = sorted(p.name for p in settings.data_dir.rglob("*"))
    assert run_cli(settings) == 0
    assert sorted(p.name for p in settings.data_dir.rglob("*")) == before
    assert len(c.get("/api/jobs").json()) == 5


def test_apply_follows_the_retention_policy(env) -> None:
    """F-C-270, F-C-275, F-C-276, F-C-288."""
    c, settings, ids = env
    assert run_cli(settings, "--apply") == 0
    res = settings.results_dir
    jobs = {j["id"]: j for j in c.get("/api/jobs").json()}
    # Completed past 7 days: results and zip removed, the row (configuration) kept.
    assert not (res / ids["old_ok"]).exists()
    assert not (res / f"{ids['old_ok']}.zip").exists()
    assert jobs[ids["old_ok"]]["status"] == "completed"
    # Recent completed and failed-within-12-h jobs untouched (same calendar day).
    assert (res / ids["new_ok"] / "out.tif").exists()
    assert (res / ids["new_bad"] / "out.tif").exists()
    # Failed past 12 h: results, row and its (unshared) upload removed.
    assert not (res / ids["old_bad"]).exists()
    assert ids["old_bad"] not in jobs
    uploads = settings.uploads_dir
    assert not (uploads / f"{ids['up_old_bad']}.tif").exists()
    # The upload of old_ok is still needed by shared_ok (completed 1 day ago).
    assert (uploads / f"{ids['up_old_ok']}.tif").exists()


def test_abandoned_uploads_are_removed_after_the_grace_period(env) -> None:
    c, settings, ids = env
    young = upload(c)
    old = upload(c)
    with sqlite3.connect(settings.db_path) as db:
        db.execute(
            "UPDATE uploads SET created_at = ? WHERE id = ?", (ago(hours=1), young)
        )
        db.execute("UPDATE uploads SET created_at = ? WHERE id = ?", (ago(days=2), old))
    assert run_cli(settings, "--apply") == 0
    assert (settings.uploads_dir / f"{young}.tif").exists()
    assert not (settings.uploads_dir / f"{old}.tif").exists()


def test_active_jobs_are_never_touched(tmp_path: Path) -> None:
    from app import create_app
    from cleanup_jobs import cleanup
    from fastapi.testclient import TestClient
    from settings import Settings

    settings = Settings.for_data_dir(tmp_path / "data", api_token=TOKEN)
    backend = FakeBackend(hold=True)
    with TestClient(create_app(settings, backend), headers=AUTH) as c:
        job = submit_job(c, upload(c))
        wait_for(lambda: c.get(f"/api/jobs/{job}").json()["status"] == "running")
        report = cleanup(
            settings, apply=True, now=datetime.now(UTC) + timedelta(days=99)
        )
        assert (settings.results_dir / job).exists()
        assert job not in report.results_removed
        backend.release.set()


def test_cli_retention_overrides_environment(
    env, monkeypatch: pytest.MonkeyPatch
) -> None:
    """F-C-287: an explicit option wins even when it equals the default."""
    c, settings, ids = env
    monkeypatch.setenv("EEMT_FAILED_RETENTION_HOURS", "1000")
    monkeypatch.setenv("EEMT_SUCCESS_RETENTION_DAYS", "1000")
    run_cli(settings, "--apply", "--failed-retention-hours", "12")
    assert not (settings.results_dir / ids["old_bad"]).exists()
    assert (settings.results_dir / ids["old_ok"]).exists()  # env 1000 days


def test_cli_writes_nothing_outside_the_data_dir(
    env, tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """F-C-289: no log file or summary file in the working directory."""
    c, settings, ids = env
    cwd = tmp_path / "cwd"
    cwd.mkdir()
    monkeypatch.chdir(cwd)
    run_cli(settings, "--apply")
    assert list(cwd.iterdir()) == []
    assert not list(settings.data_dir.glob("cleanup_summary_*"))


def test_database_paths_are_never_used_as_file_names(env, tmp_path: Path) -> None:
    """F-C-264, F-C-272 (cleanup side): ids from the table must be hex ids."""
    c, settings, ids = env
    victim = tmp_path / "victim.tif"
    victim.write_bytes(TIFF)
    with sqlite3.connect(settings.db_path) as db:
        db.execute(
            "INSERT INTO jobs (id, workflow_type, status, created_at, completed_at, "
            "parameters, upload_id) VALUES (?, 'solar', 'failed', ?, ?, '{}', ?)",
            ("../../victim", ago(days=9), ago(days=9), str(victim)),
        )
        db.execute(
            "INSERT INTO uploads (id, original_name, size, created_at) "
            "VALUES (?, 'v', 1, ?)",
            ("../victim", ago(days=9)),
        )
    assert run_cli(settings, "--apply") == 1  # reported as errors
    assert victim.exists()


def test_a_failed_deletion_keeps_the_row_and_the_database_usable(
    env, monkeypatch: pytest.MonkeyPatch
) -> None:
    """F-C-274, F-C-301."""
    import cleanup_jobs

    c, settings, ids = env

    def boom(path, *a, **k):
        raise OSError("disk says no")

    monkeypatch.setattr(cleanup_jobs, "_rmtree", boom)
    report = cleanup_jobs.cleanup(settings, apply=True, now=NOW)
    assert report.errors
    jobs = {j["id"] for j in c.get("/api/jobs").json()}
    assert ids["old_bad"] in jobs  # row kept because its files are still there
    # The database is not left locked.
    assert c.post(
        "/api/upload-file", params={"filename": "a.tif"}, content=TIFF
    ).is_success


def test_api_cleanup_uses_the_same_function(env) -> None:
    c, settings, ids = env
    from fastapi.testclient import TestClient

    assert TestClient(c.app).post("/api/cleanup").status_code == 401
    r = c.post("/api/cleanup")
    assert r.status_code == 200
    body = r.json()
    assert body["dry_run"] is True
    assert (settings.results_dir / ids["old_bad"]).exists()
    recent = (datetime.now(UTC) - timedelta(hours=1)).isoformat(timespec="seconds")
    with sqlite3.connect(settings.db_path) as db:
        db.execute(
            "UPDATE jobs SET completed_at = ? WHERE id = ?", (recent, ids["new_bad"])
        )
    r = c.post("/api/cleanup", params={"dry_run": "false", "failed_retention_hours": 0})
    assert r.json()["dry_run"] is False
    assert not (settings.results_dir / ids["new_bad"]).exists()


def test_cron_installer_is_gone() -> None:
    """F-C-290..293, F-C-304, F-C-305: the cron/systemd installer is removed."""
    assert not (REPO / "web-interface" / "setup_cleanup_cron.sh").exists()


def test_cli_does_not_follow_symlinked_results(env, tmp_path: Path) -> None:
    c, settings, ids = env
    outside = tmp_path / "keep"
    outside.mkdir()
    (outside / "precious").write_text("x")
    target = settings.results_dir / ids["old_bad"]
    for p in sorted(target.rglob("*"), reverse=True):
        p.unlink()
    target.rmdir()
    os.symlink(outside, target)
    run_cli(settings, "--apply")
    assert (outside / "precious").exists()


class StuckStop(FakeBackend):
    """Holds its job; ``cancel`` raises (the stop fails) until ``works`` is set."""

    def __init__(self) -> None:
        super().__init__(hold=True)
        import threading

        self.works = threading.Event()

    def cancel(self, job_id: str) -> bool:
        from containers.workflow_manager import BackendError

        if not self.works.is_set():
            raise BackendError("stop failed")
        return super().cancel(job_id)


def test_cleanup_skips_a_cancelled_job_whose_container_still_runs(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """F-C-553: cancel failed to stop the container; DELETE refuses the job with
    409, and the clean-up (API and CLI) must not remove it either."""
    import app as app_module
    from app import create_app
    from fastapi.testclient import TestClient
    from settings import Settings

    monkeypatch.setattr(app_module, "CANCEL_RETRY_SECONDS", (60.0, 60.0))
    settings = Settings.for_data_dir(tmp_path / "data", api_token=TOKEN)
    backend = StuckStop()
    with TestClient(create_app(settings, backend), headers=AUTH) as c:
        up = upload(c)
        job = submit_job(c, up)
        wait_for(lambda: job in backend.running)
        assert c.post(f"/api/jobs/{job}/cancel").status_code == 502
        assert c.delete(f"/api/jobs/{job}").status_code == 409
        r = c.post(
            "/api/cleanup",
            params={"dry_run": "false", "failed_retention_hours": 0},
        )
        assert r.status_code == 200
        body = r.json()
        assert job not in body["results_removed"] + body["jobs_deleted"]
        assert up not in body["uploads_deleted"]
        later = datetime.now(UTC) + timedelta(days=30)
        cli = cleanup_main_at(settings, later, "--apply")
        assert cli == 0
        assert (settings.results_dir / job).exists()
        assert (settings.uploads_dir / f"{up}.tif").exists()
        assert c.post(f"/api/jobs/{job}/cancel").status_code == 502  # still there
        backend.works.set()
        assert c.post(f"/api/jobs/{job}/cancel").status_code == 200
        wait_for(lambda: job in backend.removed)
        wait_for(lambda: not c.app.state.tasks)
        r = c.post(
            "/api/cleanup",
            params={"dry_run": "false", "failed_retention_hours": 0},
        )
        assert job in r.json()["jobs_deleted"]
        assert not (settings.results_dir / job).exists()


def cleanup_main_at(settings, now: datetime, *args: str) -> int:
    from cleanup_jobs import main

    return main(["--data-dir", str(settings.data_dir), *args], now=now)


def test_cli_skips_rows_whose_container_was_never_confirmed_gone(
    tmp_path: Path,
) -> None:
    """F-C-553, F-C-554: a job failed by a restart whose container could not be
    listed or stopped stays until the app confirms the container is gone."""
    from app import create_app
    from containers.workflow_manager import BackendError
    from settings import Settings
    from store import JobStore

    settings = Settings.for_data_dir(tmp_path / "data", api_token=TOKEN)
    settings.data_dir.mkdir(parents=True)
    store = JobStore(settings.db_path)
    store.init()
    job = store.create_job("solar", {}, upload_id=None, dem_name="x.tif")
    store.mark_running(job)
    (settings.results_dir / job).mkdir(parents=True)

    class Down(FakeBackend):
        def list_jobs(self):
            raise BackendError("API unreachable")

    create_app(settings, Down())  # fails the row; cannot confirm the container
    assert store.get(job)["status"] == "failed"
    later = datetime.now(UTC) + timedelta(days=30)
    assert cleanup_main_at(settings, later, "--apply") == 0
    assert store.get(job) is not None
    assert (settings.results_dir / job).exists()


def test_cli_on_a_database_the_new_app_has_not_opened(tmp_path: Path) -> None:
    """The cleanup CLI runs before the upgraded app has started once: it
    migrates the database itself (no 'no such column: container_gone'), and
    the rows whose container may still run are kept (F-C-553, F-C-554)."""
    from settings import Settings
    from store import JobStore

    settings = Settings.for_data_dir(tmp_path / "data", api_token=TOKEN)
    settings.data_dir.mkdir(parents=True)
    old = ago(days=30)
    ids = {"failed": "a" * 32, "completed": "b" * 32}
    with sqlite3.connect(settings.db_path) as db:
        db.execute(
            "CREATE TABLE jobs (id TEXT PRIMARY KEY, workflow_type TEXT NOT NULL, "
            "status TEXT NOT NULL, created_at TEXT NOT NULL, started_at TEXT, "
            "completed_at TEXT, parameters TEXT NOT NULL, upload_id TEXT, "
            "dem_name TEXT, error_message TEXT, exit_code INTEGER, "
            "progress INTEGER NOT NULL DEFAULT 0)"
        )
        db.execute(
            "CREATE TABLE uploads (id TEXT PRIMARY KEY, original_name TEXT NOT "
            "NULL, size INTEGER NOT NULL, created_at TEXT NOT NULL)"
        )
        for status, job in ids.items():
            db.execute(
                "INSERT INTO jobs (id, workflow_type, status, created_at, "
                "completed_at, parameters) VALUES (?, 'solar', ?, ?, ?, '{}')",
                (job, status, old, old),
            )
    db.close()
    for job in ids.values():
        (settings.results_dir / job).mkdir(parents=True)
    assert run_cli(settings, "--apply") == 0
    store = JobStore(settings.db_path)
    # The failed row's container is not known to be gone: kept.
    assert store.get(ids["failed"])["container_gone"] == 0
    assert (settings.results_dir / ids["failed"]).is_dir()
    # The completed row's results are past retention: removed.
    assert not (settings.results_dir / ids["completed"]).exists()
