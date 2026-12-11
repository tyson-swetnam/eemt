# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""The web app against a fake execution backend: settings, job lifecycle, status
from the exit code, progress events, uploads by id, results, logs, delete."""

from __future__ import annotations

import io
import json
import os
import subprocess
import sys
import zipfile
from pathlib import Path

import pytest
from fakes import FakeBackend, write_stub_docker
from web_helpers import AUTH, TIFF, TOKEN, WEB, upload, wait_for
from web_helpers import submit as submit_job

pytestmark = pytest.mark.web


def make_client(tmp_path: Path, backend: FakeBackend):
    from app import create_app
    from fastapi.testclient import TestClient
    from settings import Settings

    settings = Settings.for_data_dir(tmp_path / "data", api_token=TOKEN)
    return TestClient(create_app(settings, backend), headers=AUTH)


def status_of(client, job_id: str) -> dict:
    r = client.get(f"/api/jobs/{job_id}")
    assert r.status_code == 200
    return r.json()


def wait_status(client, job_id: str, *wanted: str) -> dict:
    wait_for(lambda: status_of(client, job_id)["status"] in wanted)
    return status_of(client, job_id)


# --- settings and import ------------------------------------------------------------


def test_pages_render(client) -> None:
    """F-A-025: both TemplateResponse calls work on the locked Starlette."""
    for path in ("/", "/monitor"):
        r = client.get(path)
        assert r.status_code == 200, path
        assert "<html" in r.text


def test_db_path_is_configurable_and_never_tmp(tmp_path: Path) -> None:
    """F-C-271, F-C-272: one data dir, DB path from EEMT_DB_PATH, not /tmp/jobs.db."""
    from settings import Settings

    env = {"EEMT_DATA_DIR": str(tmp_path / "d")}
    s = Settings.from_env(env)
    assert s.db_path == tmp_path / "d" / "jobs.db"
    assert s.uploads_dir == tmp_path / "d" / "uploads"
    s2 = Settings.from_env({**env, "EEMT_DB_PATH": str(tmp_path / "x" / "j.db")})
    assert s2.db_path == tmp_path / "x" / "j.db"
    assert Settings.from_env({"HOME": str(tmp_path)}).db_path != Path("/tmp/jobs.db")


def test_app_writes_its_database_where_settings_say(tmp_path: Path) -> None:
    from app import create_app
    from settings import Settings

    s = Settings.for_data_dir(tmp_path / "data", db_path=tmp_path / "db" / "jobs.db")
    create_app(s, FakeBackend())
    assert (tmp_path / "db" / "jobs.db").is_file()
    assert not (tmp_path / "data" / "jobs.db").exists()


def test_import_has_no_side_effects(tmp_path: Path) -> None:
    """F-C-303: importing app.py creates nothing and runs no docker command."""
    stub = write_stub_docker(tmp_path / "stub")
    work = tmp_path / "cwd"
    work.mkdir()
    env = {
        **os.environ,
        "PATH": f"{stub / 'bin'}:{os.environ['PATH']}",
        "STUB_DOCKER_DIR": str(stub),
        "HOME": str(work),
        "PYTHONPATH": str(WEB),
        "PYTHONDONTWRITEBYTECODE": "1",
    }
    subprocess.run(
        [sys.executable, "-c", "import app"], cwd=work, env=env, check=True, timeout=60
    )
    assert not (stub / "calls.jsonl").exists()
    assert list(work.iterdir()) == []


# --- job lifecycle ----------------------------------------------------------------


def test_job_runs_to_completed(tmp_path: Path) -> None:
    backend = FakeBackend(["hello"], exit_code=0)
    with make_client(tmp_path, backend) as c:
        job = wait_status(c, submit_job(c, upload(c)), "completed")
    assert job["progress"] == 100
    assert job["exit_code"] == 0
    assert backend.removed == [job["id"]]
    spec = backend.submitted[0]
    assert spec.dem_path.parent == tmp_path / "data" / "uploads"
    assert spec.output_dir == tmp_path / "data" / "results" / job["id"]


@pytest.mark.parametrize(
    ("lines", "code", "wanted"),
    [
        (["ERROR: something failed", "warning: error in tile 3"], 0, "completed"),
        (["Workflow completed successfully", "COMPLETED: done"], 2, "failed"),
        ([], 137, "failed"),
    ],
)
def test_status_comes_from_the_exit_code_only(
    tmp_path: Path, lines: list[str], code: int, wanted: str
) -> None:
    """F-C-307, F-C-309 (web side), F-C-285: no substring is interpreted."""
    with make_client(tmp_path, FakeBackend(lines, exit_code=code)) as c:
        job = wait_status(c, submit_job(c, upload(c)), "completed", "failed")
    assert job["status"] == wanted
    assert job["exit_code"] == code
    if wanted == "failed":
        assert str(code) in job["error_message"]


def test_progress_only_from_progress_events(tmp_path: Path) -> None:
    """F-C-323: free-text 'task n/m' lines are ignored; ::eemt-progress:: counts."""
    lines = [
        "Starting task 45/365",
        "task 3/0",
        '::eemt-progress:: {"stage": "rsun", "done": 5, "total": 10}',
        "::eemt-progress:: not json",
        '::eemt-progress:: {"stage": "rsun", "done": 9, "total": 0}',
    ]
    backend = FakeBackend(lines, hold=True)
    with make_client(tmp_path, backend) as c:
        job_id = submit_job(c, upload(c))
        wait_for(lambda: status_of(c, job_id)["progress"] == 50)
        assert status_of(c, job_id)["status"] == "running"
        backend.release.set()
        wait_status(c, job_id, "completed")


def test_progress_reaches_100_only_with_exit_status_0(tmp_path: Path) -> None:
    """Every task done is still 99 % while the workflow runs: only exit status 0
    completes a job, so the bar can never show 100 % for a job that then fails."""
    from app import parse_progress

    assert parse_progress('::eemt-progress:: {"done": 365, "total": 365}') == 99
    assert parse_progress('::eemt-progress:: {"done": 1, "total": 2}') == 50
    lines = ['::eemt-progress:: {"stage": "monthly", "done": 12, "total": 12}']
    for code, final, progress in ((0, "completed", 100), (2, "failed", 99)):
        backend = FakeBackend(lines, exit_code=code, hold=True)
        with make_client(tmp_path / str(code), backend) as c:
            job_id = submit_job(c, upload(c))
            wait_for(lambda c=c, j=job_id: status_of(c, j)["progress"] == 99)
            assert status_of(c, job_id)["status"] == "running"
            backend.release.set()
            job = wait_status(c, job_id, final)
        assert job["progress"] == progress


def test_backend_unavailable_fails_the_job(tmp_path: Path) -> None:
    """F-C-320, F-C-322: no mock run, no fake .tif outputs, job fails."""
    backend = FakeBackend(fail_submit="docker CLI not found (docker)")
    with make_client(tmp_path, backend) as c:
        job = wait_status(c, submit_job(c, upload(c)), "failed")
        assert "docker CLI not found" in job["error_message"]
        results = tmp_path / "data" / "results" / job["id"]
        assert not list(results.rglob("*.tif"))


def test_unknown_workflow_type_is_rejected(client) -> None:
    """F-C-279 (workflow type part)."""
    r = client.post(
        "/api/submit-job", data={"workflow_type": "bogus", "upload_id": upload(client)}
    )
    assert r.status_code == 422
    assert client.get("/api/jobs").json() == []


# --- uploads by id (path traversal) ---------------------------------------------------


@pytest.mark.parametrize(
    "bad",
    ["../outside/keep.tif", "/etc/hostname", "OUTSIDE", "0" * 31, "g" * 32, "A" * 32],
)
def test_submit_takes_only_upload_ids(client, tmp_path: Path, bad: str) -> None:
    """F-C-264, F-C-312: no client path reaches the file system."""
    outside = tmp_path / "outside"
    outside.mkdir()
    keep = outside / "keep.tif"
    keep.write_bytes(TIFF)
    value = str(keep) if bad == "OUTSIDE" else bad
    r = client.post(
        "/api/submit-job", data={"workflow_type": "solar", "upload_id": value}
    )
    assert r.status_code == 400
    assert client.get("/api/jobs").json() == []
    assert keep.exists()


@pytest.mark.parametrize(
    ("name", "shown"),
    [
        ("../../evil.tif", "evil.tif"),
        ("/abs/evil.tif", "evil.tif"),
        ("a/b.tif", "b.tif"),
        # Markup is kept as text; the pages escape it (test_frontend*.py).
        ("<img src=x onerror=1>.tif", "<img src=x onerror=1>.tif"),
    ],
)
def test_upload_name_is_display_only(client, settings, name: str, shown: str) -> None:
    """F-C-264, F-C-277: the stored file is <32 hex>.tif inside uploads/; the
    display name keeps only the last path component (test_upload_names.py)."""
    upload_id = upload(client, name=name)
    assert len(upload_id) == 32 and int(upload_id, 16) >= 0
    files = sorted(p.name for p in settings.uploads_dir.iterdir())
    assert files == [f"{upload_id}.tif"]
    assert not (settings.data_dir.parent / "evil.tif").exists()
    job_id = submit_job(client, upload_id)
    assert status_of(client, job_id)["dem_name"] == shown


def test_job_paths_validate_the_id(client) -> None:
    for path in (
        "/api/jobs/..%2F..%2Fetc",
        "/api/jobs/xyz/logs",
        "/api/jobs/1/results",
    ):
        assert client.get(path).status_code == 404
    assert client.delete("/api/jobs/" + "z" * 32).status_code == 404


# --- listing, logs, results, delete -------------------------------------------------


def test_list_has_timestamps_and_errors_in_utc(tmp_path: Path) -> None:
    """F-C-282, F-C-281: started_at/completed_at/error_message listed, UTC offsets."""
    with make_client(tmp_path, FakeBackend(exit_code=3)) as c:
        job_id = submit_job(c, upload(c))
        wait_status(c, job_id, "failed")
        (row,) = c.get("/api/jobs").json()
    for key in ("created_at", "started_at", "completed_at"):
        assert row[key].endswith("+00:00"), key
    assert "3" in row["error_message"]


def test_logs_are_plain_text_from_the_job_log(tmp_path: Path) -> None:
    """F-C-283, F-C-347: the log the app wrote, as text/plain, last N lines."""
    lines = [f"line {i}" for i in range(30)]
    with make_client(tmp_path, FakeBackend(lines)) as c:
        job_id = submit_job(c, upload(c))
        wait_status(c, job_id, "completed")
        r = c.get(f"/api/jobs/{job_id}/logs", params={"tail": 5})
    assert r.status_code == 200
    assert r.headers["content-type"].startswith("text/plain")
    assert r.text.splitlines() == [f"line {i}" for i in range(25, 30)]


def test_results_zip(tmp_path: Path) -> None:
    """F-C-280: the archive is built off the event loop, atomically, once."""
    backend = FakeBackend()
    with make_client(tmp_path, backend) as c:
        job_id = submit_job(c, upload(c))
        wait_status(c, job_id, "completed")
        out = tmp_path / "data" / "results" / job_id
        (out / "global").mkdir()
        (out / "global" / "a.tif").write_bytes(b"x" * 10)
        r1 = c.get(f"/api/jobs/{job_id}/results")
        z = tmp_path / "data" / "results" / f"{job_id}.zip"
        mtime = z.stat().st_mtime_ns
        r2 = c.get(f"/api/jobs/{job_id}/results")
    assert r1.status_code == r2.status_code == 200
    names = zipfile.ZipFile(io.BytesIO(r1.content)).namelist()
    assert "global/a.tif" in names
    assert z.stat().st_mtime_ns == mtime
    assert not [p for p in z.parent.iterdir() if p.name.endswith(".tmp")]


def test_results_need_a_completed_job(tmp_path: Path) -> None:
    with make_client(tmp_path, FakeBackend(exit_code=1)) as c:
        job_id = submit_job(c, upload(c))
        wait_status(c, job_id, "failed")
        assert c.get(f"/api/jobs/{job_id}/results").status_code == 409


def test_delete_removes_results_zip_and_unreferenced_upload(tmp_path: Path) -> None:
    """F-C-274, F-C-275, F-C-276: files first, then the row; nothing left behind."""
    with make_client(tmp_path, FakeBackend()) as c:
        up = upload(c)
        first = submit_job(c, up)
        second = submit_job(c, up)
        for j in (first, second):
            wait_status(c, j, "completed")
        c.get(f"/api/jobs/{first}/results")
        data = tmp_path / "data"
        assert c.delete(f"/api/jobs/{first}").status_code == 200
        assert not (data / "results" / first).exists()
        assert not (data / "results" / f"{first}.zip").exists()
        assert (data / "uploads" / f"{up}.tif").exists()  # still used by `second`
        assert c.delete(f"/api/jobs/{second}").status_code == 200
        assert not (data / "uploads" / f"{up}.tif").exists()
        assert c.get("/api/jobs").json() == []


def test_delete_refuses_an_active_job(tmp_path: Path) -> None:
    backend = FakeBackend(hold=True)
    with make_client(tmp_path, backend) as c:
        job_id = submit_job(c, upload(c))
        wait_status(c, job_id, "running")
        assert c.delete(f"/api/jobs/{job_id}").status_code == 409
        backend.release.set()
        wait_status(c, job_id, "completed")


# --- health and system status -------------------------------------------------------


def test_health_fails_when_data_dir_is_not_writable(tmp_path: Path) -> None:
    """F-C-302: /health checks it can write, not only that paths exist."""
    if os.geteuid() == 0:
        pytest.skip("root ignores directory permissions")
    with make_client(tmp_path, FakeBackend()) as c:
        assert c.get("/health").status_code == 200
        uploads = tmp_path / "data" / "uploads"
        uploads.chmod(0o555)
        try:
            assert c.get("/health").status_code == 503
        finally:
            uploads.chmod(0o755)


def test_system_status_is_evaluated_on_each_request(tmp_path: Path) -> None:
    """F-C-325, F-C-354 (server side), F-C-345: live backend state, server CPUs."""
    backend = FakeBackend(available=False)
    with make_client(tmp_path, backend) as c:
        first = c.get("/api/system/status").json()
        backend.available = True
        second = c.get("/api/system/status").json()
    assert (first["ready"], second["ready"]) == (False, True)
    assert second["image_name"] == "eemt:test"
    assert second["server_cpus"] == os.cpu_count()
    assert json.dumps(second)  # serialisable


def test_blocking_backend_calls_do_not_stall_the_server(tmp_path: Path) -> None:
    """F-C-327: Docker CLI calls run in a worker thread, not on the event loop."""
    import asyncio
    import time

    import httpx
    from app import create_app
    from settings import Settings

    class SlowBackend(FakeBackend):
        def status(self):
            time.sleep(1.0)
            return super().status()

    app = create_app(Settings.for_data_dir(tmp_path / "data"), SlowBackend())

    async def scenario() -> tuple[int, float]:
        transport = httpx.ASGITransport(app=app)
        async with httpx.AsyncClient(transport=transport, base_url="http://t") as c:
            slow = asyncio.create_task(c.get("/api/system/status"))
            await asyncio.sleep(0.1)
            t0 = time.monotonic()
            r = await c.get("/health")
            elapsed = time.monotonic() - t0
            await slow
        return r.status_code, elapsed

    code, elapsed = asyncio.run(scenario())
    assert code == 200
    assert elapsed < 0.5


def test_health_does_not_queue_behind_the_default_executor(tmp_path: Path) -> None:
    """F-C-549: the liveness probe's /health runs on its own thread, so a busy
    default executor (slow backend calls, uploads, ...) cannot make the kubelet
    restart the web pod."""
    import asyncio
    import time
    from concurrent.futures import ThreadPoolExecutor

    import httpx
    from app import create_app
    from settings import Settings

    class SlowBackend(FakeBackend):
        def status(self):
            time.sleep(2.0)
            return super().status()

    app = create_app(Settings.for_data_dir(tmp_path / "data"), SlowBackend())

    async def scenario() -> tuple[int, float]:
        asyncio.get_running_loop().set_default_executor(ThreadPoolExecutor(1))
        transport = httpx.ASGITransport(app=app)
        async with httpx.AsyncClient(transport=transport, base_url="http://t") as c:
            busy = [asyncio.create_task(c.get("/api/system/status")) for _ in range(2)]
            await asyncio.sleep(0.1)
            t0 = time.monotonic()
            r = await c.get("/health")
            elapsed = time.monotonic() - t0
            await asyncio.gather(*busy)
        return r.status_code, elapsed

    code, elapsed = asyncio.run(scenario())
    assert code == 200
    # Queued behind the two status calls it would take at least 2 s.
    assert elapsed < 1.0, f"/health took {elapsed:.2f} s"


def test_dead_cache_routes_are_gone(client) -> None:
    """F-C-284: NoCacheStaticFiles and the duplicate /app.js, /style.css routes."""
    assert "NoCacheStaticFiles" not in (WEB / "app.py").read_text()
    for path in ("/app.js", "/style.css"):
        assert client.get(path).status_code == 404
    assert client.get("/static/app.js").status_code == 200
