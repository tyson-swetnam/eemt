# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""Results ZIP builds: one per job at a time, a bounded number at once, on threads
of their own (F-C-550, F-C-549), and never left behind by a delete (F-C-555).

GET /api/jobs/{id}/results needs no token, so these limits are what stands between
an anonymous caller and the data volume and CPUs of the web server.
"""

from __future__ import annotations

import asyncio
import io
import threading
import time
import zipfile
from pathlib import Path

import pytest
from fakes import FakeBackend
from web_helpers import AUTH, TOKEN, upload, wait_for
from web_helpers import submit as submit_job

# httpx is in the web lock, not in the workflow image, whose in-image step
# (containers.yml: pytest -m grass tests) collects this file too.
httpx = pytest.importorskip("httpx")

pytestmark = pytest.mark.web


class Builds:
    """Wraps app._dir_zip: counts builds, tracks the peak number at once, and
    holds each build until ``gate`` is set."""

    def __init__(self, real) -> None:
        self.real = real
        self.calls = 0
        self.running = 0
        self.peak = 0
        self.lock = threading.Lock()
        self.gate = threading.Event()
        self.started = threading.Event()

    def __call__(self, src: Path, dest: Path) -> None:
        with self.lock:
            self.calls += 1
            self.running += 1
            self.peak = max(self.peak, self.running)
        self.started.set()
        try:
            self.gate.wait(10)
            self.real(src, dest)
        finally:
            with self.lock:
                self.running -= 1


def completed_jobs(tmp_path: Path, n: int):
    """An app with ``n`` completed jobs, each with one output file."""
    from app import create_app
    from fastapi.testclient import TestClient
    from settings import Settings

    settings = Settings.for_data_dir(tmp_path / "data", api_token=TOKEN)
    app = create_app(settings, FakeBackend())
    with TestClient(app, headers=AUTH) as c:
        up = upload(c)
        jobs = [submit_job(c, up) for _ in range(n)]
        for j in jobs:
            wait_for(
                lambda j=j: c.get(f"/api/jobs/{j}").json()["status"] == "completed"
            )
    for j in jobs:
        (settings.results_dir / j / "out.tif").write_bytes(b"x" * 1000)
    return app, settings, jobs


def client(app) -> httpx.AsyncClient:
    transport = httpx.ASGITransport(app=app)
    return httpx.AsyncClient(
        transport=transport, base_url="http://t", headers=AUTH, timeout=20
    )


def test_concurrent_downloads_build_one_zip(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """F-C-550: 8 anonymous requests for the same job start one build."""
    import app as app_module

    builds = Builds(app_module._dir_zip)
    monkeypatch.setattr(app_module, "_dir_zip", builds)
    app, settings, (job,) = completed_jobs(tmp_path, 1)

    async def scenario() -> list[httpx.Response]:
        async with client(app) as c:
            gets = [
                asyncio.create_task(c.get(f"/api/jobs/{job}/results")) for _ in range(8)
            ]
            await asyncio.to_thread(builds.started.wait, 5)
            await asyncio.sleep(0.2)  # every request is waiting now
            builds.gate.set()
            return await asyncio.gather(*gets)

    responses = asyncio.run(scenario())
    assert [r.status_code for r in responses] == [200] * 8
    assert builds.calls == 1
    for r in responses:
        names = zipfile.ZipFile(io.BytesIO(r.content)).namelist()
        assert sorted(names) == ["eemt-job.log", "out.tif"]
    left = sorted(p.name for p in settings.results_dir.iterdir() if p.is_file())
    assert left == [f"{job}.zip"]


def test_builds_are_bounded_and_off_the_default_executor(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """F-C-550, F-C-549: downloads of many jobs run at most ZIP_WORKERS builds at
    once, on their own threads: with a one-thread default executor, other
    requests that need it (here the log of a job) still answer at once."""
    from concurrent.futures import ThreadPoolExecutor

    import app as app_module

    builds = Builds(app_module._dir_zip)
    monkeypatch.setattr(app_module, "_dir_zip", builds)
    n = app_module.ZIP_WORKERS + 3
    app, settings, jobs = completed_jobs(tmp_path, n)

    async def scenario() -> tuple[list[int], float]:
        asyncio.get_running_loop().set_default_executor(ThreadPoolExecutor(1))
        async with client(app) as c:
            gets = [asyncio.create_task(c.get(f"/api/jobs/{j}/results")) for j in jobs]
            await asyncio.to_thread(builds.started.wait, 5)
            await asyncio.sleep(0.3)
            t0 = time.monotonic()
            r = await c.get(f"/api/jobs/{jobs[0]}/logs")
            elapsed = time.monotonic() - t0
            assert r.status_code == 200
            builds.gate.set()
            codes = [r.status_code for r in await asyncio.gather(*gets)]
        return codes, elapsed

    codes, elapsed = asyncio.run(scenario())
    assert codes == [200] * n
    assert builds.calls == n
    assert builds.peak == app_module.ZIP_WORKERS
    # Behind the held builds it would wait for them (seconds at least).
    assert elapsed < 2.0, f"logs took {elapsed:.2f} s during the builds"


def test_delete_during_a_build_leaves_no_zip(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """F-C-555: a DELETE while the job's ZIP is being built waits for the build
    and then removes the archive with everything else; the download that started
    the build gets 404, and nothing of the job is left in results/."""
    import app as app_module

    builds = Builds(app_module._dir_zip)
    monkeypatch.setattr(app_module, "_dir_zip", builds)
    app, settings, (job,) = completed_jobs(tmp_path, 1)

    async def scenario() -> tuple[int, int, int]:
        async with client(app) as c:
            get = asyncio.create_task(c.get(f"/api/jobs/{job}/results"))
            await asyncio.to_thread(builds.started.wait, 5)
            delete = asyncio.create_task(c.delete(f"/api/jobs/{job}"))
            await asyncio.sleep(0.2)
            assert not delete.done(), "DELETE did not wait for the build"
            # A new download while the job is being deleted is refused.
            again = (await c.get(f"/api/jobs/{job}/results")).status_code
            builds.gate.set()
            return (await delete).status_code, (await get).status_code, again

    deleted, downloaded, again = asyncio.run(scenario())
    assert deleted == 200
    assert downloaded == 404
    assert again == 404
    assert builds.calls == 1
    assert list(settings.results_dir.iterdir()) == []


def test_cleanup_removes_results_without_a_job_row(tmp_path: Path) -> None:
    """F-C-555: archives and result directories whose job row is gone (left by
    an earlier version, or a crash) are removed by the retention clean-up; a
    young temporary ZIP (a build in progress) is kept, an old one removed."""
    import os

    from cleanup_jobs import cleanup

    app, settings, (job,) = completed_jobs(tmp_path, 1)
    res = settings.results_dir
    orphan = "c" * 32
    (res / orphan).mkdir()
    (res / orphan / "out.tif").write_bytes(b"x")
    (res / f"{orphan}.zip").write_bytes(b"zip")
    old_tmp = res / f".{orphan}.zip.abc123.tmp"
    old_tmp.write_bytes(b"t")
    young_tmp = res / f".{job}.zip.def456.tmp"
    young_tmp.write_bytes(b"t")
    stranger = res / "notes.txt"  # not ours: never touched
    stranger.write_text("x")
    two_days_ago = time.time() - 2 * 86400
    for p in (res / orphan, res / f"{orphan}.zip", old_tmp, stranger):
        os.utime(p, (two_days_ago, two_days_ago))

    dry = cleanup(settings, apply=False)
    assert sorted(dry.orphans_removed) == sorted(
        [orphan, f"{orphan}.zip", old_tmp.name]
    )
    assert (res / orphan).exists()
    report = cleanup(settings, apply=True)
    assert sorted(report.orphans_removed) == sorted(dry.orphans_removed)
    assert not (res / orphan).exists()
    assert not (res / f"{orphan}.zip").exists()
    assert not old_tmp.exists()
    assert young_tmp.exists() and stranger.exists()
    assert (res / job / "out.tif").exists()  # its row exists and is recent
