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

import httpx
import pytest
from fakes import FakeBackend
from web_helpers import AUTH, TOKEN, upload, wait_for
from web_helpers import submit as submit_job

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
    assert elapsed < 0.5, f"logs took {elapsed:.2f} s during the builds"
