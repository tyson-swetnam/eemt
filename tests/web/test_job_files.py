# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""The job's output directory is writable by the workflow container, so nothing in
it is trusted: the unauthenticated results ZIP and log endpoints never follow a
symlink out of it, and the web process never appends the job log through one."""

from __future__ import annotations

import io
import os
import zipfile
from pathlib import Path

import pytest
from fakes import FakeBackend
from web_helpers import AUTH, TOKEN, upload, wait_for
from web_helpers import submit as submit_job

pytestmark = pytest.mark.web


def make_client(tmp_path: Path, backend: FakeBackend):
    from app import create_app
    from fastapi.testclient import TestClient
    from settings import Settings

    settings = Settings.for_data_dir(tmp_path / "data", api_token=TOKEN)
    return TestClient(create_app(settings, backend), headers=AUTH)


def done(c, job_id: str) -> None:
    wait_for(lambda: c.get(f"/api/jobs/{job_id}").json()["status"] == "completed")
    wait_for(lambda: not c.app.state.tasks)


def test_results_zip_has_regular_files_only(tmp_path: Path) -> None:
    data = tmp_path / "data"
    secret = tmp_path / "secret.txt"
    secret.write_text("do-not-ship")
    with make_client(tmp_path, FakeBackend(["line one"])) as c:
        job_id = submit_job(c, upload(c))
        done(c, job_id)
        out = data / "results" / job_id
        (out / "global").mkdir()
        (out / "global" / "a.tif").write_bytes(b"x" * 10)
        (out / "token-link").symlink_to(data / "api-token")
        (out / "db-link").symlink_to(data / "jobs.db")
        (out / "secret-link").symlink_to(secret)
        (out / "dir-link").symlink_to(tmp_path, target_is_directory=True)
        os.mkfifo(out / "fifo")
        r = c.get(f"/api/jobs/{job_id}/results")
    assert r.status_code == 200
    archive = zipfile.ZipFile(io.BytesIO(r.content))
    assert sorted(archive.namelist()) == ["eemt-job.log", "global/a.tif"]
    assert archive.read("global/a.tif") == b"x" * 10
    for name in archive.namelist():
        body = archive.read(name)
        assert TOKEN.encode() not in body and b"do-not-ship" not in body


def test_logs_endpoint_does_not_follow_a_symlink(tmp_path: Path) -> None:
    data = tmp_path / "data"
    with make_client(tmp_path, FakeBackend(["line one"])) as c:
        job_id = submit_job(c, upload(c))
        done(c, job_id)
        log = data / "results" / job_id / "eemt-job.log"
        assert c.get(f"/api/jobs/{job_id}/logs").text == "line one\n"
        log.unlink()
        log.symlink_to(data / "api-token")
        r = c.get(f"/api/jobs/{job_id}/logs")
        assert r.status_code == 200 and TOKEN not in r.text
        log.unlink()
        os.mkfifo(log)  # a FIFO must not block the endpoint
        assert c.get(f"/api/jobs/{job_id}/logs").text == ""


def test_job_log_is_never_written_through_a_planted_symlink(tmp_path: Path) -> None:
    victim = tmp_path / "victim.txt"
    victim.write_text("original\n")

    class Hostile(FakeBackend):
        """A workflow container that swaps its log for a symlink at start."""

        def submit(self, spec):
            log = spec.output_dir / "eemt-job.log"
            log.unlink(missing_ok=True)
            log.symlink_to(victim)
            super().submit(spec)

    with make_client(tmp_path, Hostile(["output line"])) as c:
        job_id = submit_job(c, upload(c))
        wait_for(lambda: c.get(f"/api/jobs/{job_id}").json()["status"] != "pending")
        wait_for(lambda: not c.app.state.tasks)
        assert c.get(f"/api/jobs/{job_id}").json()["status"] == "completed"
    assert victim.read_text() == "original\n"
