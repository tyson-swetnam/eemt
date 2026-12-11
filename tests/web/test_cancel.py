# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""Cancel stops the container and the job stays CANCELLED (F-C-267, F-C-308).

Also when stopping fails: the failure is reported (502), the app keeps trying to
stop the container while it still follows the job, cancel can be repeated, and the
job's files cannot be deleted until its container is gone.
"""

from __future__ import annotations

import threading
import time
from pathlib import Path

import pytest
from fakes import FakeBackend, stub_calls, write_stub_docker
from web_helpers import AUTH, TOKEN, upload, wait_for
from web_helpers import submit as submit_job

pytestmark = pytest.mark.web


def make_client(tmp_path: Path, backend: FakeBackend):
    from app import create_app
    from fastapi.testclient import TestClient
    from settings import Settings

    settings = Settings.for_data_dir(tmp_path / "data", api_token=TOKEN)
    return TestClient(create_app(settings, backend), headers=AUTH)


def status(c, job_id: str) -> dict:
    return c.get(f"/api/jobs/{job_id}").json()


def test_cancel_stops_the_container_and_sticks(tmp_path: Path) -> None:
    lines = ['::eemt-progress:: {"stage": "rsun", "done": 1, "total": 4}']
    backend = FakeBackend(lines, exit_code=0, hold=True)
    with make_client(tmp_path, backend) as c:
        job_id = submit_job(c, upload(c))
        wait_for(lambda: status(c, job_id)["progress"] == 25)
        r = c.post(f"/api/jobs/{job_id}/cancel")
        assert r.status_code == 200
        assert status(c, job_id)["status"] == "cancelled"
        assert job_id in backend.stopped
        # The container exits (143) and is removed; nothing flips the status back.
        wait_for(lambda: job_id in backend.removed)
        time.sleep(0.1)
        job = status(c, job_id)
    assert job["status"] == "cancelled"
    assert job["completed_at"]


def test_cancel_before_the_container_started(tmp_path: Path) -> None:
    gate = threading.Event()

    class SlowSubmit(FakeBackend):
        def submit(self, spec):
            gate.wait(5)
            super().submit(spec)

    backend = SlowSubmit(hold=True)
    with make_client(tmp_path, backend) as c:
        job_id = submit_job(c, upload(c))
        wait_for(lambda: status(c, job_id)["status"] == "running")
        assert c.post(f"/api/jobs/{job_id}/cancel").status_code == 200
        gate.set()
        wait_for(lambda: job_id in backend.removed)
        assert job_id in backend.stopped  # stopped as soon as it existed
        assert status(c, job_id)["status"] == "cancelled"


def test_cancel_needs_an_active_job_and_the_token(tmp_path: Path) -> None:
    from fastapi.testclient import TestClient

    backend = FakeBackend()
    with make_client(tmp_path, backend) as c:
        job_id = submit_job(c, upload(c))
        wait_for(lambda: status(c, job_id)["status"] == "completed")
        assert c.post(f"/api/jobs/{job_id}/cancel").status_code == 409
        assert c.post(f"/api/jobs/{'0' * 32}/cancel").status_code == 404
        anon = TestClient(c.app)
        assert anon.post(f"/api/jobs/{job_id}/cancel").status_code == 401


def test_docker_cancel_stops_by_full_container_name(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    from containers.workflow_manager import BackendError, DockerCliBackend

    stub = write_stub_docker(tmp_path / "stub")
    monkeypatch.setenv("STUB_DOCKER_DIR", str(stub))
    b = DockerCliBackend(
        "eemt:3.0.0", instance="i", docker=str(stub / "bin" / "docker")
    )
    job_id = "abcdef0123456789abcdef0123456789"
    assert b.cancel(job_id) is True
    assert stub_calls(stub)[-1] == ["stop", "--time", "10", f"eemt-job-{job_id}"]
    # Only "no such container" (not created yet, or already removed) is a quiet
    # False; any other failure of `docker stop` is an error the caller must see.
    (stub / "stop_rc").write_text("1")
    (stub / "stop_stderr").write_text(
        f"Error response from daemon: No such container: eemt-job-{job_id}\n"
    )
    assert b.cancel(job_id) is False
    (stub / "stop_stderr").write_text("Cannot connect to the Docker daemon\n")
    with pytest.raises(BackendError, match="docker stop failed"):
        b.cancel(job_id)


def test_job_containers_get_an_init_process(tmp_path: Path) -> None:
    """PID 1 of a bare container ignores SIGTERM, so `docker stop` would only
    kill the workflow after its timeout; --init forwards the signal."""
    from containers.workflow_manager import DockerCliBackend, JobSpec

    spec = JobSpec(
        "c" * 32, "solar", tmp_path / "u.tif", tmp_path / "o", 15.0, 1.9, 0.2, 1
    )
    args = DockerCliBackend("eemt:3.0.0", instance="i", user="1:1").run_args(spec)
    assert "--init" in args[: args.index("eemt:3.0.0")]


class FlakyStop(FakeBackend):
    """Holds its job; ``cancel`` raises until ``stop_works`` is set."""

    def __init__(self) -> None:
        super().__init__(hold=True)
        self.stop_works = threading.Event()
        self.cancel_calls = 0

    def cancel(self, job_id: str) -> bool:
        from containers.workflow_manager import BackendError

        self.cancel_calls += 1
        if not self.stop_works.is_set():
            raise BackendError("docker stop timed out")
        return super().cancel(job_id)


def test_a_failed_stop_is_reported_and_can_be_retried(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    import app

    monkeypatch.setattr(app, "CANCEL_RETRY_SECONDS", (60.0, 60.0))  # no auto retry
    backend = FlakyStop()
    with make_client(tmp_path, backend) as c:
        job_id = submit_job(c, upload(c))
        wait_for(lambda: job_id in backend.running)
        r = c.post(f"/api/jobs/{job_id}/cancel")
        assert r.status_code == 502
        assert r.json()["status"] == "cancelled"
        assert r.json()["container_stopped"] == "False"
        assert "docker stop timed out" in r.json()["detail"]
        assert status(c, job_id)["status"] == "cancelled"
        # The container still runs: its files stay, and cancel is not refused.
        assert c.delete(f"/api/jobs/{job_id}").status_code == 409
        assert c.post(f"/api/jobs/{job_id}/cancel").status_code == 502
        backend.stop_works.set()
        r = c.post(f"/api/jobs/{job_id}/cancel")
        assert r.status_code == 200 and r.json()["container_stopped"] == "True"
        wait_for(lambda: job_id in backend.removed)
        wait_for(lambda: not c.app.state.tasks)
        assert c.post(f"/api/jobs/{job_id}/cancel").status_code == 409
        assert c.delete(f"/api/jobs/{job_id}").status_code == 200
    assert job_id in backend.stopped


def test_the_app_keeps_stopping_a_cancelled_job(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    import app

    monkeypatch.setattr(app, "CANCEL_RETRY_SECONDS", (0.02, 0.05))
    backend = FlakyStop()
    with make_client(tmp_path, backend) as c:
        job_id = submit_job(c, upload(c))
        wait_for(lambda: job_id in backend.running)
        assert c.post(f"/api/jobs/{job_id}/cancel").status_code == 502
        wait_for(lambda: backend.cancel_calls >= 3)  # retried with back-off
        assert job_id not in backend.stopped
        backend.stop_works.set()
        wait_for(lambda: job_id in backend.removed)
        assert status(c, job_id)["status"] == "cancelled"
    assert job_id in backend.stopped
