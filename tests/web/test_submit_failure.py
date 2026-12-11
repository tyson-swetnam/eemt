# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""A failed submit may still have created the container (F-C-553).

``docker run --detach`` can time out after the daemon created and started the
container, and a Kubernetes create can fail on the way back after the Job was
stored. The job fails, but its container is marked gone only once the backend
confirms removal; until then DELETE answers 409 and its files stay.
"""

from __future__ import annotations

import threading
from pathlib import Path

import pytest
from containers.workflow_manager import BackendError
from fakes import FakeBackend
from web_helpers import AUTH, TOKEN, upload, wait_for
from web_helpers import submit as submit_job

pytestmark = pytest.mark.web


class TimedOutSubmit(FakeBackend):
    """submit() starts the container, then reports a timeout; remove() fails
    until ``remove_works`` is set."""

    def __init__(self) -> None:
        super().__init__(hold=True)
        self.remove_works = threading.Event()
        self.remove_calls = 0

    def submit(self, spec) -> None:
        self.running.add(spec.job_id)
        raise BackendError("docker run timed out")

    def remove(self, job_id: str) -> None:
        self.remove_calls += 1
        if not self.remove_works.is_set():
            raise BackendError("docker rm failed (1): daemon busy")
        super().remove(job_id)


def make_client(tmp_path: Path, backend: FakeBackend):
    from app import create_app
    from fastapi.testclient import TestClient
    from settings import Settings

    settings = Settings.for_data_dir(tmp_path / "data", api_token=TOKEN)
    return TestClient(create_app(settings, backend), headers=AUTH)


def test_failed_submit_keeps_files_until_the_container_is_removed(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    import app

    monkeypatch.setattr(app, "CANCEL_RETRY_SECONDS", (0.02, 0.05))
    backend = TimedOutSubmit()
    with make_client(tmp_path, backend) as c:
        job_id = submit_job(c, upload(c))
        wait_for(lambda: c.get(f"/api/jobs/{job_id}").json()["status"] == "failed")
        assert "timed out" in c.get(f"/api/jobs/{job_id}").json()["error_message"]
        wait_for(lambda: backend.remove_calls >= 2)  # retried with back-off
        # The container may still run and write: its files are not deleted.
        assert c.delete(f"/api/jobs/{job_id}").status_code == 409
        backend.remove_works.set()
        wait_for(lambda: job_id in backend.removed)
        wait_for(lambda: not c.app.state.tasks)
        assert c.delete(f"/api/jobs/{job_id}").status_code == 200
    assert job_id not in backend.running


def test_failed_submit_with_nothing_created_is_deletable(tmp_path: Path) -> None:
    backend = FakeBackend(fail_submit="docker CLI not found (docker)")
    with make_client(tmp_path, backend) as c:
        job_id = submit_job(c, upload(c))
        wait_for(lambda: c.get(f"/api/jobs/{job_id}").json()["status"] == "failed")
        wait_for(lambda: not c.app.state.tasks)
        assert c.delete(f"/api/jobs/{job_id}").status_code == 200
    assert job_id in backend.removed
