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
