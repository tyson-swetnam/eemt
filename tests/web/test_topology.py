# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""Distributed execution is native Makeflow Work Queue (wave 2), not the removed
master/worker launchers (F-C-311, F-C-314..317, F-C-319, F-C-330..335, F-A-019)."""

from __future__ import annotations

import pytest
from web_helpers import REPO, WEB

pytestmark = pytest.mark.web


def test_master_and_worker_launchers_are_gone() -> None:
    for name in ("start-master.py", "start-worker.py"):
        assert not (REPO / "scripts" / name).exists(), name


def test_workflow_manager_has_no_node_roles() -> None:
    source = (WEB / "containers" / "workflow_manager.py").read_text()
    for needle in (
        "NodeType",
        "MASTER",
        "WORKER",
        "work_queue_worker",
        "work_queue_status",
    ):
        assert needle not in source, needle


def test_web_image_does_not_ship_the_launchers() -> None:
    dockerfile = (REPO / "docker" / "web-interface" / "Dockerfile").read_text()
    assert "start-master" not in dockerfile and "start-worker" not in dockerfile
    assert "9123" not in dockerfile


def test_web_image_runs_the_app_with_one_data_directory() -> None:
    dockerfile = (REPO / "docker" / "web-interface" / "Dockerfile").read_text()
    assert 'CMD ["python", "/app/app.py"]' in dockerfile
    assert "EEMT_DATA_DIR=/app/data" in dockerfile
    assert "EEMT_HOST=0.0.0.0" in dockerfile  # compose publishes on 127.0.0.1
    for gone in ("startup.sh", "/app/uploads", "/app/temp ", "EEMT_CLEANUP_ENABLED"):
        assert gone not in dockerfile, gone
    for module in ("app.py", "cleanup_jobs.py", "settings.py", "store.py"):
        assert f"web-interface/{module}" in dockerfile


def test_legacy_startup_script_is_gone() -> None:
    """F-C-112, F-C-113, F-C-131: docker/web-interface/startup.sh (cron set-up, a
    'master' branch identical to the local one, an exit trap after exec) was no
    longer used by the image (CMD runs /app/app.py) and is removed."""
    assert not (REPO / "docker" / "web-interface" / "startup.sh").exists()
    # Only the Dockerfile and the third-party licence files it copies (F-A-034).
    assert sorted(p.name for p in (REPO / "docker" / "web-interface").iterdir()) == [
        "Dockerfile",
        "third-party",
    ]
    assert not list((REPO / "docker" / "web-interface").rglob("*.sh"))
