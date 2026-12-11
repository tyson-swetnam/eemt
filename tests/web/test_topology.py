# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""Distributed execution is native Makeflow Work Queue (wave 2), not the removed
master/worker launchers (F-C-311, F-C-314..317, F-C-319, F-C-330..335, F-A-019)."""

from __future__ import annotations

import pytest
from conftest import REPO, WEB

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
