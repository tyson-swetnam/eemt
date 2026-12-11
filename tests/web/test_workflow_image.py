# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""The workflow image is selected by EEMT_WORKFLOW_IMAGE (F-A-039)."""

from __future__ import annotations

from pathlib import Path

import pytest
from web_helpers import REPO

pytestmark = pytest.mark.web


def test_workflow_image_from_environment(tmp_path: Path) -> None:
    from settings import Settings

    env = {"EEMT_DATA_DIR": str(tmp_path), "EEMT_WORKFLOW_IMAGE": "eemt-work/x:9.9.9"}
    assert Settings.from_env(env).workflow_image == "eemt-work/x:9.9.9"


def test_workflow_image_default_is_docker_version(tmp_path: Path) -> None:
    from settings import Settings

    version = (REPO / "docker" / "VERSION").read_text().strip()
    env = {"EEMT_DATA_DIR": str(tmp_path)}
    assert Settings.from_env(env).workflow_image == f"eemt:{version}"


def test_system_status_reports_the_configured_image(tmp_path: Path) -> None:
    from app import create_app
    from fakes import FakeBackend
    from fastapi.testclient import TestClient
    from settings import Settings

    env = {"EEMT_DATA_DIR": str(tmp_path), "EEMT_WORKFLOW_IMAGE": "eemt-work/x:9.9.9"}
    settings = Settings.from_env(env)
    with TestClient(
        create_app(settings, FakeBackend(image=settings.workflow_image))
    ) as c:
        assert c.get("/api/system/status").json()["image_name"] == "eemt-work/x:9.9.9"
