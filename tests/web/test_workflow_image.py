# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""The workflow image is selected by EEMT_WORKFLOW_IMAGE (F-A-039)."""

from __future__ import annotations

import pytest
from conftest import REPO

pytestmark = pytest.mark.web


def test_workflow_image_from_environment(monkeypatch: pytest.MonkeyPatch) -> None:
    from containers.workflow_manager import ContainerConfig

    monkeypatch.setenv("EEMT_WORKFLOW_IMAGE", "eemt-work/some-eemt:9.9.9")
    assert ContainerConfig().image == "eemt-work/some-eemt:9.9.9"


def test_workflow_image_default_is_docker_version(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from containers.workflow_manager import ContainerConfig

    monkeypatch.delenv("EEMT_WORKFLOW_IMAGE", raising=False)
    version = (REPO / "docker" / "VERSION").read_text().strip()
    assert ContainerConfig().image == f"eemt:{version}"
