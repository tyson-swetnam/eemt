# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""docker-compose.yml topology (F-A-019, F-A-028, F-A-029, F-C-310)."""

from __future__ import annotations

import shutil
import subprocess
from pathlib import Path

import pytest
from web_helpers import REPO

# PyYAML is in the dev lock, not in the workflow image, whose in-image step
# (containers.yml: pytest -m grass tests) collects this file too.
yaml = pytest.importorskip("yaml")

pytestmark = pytest.mark.web

COMPOSE = REPO / "docker-compose.yml"


@pytest.fixture(scope="module")
def compose() -> dict:
    return yaml.safe_load(COMPOSE.read_text())


def test_only_services_that_can_run(compose) -> None:
    """F-A-019, F-A-029: no stub master/worker, no cleanup loop on another DB.

    The Work Queue manager and worker exist only under the "distributed" profile and
    legitimately use port 9123; the default and docs services never do."""
    assert set(compose["services"]) == {
        "eemt-web",
        "eemt-docs",
        "eemt-wq-manager",
        "eemt-wq-worker",
    }
    assert "version" not in compose
    for wq in ("eemt-wq-manager", "eemt-wq-worker"):
        assert compose["services"][wq]["profiles"] == ["distributed"], wq
    services = yaml.safe_dump(compose["services"])
    plain = yaml.safe_dump(
        {k: compose["services"][k] for k in ("eemt-web", "eemt-docs")}
    )
    for gone in ("start-master", "start-worker", "cleanup_jobs", "jobs.db"):
        assert gone not in services, gone
    assert "9123" not in plain
    assert "EEMT_HOST_DATA_DIR" not in services
    assert compose["services"]["eemt-docs"]["profiles"] == ["docs"]


def test_web_is_published_on_loopback_only(compose) -> None:
    for service in compose["services"].values():
        for port in service.get("ports", []):
            assert str(port).startswith("127.0.0.1:"), port


def test_data_dir_is_mounted_at_the_same_absolute_path(compose) -> None:
    """F-C-310: paths the app hands to `docker run --mount` exist on the host."""
    web = compose["services"]["eemt-web"]
    (data,) = [
        v
        for v in web["volumes"]
        if isinstance(v, dict) and "EEMT_DATA_DIR" in v["source"]
    ]
    assert data["source"] == data["target"]
    assert data["source"].startswith("${EEMT_DATA_DIR:?")
    assert web["environment"]["EEMT_DATA_DIR"].startswith("${EEMT_DATA_DIR:?")


def test_workflow_image_and_users_come_from_env(compose) -> None:
    """F-A-039 / F-A-028 (compose part): EEMT_WORKFLOW_IMAGE reaches the app."""
    web = compose["services"]["eemt-web"]
    env = web["environment"]
    assert env["EEMT_WORKFLOW_IMAGE"].startswith(
        "${EEMT_WORKFLOW_IMAGE:-eemt:${EEMT_VERSION"
    )
    assert web["user"] == "${EEMT_UID:-1000}:${EEMT_GID:-1000}"
    assert env["EEMT_CONTAINER_USER"] == web["user"]
    assert "ubuntu24.04" not in COMPOSE.read_text()


def test_env_example_documents_the_variables() -> None:
    text = (REPO / ".env.example").read_text()
    for var in (
        "EEMT_DATA_DIR=",
        "EEMT_UID=",
        "EEMT_GID=",
        "EEMT_DOCKER_GID=",
        "EEMT_VERSION=",
    ):
        assert var in text
    assert "\nEEMT_API_TOKEN=" not in text  # only a commented placeholder


@pytest.mark.skipif(
    shutil.which("docker-compose") is None and shutil.which("docker") is None,
    reason="no docker compose CLI",
)
def test_compose_config_resolves(tmp_path: Path) -> None:
    cli = (
        ["docker-compose"] if shutil.which("docker-compose") else ["docker", "compose"]
    )
    (tmp_path / "docker-compose.yml").write_text(COMPOSE.read_text())
    (tmp_path / ".env").write_text(
        f"EEMT_DATA_DIR={tmp_path}/data\nEEMT_VERSION=9.9.9\n"
    )
    out = subprocess.run(
        [*cli, "--profile", "docs", "config"],
        cwd=tmp_path,
        capture_output=True,
        text=True,
        timeout=60,
    )
    if out.returncode != 0 and "is not a docker command" in out.stderr:
        pytest.skip("docker compose plugin not installed")
    assert out.returncode == 0, out.stderr
    assert "EEMT_WORKFLOW_IMAGE: eemt:9.9.9" in out.stdout
    (tmp_path / ".env").write_text("EEMT_VERSION=9.9.9\n")
    missing = subprocess.run(
        [*cli, "config"], cwd=tmp_path, capture_output=True, text=True, timeout=60
    )
    assert missing.returncode != 0
    assert "EEMT_DATA_DIR" in missing.stderr
