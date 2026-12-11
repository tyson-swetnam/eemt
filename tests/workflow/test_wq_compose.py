# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""The compose "distributed" profile: a Work Queue manager running eemt-workflow and
plain work_queue_worker processes sharing one user-created password file
(docker-compose.yml). The loopback run itself is tests/integration/test_wq_loopback.py.
"""

from __future__ import annotations

import shutil
import subprocess
from pathlib import Path

import pytest

yaml = pytest.importorskip("yaml")

pytestmark = pytest.mark.workflow

REPO = Path(__file__).resolve().parents[2]
COMPOSE = REPO / "docker-compose.yml"


@pytest.fixture(scope="module")
def compose() -> dict:
    return yaml.safe_load(COMPOSE.read_text())


def test_distributed_services(compose) -> None:
    """F-C-101, F-C-102, F-C-103: a manager that is a real Makeflow Work Queue
    manager (eemt-workflow --batch-type wq) in the workflow image, no web service
    in the profile, no stub launcher."""
    services = compose["services"]
    dist = {k for k, v in services.items() if "distributed" in v.get("profiles", [])}
    assert dist == {"eemt-wq-manager", "eemt-wq-worker"}
    manager = services["eemt-wq-manager"]
    (cmd,) = manager["command"]
    assert cmd.startswith("exec eemt-workflow ")
    for part in (
        "--batch-type wq",
        "--password-file /run/secrets/eemt-wq-password",
        "--port 9123",
        "--output /data/output",
        '--dem "/data/input/',
    ):
        assert part in cmd, part
    assert "start-master" not in str(services) and "start-worker" not in str(services)
    for svc in (manager, services["eemt-wq-worker"]):
        assert svc["image"].startswith("${EEMT_WORKFLOW_IMAGE:-eemt:${EEMT_VERSION")
        assert svc["user"] == "${EEMT_UID:-1000}:${EEMT_GID:-1000}"
        assert "ports" not in svc  # nothing published (F-C-111)
        assert svc["secrets"] == ["eemt-wq-password"]


def test_worker_command(compose) -> None:
    """F-C-104, F-C-105: no --memory/--disk in the wrong unit, no broken healthcheck."""
    worker = compose["services"]["eemt-wq-worker"]
    cmd = worker["command"]
    assert cmd[0] == "work_queue_worker"
    assert "--password=/run/secrets/eemt-wq-password" in cmd
    assert cmd[-2:] == ["eemt-wq-manager", "9123"]
    assert not any(a.startswith(("--memory", "--disk")) for a in cmd)
    assert "healthcheck" not in worker


def test_password_is_user_supplied(compose) -> None:
    """Nothing ships or defaults a password: the secret is a file the user names."""
    secret = compose["secrets"]["eemt-wq-password"]
    assert secret["file"].startswith("${EEMT_WQ_PASSWORD_FILE:-/EEMT_WQ_PASSWORD")
    text = COMPOSE.read_text()
    assert ".eemt-makeflow-password" not in text
    assert "wq-password init" in text


@pytest.mark.skipif(shutil.which("docker-compose") is None, reason="no docker-compose")
def test_compose_config_resolves_with_and_without_the_profile(tmp_path: Path) -> None:
    (tmp_path / "docker-compose.yml").write_text(COMPOSE.read_text())
    (tmp_path / ".env").write_text("EEMT_DATA_DIR=/srv/eemt\nEEMT_VERSION=9.9.9\n")
    for profile in ([], ["--profile", "distributed"]):
        res = subprocess.run(
            ["docker-compose", *profile, "config"],
            cwd=tmp_path,
            capture_output=True,
            text=True,
            timeout=60,
        )
        assert res.returncode == 0, res.stderr
