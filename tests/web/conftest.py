# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""Fixtures for the web-interface tests.

The web app lives in ``web-interface/`` (not an installed package), so that directory
and ``src/`` go on ``sys.path``. No test talks to a real Docker daemon: the app is
built with :class:`fakes.FakeBackend`, and tests of the Docker CLI backend put a stub
``docker`` executable (``fakes.write_stub_docker``) first on ``PATH``. All state lives
in ``tmp_path``.
"""

from __future__ import annotations

import sys
import time
from collections.abc import Callable, Iterator
from pathlib import Path

import pytest

REPO = Path(__file__).resolve().parents[2]
WEB = REPO / "web-interface"
HERE = Path(__file__).resolve().parent
for p in (WEB, REPO / "src", HERE):
    if str(p) not in sys.path:
        sys.path.insert(0, str(p))

# Name of the time-step form field of POST /api/submit-job.
STEP_FIELD = "step_minutes"

TOKEN = "test-token"
AUTH = {"Authorization": f"Bearer {TOKEN}"}

# Smallest byte string that starts like a little-endian TIFF.
TIFF = b"II*\x00" + b"\x08\x00\x00\x00" + b"\x00" * 120


def wait_for(cond: Callable[[], bool], timeout: float = 5.0) -> None:
    deadline = time.monotonic() + timeout
    while time.monotonic() < deadline:
        if cond():
            return
        time.sleep(0.01)
    raise AssertionError("condition not reached in time")


@pytest.fixture
def settings(tmp_path: Path):
    from settings import Settings

    return Settings.for_data_dir(
        tmp_path / "data", workflow_image="eemt:test", api_token=TOKEN
    )


@pytest.fixture
def backend():
    from fakes import FakeBackend

    return FakeBackend()


@pytest.fixture
def client(settings, backend) -> Iterator:
    from app import create_app
    from fastapi.testclient import TestClient

    app = create_app(settings, backend)
    with TestClient(app, headers=AUTH) as c:
        yield c


@pytest.fixture
def store(client):
    return client.app.state.store


def upload(client, data: bytes = TIFF, name: str = "dem.tif", **kw) -> str:
    r = client.post("/api/upload-file", params={"filename": name}, content=data, **kw)
    assert r.status_code == 200, r.text
    return r.json()["upload_id"]


def submit(
    client, upload_id: str, workflow: str = "solar", headers=None, **fields
) -> str:
    data = {"workflow_type": workflow, "upload_id": upload_id, **fields}
    r = client.post("/api/submit-job", data=data, headers=headers or {})
    assert r.status_code == 200, r.text
    return r.json()["job_id"]
