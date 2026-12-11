# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""Constants and helpers shared by the Kubernetes tests (not a conftest, so test
modules can import them unambiguously next to tests/web/conftest.py)."""

from __future__ import annotations

import time
from collections.abc import Callable
from pathlib import Path

REPO_DIR = Path(__file__).resolve().parents[2]
WEB_DIR = REPO_DIR / "web-interface"

NAMESPACE = "eemt"
PVC = "eemt-data"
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


def upload(client, data: bytes = TIFF, name: str = "dem.tif") -> str:
    r = client.post("/api/upload-file", params={"filename": name}, content=data)
    assert r.status_code == 200, r.text
    return r.json()["upload_id"]


def submit(client, upload_id: str, workflow: str = "solar", **fields) -> str:
    data = {"workflow_type": workflow, "upload_id": upload_id, **fields}
    r = client.post("/api/submit-job", data=data)
    assert r.status_code == 200, r.text
    return r.json()["job_id"]
