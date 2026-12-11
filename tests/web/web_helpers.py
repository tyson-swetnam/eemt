# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""Constants and helpers of the web-interface tests.

Test modules import these from here, not from ``conftest``: pytest imports every
``conftest.py`` under the name ``conftest``, so with other test directories in the
same run (``pytest tests``) ``from conftest import ...`` could get another
directory's conftest. Importing this module also puts ``web-interface/``, ``src/``
and this directory on ``sys.path``.
"""

from __future__ import annotations

import sys
import time
from collections.abc import Callable
from pathlib import Path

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
