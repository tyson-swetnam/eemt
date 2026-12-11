# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""Upload file names are reduced to a plain display name server-side.

The name is display-only (the file is stored as ``<upload id>.tif``) and the pages
escape it; this is defence in depth for the stored and returned value.
"""

from __future__ import annotations

import pytest
from web_helpers import TIFF, submit, upload

pytestmark = pytest.mark.web


@pytest.mark.parametrize(
    ("raw", "want"),
    [
        ("dem.tif", "dem.tif"),
        ("  my dem (1).TIFF  ", "my dem (1).TIFF"),
        ("../../etc/passwd", "passwd"),
        ("C:\\Users\\x\\dem.tif", "dem.tif"),
        ("/abs/path/dem.tif", "dem.tif"),
        ("dem\x00.tif", "dem.tif"),
        ("dem\r\nX-Injected: 1.tif", "demX-Injected: 1.tif"),
        ("\u202egnp.tif", "gnp.tif"),  # right-to-left override
        # printable Unicode is kept
        ("caf\u00e9 \u5730\u5f62.tif", "caf\u00e9 \u5730\u5f62.tif"),
        ("", "upload.tif"),
        (None, "upload.tif"),
        ("..", "upload.tif"),
        ("dir/", "upload.tif"),
        ("\x01\x02\x7f", "upload.tif"),
    ],
)
def test_display_name(raw: str | None, want: str) -> None:
    from app import display_name

    assert display_name(raw) == want


def test_display_name_is_capped() -> None:
    from app import UPLOAD_NAME_MAX, display_name

    got = display_name("a" * 1000 + ".tif")
    assert len(got) == UPLOAD_NAME_MAX == 255
    assert set(got) == {"a"}


def test_stored_and_returned_name_is_sanitised(client) -> None:
    raw = "../x/\x1b[31mred\u202e.tif"
    r = client.post("/api/upload-file", params={"filename": raw}, content=TIFF)
    assert r.status_code == 200, r.text
    assert r.json()["original_name"] == "[31mred.tif"
    job_id = submit(client, r.json()["upload_id"])
    assert client.get(f"/api/jobs/{job_id}").json()["dem_name"] == "[31mred.tif"


def test_missing_name_falls_back(client) -> None:
    r = client.post("/api/upload-file", content=TIFF)
    assert r.status_code == 200, r.text
    assert r.json()["original_name"] == "upload.tif"
    # an ordinary name is unchanged
    job_id = submit(client, upload(client, name="mcn_10m.tif"))
    assert client.get(f"/api/jobs/{job_id}").json()["dem_name"] == "mcn_10m.tif"
