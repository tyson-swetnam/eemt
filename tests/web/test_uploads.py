# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""Upload limits: size (413) and TIFF signature (F-C-278)."""

from __future__ import annotations

from pathlib import Path

import pytest
from fakes import FakeBackend
from web_helpers import AUTH, TIFF, TOKEN, upload

pytestmark = pytest.mark.web


@pytest.fixture
def small_client(tmp_path: Path):
    from app import create_app
    from fastapi.testclient import TestClient
    from settings import Settings

    s = Settings.for_data_dir(tmp_path / "data", max_upload_mb=1, api_token=TOKEN)
    with TestClient(create_app(s, FakeBackend()), headers=AUTH) as c:
        yield c


def leftovers(client) -> list[str]:
    return sorted(p.name for p in client.app.state.settings.uploads_dir.iterdir())


def test_upload_over_the_limit_is_413_and_leaves_nothing(small_client) -> None:
    body = TIFF + b"\x00" * (1 << 20)
    r = small_client.post(
        "/api/upload-file", params={"filename": "a.tif"}, content=body
    )
    assert r.status_code == 413
    assert leftovers(small_client) == []


def test_streamed_upload_without_length_is_also_limited(small_client) -> None:
    def chunks():
        yield TIFF
        for _ in range(3):
            yield b"\x00" * (512 * 1024)

    r = small_client.post(
        "/api/upload-file", params={"filename": "a.tif"}, content=chunks()
    )
    assert r.status_code == 413
    assert leftovers(small_client) == []


def test_upload_at_the_limit_is_accepted(small_client) -> None:
    body = TIFF + b"\x00" * ((1 << 20) - len(TIFF))
    upload_id = upload(small_client, data=body)
    assert leftovers(small_client) == [f"{upload_id}.tif"]


@pytest.mark.parametrize(
    "head",
    [b"MM\x00*", b"II+\x00", b"MM\x00+", b"II*\x00"],
)
def test_tiff_signatures_are_accepted(small_client, head: bytes) -> None:
    upload(small_client, data=head + b"\x00" * 64)


@pytest.mark.parametrize("body", [b"<html>not a tiff</html>", b"GIF89a....", b"II"])
def test_non_tiff_is_rejected(small_client, body: bytes) -> None:
    r = small_client.post(
        "/api/upload-file", params={"filename": "x.tif"}, content=body
    )
    assert r.status_code == 400
    assert leftovers(small_client) == []


def test_max_upload_from_environment(tmp_path: Path) -> None:
    from settings import Settings

    env = {"EEMT_DATA_DIR": str(tmp_path), "EEMT_MAX_UPLOAD_MB": "7"}
    assert Settings.from_env(env).max_upload_bytes == 7 * (1 << 20)
    assert Settings.from_env({"EEMT_DATA_DIR": str(tmp_path)}).max_upload_mb == 2048
