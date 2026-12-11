# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""Token on the destructive endpoints; default bind address (F-C-265)."""

from __future__ import annotations

import logging
import stat
from pathlib import Path

import pytest
from fakes import FakeBackend
from web_helpers import TIFF

pytestmark = pytest.mark.web

TOKEN = "s3cret-token-for-tests"


def build(tmp_path: Path, **kw):
    from app import create_app
    from settings import Settings

    settings = Settings.for_data_dir(tmp_path / "data", **kw)
    return create_app(settings, FakeBackend()), settings


def anon(app):
    from fastapi.testclient import TestClient

    return TestClient(app)


def bearer(token: str) -> dict[str, str]:
    return {"Authorization": f"Bearer {token}"}


def destructive(c, headers: dict[str, str], job_id: str) -> dict[str, int]:
    """Status code of each destructive endpoint (job_id names a finished job)."""
    return {
        "upload": c.post(
            "/api/upload-file",
            params={"filename": "a.tif"},
            content=TIFF,
            headers=headers,
        ).status_code,
        "submit": c.post(
            "/api/submit-job",
            data={"workflow_type": "solar", "upload_id": "f" * 32},
            headers=headers,
        ).status_code,
        "delete": c.delete(f"/api/jobs/{job_id}", headers=headers).status_code,
    }


@pytest.mark.parametrize(
    "headers",
    [
        {},
        bearer("wrong"),
        bearer(TOKEN + "x"),
        {"Authorization": TOKEN},
        {"Authorization": f"Basic {TOKEN}"},
    ],
)
def test_destructive_endpoints_need_the_token(tmp_path: Path, headers) -> None:
    app, _ = build(tmp_path, api_token=TOKEN)
    with anon(app) as c:
        codes = destructive(c, headers, "0" * 32)
    assert set(codes.values()) == {401}, codes


def test_correct_token_is_accepted(tmp_path: Path) -> None:
    app, _ = build(tmp_path, api_token=TOKEN)
    with anon(app) as c:
        codes = destructive(c, bearer(TOKEN), "0" * 32)
    # Authorised: upload works; submit fails validation (unknown upload); the
    # job does not exist.
    assert codes == {"upload": 200, "submit": 400, "delete": 404}


def test_read_only_endpoints_stay_open(tmp_path: Path) -> None:
    app, _ = build(tmp_path, api_token=TOKEN)
    with anon(app) as c:
        for path in ("/", "/monitor", "/health", "/api/jobs", "/api/system/status"):
            assert c.get(path).status_code == 200, path


def test_generated_token_is_private_and_never_logged(
    tmp_path: Path, caplog: pytest.LogCaptureFixture
) -> None:
    caplog.set_level(logging.DEBUG)
    app, settings = build(tmp_path)
    token_file = settings.data_dir / "api-token"
    token = token_file.read_text().strip()
    assert len(token) >= 32
    assert stat.S_IMODE(token_file.stat().st_mode) == 0o600
    assert token not in caplog.text
    assert str(token_file) in caplog.text
    with anon(app) as c:
        assert destructive(c, bearer(token), "0" * 32)["upload"] == 200
    # A restart reuses the same token.
    app2, _ = build(tmp_path)
    assert token_file.read_text().strip() == token


def test_environment_token_writes_no_file(tmp_path: Path) -> None:
    from settings import Settings

    s = Settings.from_env(
        {"EEMT_DATA_DIR": str(tmp_path / "d"), "EEMT_API_TOKEN": TOKEN}
    )
    assert s.api_token == TOKEN
    app, settings = build(tmp_path, api_token=TOKEN)
    assert not (settings.data_dir / "api-token").exists()


def test_token_is_not_in_the_settings_repr(tmp_path: Path) -> None:
    from settings import Settings

    s = Settings.for_data_dir(tmp_path, api_token=TOKEN)
    assert TOKEN not in repr(s)


def test_default_bind_address_is_loopback(tmp_path: Path) -> None:
    from settings import Settings

    assert Settings.from_env({"EEMT_DATA_DIR": str(tmp_path)}).host == "127.0.0.1"


@pytest.mark.parametrize("raw", [TOKEN + "\n", TOKEN + "\r\n", f"  {TOKEN}\t\n"])
def test_environment_token_from_a_file_with_a_trailing_newline(
    tmp_path: Path, raw: str
) -> None:
    """F-C-557: a Secret made with `kubectl create secret --from-file` keeps the
    file's trailing newline in EEMT_API_TOKEN; the token is the stripped value."""
    from app import create_app
    from settings import Settings

    s = Settings.from_env({"EEMT_DATA_DIR": str(tmp_path / "d"), "EEMT_API_TOKEN": raw})
    assert s.api_token == TOKEN
    with anon(create_app(s, FakeBackend())) as c:
        r = c.post("/api/cleanup", headers=bearer(TOKEN))
    assert r.status_code == 200, r.text


@pytest.mark.parametrize("raw", [" ", "\n", " \t\r\n"])
def test_blank_environment_token_is_refused(tmp_path: Path, raw: str) -> None:
    """F-C-557: a token of white space only is a configuration error, not "no
    token" (which would silently generate a different one)."""
    from settings import Settings, SettingsError

    with pytest.raises(SettingsError, match="EEMT_API_TOKEN"):
        Settings.from_env({"EEMT_DATA_DIR": str(tmp_path / "d"), "EEMT_API_TOKEN": raw})
