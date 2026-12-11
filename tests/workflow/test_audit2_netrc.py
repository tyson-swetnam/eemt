# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""F-C-574: the public Daymet single-pixel requests carry no netrc credentials.

``requests`` attaches netrc credentials to any request without explicit auth while
the session trusts the environment; Python's netrc returns a ``default`` entry for
every host. The tests use a fake netrc through the ``NETRC`` environment variable
only (the real ``~/.netrc`` is never read) and no network: requests are captured at
``Session.send``.
"""

from __future__ import annotations

import base64
from pathlib import Path
from typing import Any

import pytest

requests = pytest.importorskip("requests")

from eemt_workflow import daymet as D  # noqa: E402

SECRET = "probe-secret"


@pytest.fixture
def fake_netrc(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> Path:
    path = tmp_path / "netrc"
    path.write_text(
        "machine daymet.ornl.gov login u2 password s2\n"
        "machine opendap.earthdata.nasa.gov login ed-user password ed-secret\n"
        f"default login probe-user password {SECRET}\n"
    )
    path.chmod(0o600)
    monkeypatch.setenv("NETRC", str(path))
    monkeypatch.setenv("HOME", str(tmp_path))  # never the real home directory
    return path


def _auth(session: Any, url: str) -> str | None:
    return session.prepare_request(requests.Request("GET", url)).headers.get(
        "Authorization"
    )


def test_control_default_session_reads_the_fake_netrc(fake_netrc: Path) -> None:
    """The defect's mechanism: a plain session sends netrc credentials."""
    s = requests.Session()
    got = _auth(s, D._SINGLE_PIXEL_URL)
    assert got == "Basic " + base64.b64encode(b"u2:s2").decode()


def test_single_pixel_session_sends_no_credentials(fake_netrc: Path) -> None:
    s = D._session(None, public=True)
    assert s.trust_env is False
    assert _auth(s, D._SINGLE_PIXEL_URL) is None
    assert _auth(s, "https://other.example.org/x") is None  # the netrc default
    assert s.headers["User-Agent"] == D._USER_AGENT


def test_earthdata_session_still_authenticates(fake_netrc: Path) -> None:
    s = D._session(None)
    got = _auth(s, D._OPENDAP_URL.format(var="tmin", year=2020))
    assert got == "Basic " + base64.b64encode(b"ed-user:ed-secret").decode()


def test_single_pixel_session_keeps_environment_proxies(
    fake_netrc: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setenv("HTTPS_PROXY", "http://proxy.invalid:3128")
    monkeypatch.delenv("NO_PROXY", raising=False)
    monkeypatch.delenv("no_proxy", raising=False)
    monkeypatch.setenv("REQUESTS_CA_BUNDLE", "/etc/ssl/certs/test-bundle.pem")
    s = D._session(None, public=True)
    assert s.proxies.get("https") == "http://proxy.invalid:3128"
    assert s.verify == "/etc/ssl/certs/test-bundle.pem"


def test_fetch_single_pixel_request_has_no_authorization(
    fake_netrc: Path, tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """End to end through daymet.fetch: the prepared request that would go out."""
    sent: list[Any] = []

    def send(self: Any, request: Any, **kwargs: Any) -> Any:
        sent.append(request)
        raise requests.ConnectionError("no network in tests")

    monkeypatch.setattr(requests.Session, "send", send)
    monkeypatch.setattr(D._time, "sleep", lambda s: None)
    # no GDAL needed: the cell's longitude/latitude only go into the query string
    monkeypatch.setattr(D, "lcc_inverse", lambda x, y: (-105.5, 40.0))
    x, y = D.cell_centres(D.Window(5669, 5669, 3982, 3982))
    box = (x[0] - 10.0, y[0] - 10.0, x[0] + 10.0, y[0] + 10.0)
    with pytest.raises(RuntimeError, match="no network"):
        D.fetch(
            "tmin",
            2020,
            box,
            tmp_path / "tmin_2020.nc",
            backend="single-pixel",
            buffer_cells=0,
            retries=1,
        )
    assert sent, "no request was prepared"
    for req in sent:
        assert req.url.startswith(D._SINGLE_PIXEL_URL)
        assert "Authorization" not in req.headers
        assert SECRET not in str(req.headers) and "s2" not in str(req.headers)
