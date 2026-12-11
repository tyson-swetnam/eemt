# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""Fixtures for the web-interface tests.

The web app lives in ``web-interface/`` (not an installed package), so that directory
and ``src/`` go on ``sys.path``. No test talks to a real Docker daemon: the app is
built with :class:`fakes.FakeBackend`, and tests of the Docker CLI backend put a stub
``docker`` executable (``fakes.write_stub_docker``) first on ``PATH``. All state lives
in ``tmp_path``. Shared constants and helpers are in ``web_helpers`` (test modules
import them from there, never from ``conftest``).
"""

from __future__ import annotations

import sys
from collections.abc import Iterator
from pathlib import Path

import pytest

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

from web_helpers import AUTH, TOKEN  # noqa: E402  (also sets sys.path)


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
