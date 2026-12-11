# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""web-interface/README.md describes the API and settings that exist
(F-C-297, F-C-298, F-C-299)."""

from __future__ import annotations

import re

import pytest
from web_helpers import REPO, WEB

pytestmark = pytest.mark.web

README = (WEB / "README.md").read_text()


def test_every_route_is_documented_and_every_documented_route_exists(client) -> None:
    routes = {
        (method, route.path)
        for route in client.app.routes
        for method in getattr(route, "methods", ()) or ()
        if route.path.startswith(("/api", "/health", "/monitor")) or route.path == "/"
    }
    routes.discard(("HEAD", "/"))
    documented = set()
    for method, path in re.findall(r"`(GET|POST|DELETE) (/[^`?\[ ]*)", README):
        documented.add((method, path))
    actual = {(m, p.replace("{job_id}", "{id}")) for m, p in routes if m != "HEAD"}
    assert actual == documented


def test_documented_variables_are_read_by_the_code() -> None:
    code = "".join(
        (WEB / name).read_text()
        for name in (
            "settings.py",
            "cleanup_jobs.py",
            "app.py",
            "containers/workflow_manager.py",
            "containers/kubernetes_backend.py",
        )
    )
    for var in set(re.findall(r"\bEEMT_[A-Z0-9_]+\b", README)):
        if var in ("EEMT_UID", "EEMT_GID", "EEMT_DOCKER_GID"):
            assert var in (REPO / "docker-compose.yml").read_text()
        else:
            assert var in code, var


def test_no_stale_claims() -> None:
    for stale in (
        "ubuntu24.04",
        "dem_file",
        "/tmp/jobs.db",
        "r.sun.mp",
        "verified",
        "EEMT_DRY_RUN",
    ):
        assert stale not in README, stale
