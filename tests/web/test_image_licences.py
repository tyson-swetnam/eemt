# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""The web image ships the Docker CLI's licence and notice with the binary (F-A-034)."""

from __future__ import annotations

import re

import pytest
from web_helpers import REPO

pytestmark = pytest.mark.web

DOCKERFILE = REPO / "docker" / "web-interface" / "Dockerfile"
THIRD = REPO / "docker" / "web-interface" / "third-party" / "docker-cli"


def test_docker_cli_licence_is_copied_with_the_binary() -> None:
    text = DOCKERFILE.read_text()
    assert "COPY --from=docker-cli /usr/local/bin/docker /usr/local/bin/docker" in text
    copy = re.search(
        r"^COPY (.*third-party/docker-cli/.*) /usr/share/doc/docker-cli/$", text, re.M
    )
    assert copy, "the Docker CLI licence and notice are not copied into the image"
    assert "third-party/docker-cli/LICENSE" in copy.group(1)
    assert "third-party/docker-cli/NOTICE" in copy.group(1)


def test_docker_cli_licence_matches_the_stage_release() -> None:
    """The files come from the docker/cli release of the docker-cli build stage."""
    stage = re.search(
        r"^FROM docker:(\d+\.\d+\.\d+)-cli@sha256:[0-9a-f]{64} AS docker-cli$",
        DOCKERFILE.read_text(),
        re.M,
    )
    assert stage
    assert f"docker/cli v{stage.group(1)}" in DOCKERFILE.read_text()
    licence = (THIRD / "LICENSE").read_text()
    assert "Apache License" in licence and "Version 2.0, January 2004" in licence
    assert "Docker, Inc." in (THIRD / "NOTICE").read_text()
    assert (REPO / "LICENSES" / "Apache-2.0.txt").is_file()
