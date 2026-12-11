# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""Default Linke turbidity 1.9 in the web form and API (SDR-069)."""

from __future__ import annotations

import re

import pytest
from web_helpers import upload, wait_for

pytestmark = pytest.mark.web


def test_api_default_linke_is_1_9(client, backend) -> None:
    data = {"workflow_type": "solar", "upload_id": upload(client)}
    r = client.post("/api/submit-job", data=data)
    assert r.status_code == 200, r.text
    job = client.get(f"/api/jobs/{r.json()['job_id']}").json()
    assert job["parameters"]["linke_value"] == 1.9
    wait_for(lambda: backend.submitted)
    assert backend.submitted[0].linke == 1.9


def test_form_default_linke_is_1_9(client) -> None:
    page = client.get("/").text
    field = re.search(r'<input[^>]*id="linke_value"[^>]*>', page).group(0)
    assert 'value="1.9"' in field


def test_web_default_equals_the_cli_default() -> None:
    from app import LINKE_DEFAULT

    from eemt_workflow.cli import LINKE_DEFAULT as CLI_DEFAULT

    assert LINKE_DEFAULT == CLI_DEFAULT == 1.9
