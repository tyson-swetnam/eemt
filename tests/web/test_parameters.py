# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""Server-side validation of the submit parameters (F-C-279)."""

from __future__ import annotations

from datetime import UTC, datetime

import pytest
from web_helpers import upload

pytestmark = pytest.mark.web

LAST_YEAR = datetime.now(UTC).year - 1


def post(client, **fields):
    data = {"workflow_type": "solar", "upload_id": upload(client), **fields}
    return client.post("/api/submit-job", data=data)


@pytest.mark.parametrize(
    "fields",
    [
        {"workflow_type": "sol"},
        {"num_threads": "0"},
        {"num_threads": "513"},
        {"albedo_value": "1.5"},
        {"albedo_value": "-0.1"},
        {"linke_value": "0"},
        {"linke_value": "8.5"},
        {"linke_value": "nan"},
        {"albedo_value": "inf"},
        {"workflow_type": "eemt"},  # years are required
        {"workflow_type": "eemt", "start_year": "1979", "end_year": "1980"},
        {"workflow_type": "eemt", "start_year": "2001", "end_year": "2000"},
        {"workflow_type": "eemt", "start_year": "2000", "end_year": str(LAST_YEAR + 2)},
    ],
)
def test_out_of_range_parameters_are_rejected(client, fields) -> None:
    r = post(client, **fields)
    assert r.status_code in (400, 422), r.text
    assert client.get("/api/jobs").json() == []


@pytest.mark.parametrize("step", ["0.5", "0", "61", "-15", "nan"])
def test_step_minutes_range(client, step: str) -> None:
    from web_helpers import STEP_FIELD

    r = post(client, **{STEP_FIELD: step})
    assert r.status_code in (400, 422), r.text


def test_valid_parameters_are_stored(client) -> None:
    r = post(
        client,
        workflow_type="eemt",
        start_year="2019",
        end_year="2020",
        num_threads="8",
        albedo_value="0.3",
        linke_value="2.5",
    )
    assert r.status_code == 200, r.text
    job = client.get(f"/api/jobs/{r.json()['job_id']}").json()
    p = job["parameters"]
    assert (p["start_year"], p["end_year"], p["num_threads"]) == (2019, 2020, 8)
    assert (p["albedo_value"], p["linke_value"]) == (0.3, 2.5)
