# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""The container command the web backend builds is a valid `eemt-workflow`
command line, and the time step reaches it in minutes as --step-minutes
(SDR-017; F-C-266, F-C-306, F-C-339)."""

from __future__ import annotations

from pathlib import Path

import pytest
from web_helpers import upload, wait_for

pytestmark = pytest.mark.web

JOB = "0123456789abcdef0123456789abcdef"


def spec(tmp_path: Path, workflow: str = "solar", **kw):
    from containers.workflow_manager import JobSpec

    values = dict(
        job_id=JOB,
        workflow=workflow,
        dem_path=tmp_path / "uploads" / f"{'a' * 32}.tif",
        output_dir=tmp_path / "results" / JOB,
        step_minutes=7.5,
        linke=1.9,
        albedo=0.25,
        num_threads=3,
    )
    if workflow == "eemt":
        values.update(start_year=2019, end_year=2020)
    values.update(kw)
    return JobSpec(**values)


def container_command(s) -> list[str]:
    from containers.workflow_manager import DockerCliBackend

    args = DockerCliBackend("eemt:3.0.0", instance="i", user="1:1").run_args(s)
    return args[args.index("eemt:3.0.0") + 1 :]


@pytest.mark.parametrize("workflow", ["solar", "eemt"])
def test_backend_command_parses_with_the_cli_contract(
    tmp_path: Path, workflow: str
) -> None:
    from eemt_workflow.cli import build_parser, step_minutes_to_hours

    s = spec(tmp_path, workflow)
    cmd = container_command(s)
    assert cmd[0] == "eemt-workflow"
    assert "--step" not in cmd
    args = build_parser().parse_args(cmd[1:])
    assert args.command == workflow
    assert args.step_minutes == 7.5
    assert step_minutes_to_hours(args.step_minutes) == 0.125
    assert (args.linke, args.albedo, args.num_threads) == (1.9, 0.25, 3)
    assert str(args.dem) == f"/data/input/{'a' * 32}.tif"
    assert str(args.output) == "/data/output"
    assert args.job_id == JOB
    assert args.batch_type == "local" and args.password_file is None
    if workflow == "eemt":
        assert (args.start_year, args.end_year) == (2019, 2020)


@pytest.mark.parametrize("value", [1.0, 15.0, 59.99, 60.0, 1.23456789])
def test_numbers_survive_the_round_trip(tmp_path: Path, value: float) -> None:
    from eemt_workflow.cli import build_parser

    linke = 1.0 + 7.0 * value / 60.0  # inside the CLI's Linke range [1, 8] (SDR-069 A)
    cmd = container_command(spec(tmp_path, step_minutes=value, linke=linke))
    args = build_parser().parse_args(cmd[1:])
    assert args.step_minutes == value
    assert args.linke == linke


def test_api_step_minutes_reaches_the_backend(client, backend) -> None:
    data = {
        "workflow_type": "solar",
        "upload_id": upload(client),
        "step_minutes": "7.5",
    }
    r = client.post("/api/submit-job", data=data)
    assert r.status_code == 200, r.text
    job_id = r.json()["job_id"]
    wait_for(lambda: backend.submitted)
    assert backend.submitted[0].step_minutes == 7.5
    assert client.get(f"/api/jobs/{job_id}").json()["parameters"]["step_minutes"] == 7.5


def test_api_refuses_the_old_step_field(client) -> None:
    data = {"workflow_type": "solar", "upload_id": upload(client), "step": "15"}
    r = client.post("/api/submit-job", data=data)
    assert r.status_code == 422
    assert "step_minutes" in r.text
    assert client.get("/api/jobs").json() == []


def test_form_field_is_step_minutes(client) -> None:
    page = client.get("/").text
    assert 'name="step_minutes"' in page
    assert 'name="step"' not in page
