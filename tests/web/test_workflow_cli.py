# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""The `eemt-workflow` argument contract (src/eemt_workflow/cli.py).

The web backend builds container commands against this parser
(test_backend_contract.py feeds them through it), so the step unit, the defaults and
the Work Queue password rules are pinned here.
"""

from __future__ import annotations

import os
import stat
from pathlib import Path

import pytest

pytestmark = pytest.mark.web

BASE = ["--dem", "/data/input/x.tif", "--output", "/data/output"]


def parse(argv: list[str]):
    from eemt_workflow.cli import build_parser

    return build_parser().parse_args(argv)


def test_solar_defaults() -> None:
    args = parse(["solar", *BASE])
    assert args.command == "solar"
    assert args.step_minutes == 15
    assert args.linke == 1.9  # SDR-069
    assert args.albedo == 0.2
    assert args.batch_type == "local"
    assert args.password_file is None


def test_eemt_requires_years() -> None:
    with pytest.raises(SystemExit):
        parse(["eemt", *BASE])
    args = parse(["eemt", *BASE, "--start-year", "2020", "--end-year", "2021"])
    assert (args.start_year, args.end_year) == (2020, 2021)


@pytest.mark.parametrize("value", ["0.5", "0", "61", "-15", "nan", "inf", "x"])
def test_step_minutes_out_of_range_is_rejected(value: str) -> None:
    with pytest.raises(SystemExit):
        parse(["solar", *BASE, "--step-minutes", value])


@pytest.mark.parametrize("value", ["1", "3", "7.5", "15", "60"])
def test_step_minutes_in_range(value: str) -> None:
    assert parse(["solar", *BASE, "--step-minutes", value]).step_minutes == float(value)


@pytest.mark.parametrize("argv", [["--step", "15"], ["--step=0.25"], ["--step"]])
def test_bare_step_is_an_error_naming_the_new_flag(
    argv: list[str], capsys: pytest.CaptureFixture[str]
) -> None:
    with pytest.raises(SystemExit) as exc:
        parse(["solar", *BASE, *argv])
    assert exc.value.code != 0
    assert "--step-minutes" in capsys.readouterr().err


@pytest.mark.parametrize("prefix", ["--ste", "--step-m", "--step-minute"])
def test_prefixes_never_match_step_minutes(prefix: str) -> None:
    with pytest.raises(SystemExit):
        parse(["solar", *BASE, prefix, "15"])


def test_step_minutes_to_hours() -> None:
    from eemt_workflow.cli import step_minutes_to_hours

    assert step_minutes_to_hours(15) == 0.25
    assert step_minutes_to_hours(60.0) == 1.0
    assert step_minutes_to_hours(3.0) == 3.0 / 60.0


def test_step_minutes_to_hours_arrays() -> None:
    np = pytest.importorskip("numpy")
    from eemt_workflow.cli import step_minutes_to_hours

    arr = np.array([1.0, 3.0, 15.0, 30.0, 60.0], dtype=np.float32)
    out = step_minutes_to_hours(arr)
    assert out.dtype == np.float32
    assert np.isnan(step_minutes_to_hours(np.nan))


def test_step_minutes_to_hours_is_registered() -> None:
    from eemt_core._registry import REGISTRY
    from eemt_workflow.cli import step_minutes_to_hours

    assert REGISTRY["time.step_minutes_to_hours"] is step_minutes_to_hours


@pytest.mark.parametrize(
    ("flag", "value"), [("--linke", "0"), ("--linke", "8.5"), ("--albedo", "1.1")]
)
def test_linke_and_albedo_ranges(flag: str, value: str) -> None:
    with pytest.raises(SystemExit):
        parse(["solar", *BASE, flag, value])


def test_num_threads_must_be_positive() -> None:
    with pytest.raises(SystemExit):
        parse(["solar", *BASE, "--num-threads", "0"])


def test_local_mode_takes_no_password(tmp_path: Path) -> None:
    pw = tmp_path / "pw"
    pw.write_text("secret\n")
    pw.chmod(0o600)
    with pytest.raises(SystemExit):
        parse(["solar", *BASE, "--password-file", str(pw)])


def test_wq_requires_a_password_file(tmp_path: Path) -> None:
    with pytest.raises(SystemExit):
        parse(["solar", *BASE, "--batch-type", "wq"])
    with pytest.raises(SystemExit):
        parse(["solar", *BASE, "--batch-type", "wq", "--password-file", "/nonexistent"])


@pytest.mark.parametrize("mode", [0o640, 0o604, 0o644])
def test_wq_refuses_group_or_other_readable_password(tmp_path: Path, mode: int) -> None:
    pw = tmp_path / "pw"
    pw.write_text("secret\n")
    pw.chmod(mode)
    with pytest.raises(SystemExit):
        parse(["solar", *BASE, "--batch-type", "wq", "--password-file", str(pw)])


def test_wq_accepts_private_password(tmp_path: Path) -> None:
    pw = tmp_path / "pw"
    pw.write_text("secret\n")
    pw.chmod(0o600)
    args = parse(
        ["solar", *BASE, "--batch-type", "wq", "--password-file", str(pw)]
        + ["--port", "9123", "--project-name", "eemt-test"]
    )
    assert args.password_file == pw
    assert args.port == 9123


def test_wq_password_init_writes_private_random_secret(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    from eemt_workflow.cli import main

    target = tmp_path / "sub" / "wq-password"
    assert main(["wq-password", "init", str(target)]) == 0
    secret = target.read_text().strip()
    assert len(secret) >= 32
    assert stat.S_IMODE(target.stat().st_mode) == 0o600
    out = capsys.readouterr()
    assert secret not in out.out + out.err  # never printed
    assert str(target) in out.out

    # A second init must not overwrite an existing file.
    assert main(["wq-password", "init", str(target)]) != 0
    assert target.read_text().strip() == secret


def test_wq_password_init_default_is_outside_the_repository(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    from eemt_workflow.cli import default_password_path

    monkeypatch.setenv("XDG_CONFIG_HOME", str(tmp_path / "cfg"))
    path = default_password_path()
    assert path == tmp_path / "cfg" / "eemt" / "wq-password"
    assert ".eemt-makeflow-password" not in str(path)


def test_main_refuses_a_missing_dem(tmp_path: Path) -> None:
    """main runs the pipeline now (tests/workflow/test_cli_run.py); a DEM that does
    not exist is a usage error (exit 2), not a pretend run."""
    from eemt_workflow.cli import main

    rc = main(
        [
            "solar",
            "--dem",
            str(tmp_path / "missing.tif"),
            "--output",
            str(tmp_path / "out"),
        ]
    )
    assert rc == 2


def test_two_inits_never_share_a_secret(tmp_path: Path) -> None:
    from eemt_workflow.cli import init_password_file

    a = init_password_file(tmp_path / "a").read_text()
    b = init_password_file(tmp_path / "b").read_text()
    assert a != b
    assert os.stat(tmp_path / "a").st_mode & 0o077 == 0
