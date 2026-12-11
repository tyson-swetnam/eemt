# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""The GRASS task scripts and ``eemt-task`` (src/eemt_workflow/{tasks,task_cli}),
checked without GRASS: shell guards, the ``grass --tmp-project`` command and the
argument mapping of each task."""

from __future__ import annotations

import re
import shutil
import subprocess
import sys
from pathlib import Path

import pytest

from eemt_workflow import task_cli

pytestmark = pytest.mark.workflow

SCRIPTS = sorted(task_cli.TASKS_DIR.glob("*.sh"))


def test_scripts_are_packaged() -> None:
    names = {p.name for p in SCRIPTS}
    assert {"rsun_prep.sh", "rsun_day.sh", "rsum.sh"} <= names


@pytest.mark.parametrize("script", SCRIPTS, ids=lambda p: p.name)
def test_shell_guards(script: Path) -> None:
    """F-C-008, F-C-009, F-C-013, F-C-019, F-C-021, F-C-067, F-C-070, F-C-073:
    strict mode, no shared or random GRASS state, no wildcard removal."""
    text = script.read_text()
    assert "set -euo pipefail" in text
    assert "trap " in text and " EXIT" in text
    for banned in ("$RANDOM", "g.mremove", "sol_data", "GISDBASE", "GISRC", "rm -rf"):
        assert banned not in text, banned
    assert not re.search(r'g\.remove[^\n]*"\*"', text)
    assert "r.sun.mp" not in text  # F-C-068


@pytest.mark.parametrize("script", SCRIPTS, ids=lambda p: p.name)
def test_bash_syntax(script: Path) -> None:
    if shutil.which("bash") is None:
        pytest.skip("no bash")
    subprocess.run(["bash", "-n", str(script)], check=True)


@pytest.mark.parametrize("script", SCRIPTS, ids=lambda p: p.name)
def test_usage_error_without_arguments(script: Path) -> None:
    """F-C-072: missing arguments are an error, not an empty r.sun value."""
    if shutil.which("bash") is None:
        pytest.skip("no bash")
    res = subprocess.run(["bash", str(script)], capture_output=True, text=True)
    assert res.returncode == 64
    assert "usage" in res.stderr


@pytest.fixture
def captured(monkeypatch: pytest.MonkeyPatch) -> list[list[str]]:
    calls: list[list[str]] = []
    monkeypatch.setattr(task_cli, "_run", lambda cmd: calls.append(list(cmd)) or 0)
    return calls


def test_grass_command_uses_a_temporary_project(captured, tmp_path: Path) -> None:
    dem = tmp_path / "dem.tif"
    assert (
        task_cli.main(
            ["rsun-prep", "--dem", str(dem), "--slope", "s.tif", "--aspect", "a.tif"]
        )
        == 0
    )
    (cmd,) = captured
    assert cmd[:3] == ["grass", "--tmp-project", str(dem)]
    assert cmd[3:7] == ["--exec", "bash", "-euo", "pipefail"]
    assert Path(cmd[7]) == task_cli.TASKS_DIR / "rsun_prep.sh"
    assert cmd[8:] == [
        str(dem),
        str(Path("s.tif").absolute()),
        str(Path("a.tif").absolute()),
    ]


def test_rsun_day_arguments(captured) -> None:
    argv = ["rsun-day", "--dem", "d.tif", "--slope", "s.tif", "--aspect", "a.tif"]
    argv += ["-d", "151", "-s", "0.25", "-l", "1.9", "-a", "0.2", "-n", "2"]
    argv += ["--total", "t.tif", "--hours", "h.tif"]
    argv += ["--beam", "b.tif", "--diffuse", "df.tif"]
    assert task_cli.main(argv) == 0
    (cmd,) = captured
    body = cmd[8:]
    assert body[3:8] == ["151", "0.25", "1.9", "0.2", "2"]
    assert [Path(p).name for p in body[8:]] == ["t.tif", "h.tif", "b.tif", "df.tif"]


def test_rsun_day_with_flat_output(captured) -> None:
    argv = ["rsun-day", "--dem", "d.tif", "--slope", "s.tif", "--aspect", "a.tif"]
    argv += ["-d", "1", "-s", "0.25", "-l", "1.9", "-a", "0.2"]
    argv += ["--total", "t.tif", "--hours", "h.tif", "--flat", "f.tif"]
    argv += ["--beam", "b.tif", "--diffuse", "df.tif"]
    assert task_cli.main(argv) == 0
    assert Path(captured[0][-1]).name == "f.tif"


@pytest.mark.parametrize(
    "bad", [["-d", "0"], ["-d", "366"], ["-s", "0"], ["-s", "25"], ["-s", "nan"]]
)
def test_rsun_day_validates(captured, bad: list[str]) -> None:
    argv = ["rsun-day", "--dem", "d", "--slope", "s", "--aspect", "a"]
    argv += ["-d", "1", "-s", "0.25", "-l", "1.9", "-a", "0.2", "--total", "t"]
    argv += ["--hours", "h", "--beam", "b", "--diffuse", "df", *bad]
    with pytest.raises(SystemExit):
        task_cli.main(argv)
    assert captured == []


def test_rsun_day_needs_beam_and_diffuse(captured) -> None:
    """SDR-009 A: S_topo is beam + diffuse, so every terrain run writes both."""
    argv = ["rsun-day", "--dem", "d", "--slope", "s", "--aspect", "a"]
    argv += ["-d", "1", "-s", "0.25", "-l", "1.9", "-a", "0.2", "--total", "t"]
    argv += ["--hours", "h"]
    with pytest.raises(SystemExit):
        task_cli.main(argv)
    assert captured == []


def test_rsun_day_script_writes_beam_and_diffuse() -> None:
    """The r.sun call of the terrain run names beam_rad and diff_rad outputs and
    the script exports them to the BEAM and DIFF arguments."""
    text = (task_cli.TASKS_DIR / "rsun_day.sh").read_text()
    call = text[text.index("r.sun elevation=dem aspect=aspect_dec") :]
    call = call[: call.index("export_map")]
    assert "beam_rad=beam_sun" in call and "diff_rad=diff_sun" in call
    assert 'export_map beam_sun "${beam_out}"' in text
    assert 'export_map diff_sun "${diff_out}"' in text


def test_rsum_groups(captured) -> None:
    argv = ["rsum", "--sum", "o1.tif", "a.tif", "b.tif", "--sum", "o2.tif", "c.tif"]
    assert task_cli.main(argv) == 0
    (cmd,) = captured
    assert cmd[2] == str(Path("a.tif").absolute())  # project from the first input
    names = [Path(p).name if p != "-o" else p for p in cmd[8:]]
    assert names == ["-o", "o1.tif", "a.tif", "b.tif", "-o", "o2.tif", "c.tif"]


def test_rsum_group_without_inputs(captured) -> None:
    assert task_cli.main(["rsum", "--sum", "o1.tif"]) == 64
    assert captured == []


def test_task_exit_status_is_the_scripts(monkeypatch, tmp_path: Path) -> None:
    fake = tmp_path / "grass"
    fake.write_text("#!/bin/sh\nexit 7\n")
    fake.chmod(0o755)
    monkeypatch.setenv("PATH", f"{tmp_path}:/usr/bin:/bin")
    argv = ["rsun-prep", "--dem", "d.tif", "--slope", "s.tif", "--aspect", "a.tif"]
    assert task_cli.main(argv) == 7


# --- EEMT tasks (driver functions monkeypatched) ---------------------------------


def fake_module(monkeypatch, name: str, **attrs) -> None:
    import types

    mod = types.ModuleType(name)
    for k, v in attrs.items():
        setattr(mod, k, v)
    monkeypatch.setitem(sys.modules, name, mod)


def test_eemt_month_calls_the_driver_and_moves_products(
    monkeypatch, tmp_path: Path
) -> None:
    calls = []

    def monthly(
        *, dem, solar_dir, daymet_dir, out_dir, year, month, twi=None, products
    ):
        calls.append((dem, solar_dir, daymet_dir, year, month, twi, tuple(products)))
        written = {}
        for p in products:
            f = out_dir / f"driver_named_{p}.tif"
            f.write_text(p)
            written[p] = f
        return written

    fake_module(monkeypatch, "eemt_workflow.drivers", monthly=monthly)
    monkeypatch.chdir(tmp_path)
    argv = ["eemt-month", "--dem", "_workflow/dem.tif", "--solar-dir", "."]
    argv += ["--daymet-dir", "daymet", "--twi", "terrain/twi.tif"]
    argv += ["--year", "2020", "--month", "5"]
    argv += ["--product", "EEMT_Trad", "eemt/EEMT_Trad_may_2020.tif"]
    argv += ["--product", "EEMT_Topo", "eemt/EEMT_Topo_may_2020.tif"]
    assert task_cli.main(argv) == 0
    (call,) = calls
    assert call == (
        Path("_workflow/dem.tif"),
        Path("."),
        Path("daymet"),
        2020,
        5,
        Path("terrain/twi.tif"),
        ("EEMT_Trad", "EEMT_Topo"),
    )
    assert (tmp_path / "eemt" / "EEMT_Topo_may_2020.tif").read_text() == "EEMT_Topo"
    assert sorted(p.name for p in (tmp_path / "eemt").iterdir()) == [
        "EEMT_Topo_may_2020.tif",
        "EEMT_Trad_may_2020.tif",
    ]


def test_eemt_month_fails_when_a_product_is_missing(monkeypatch, tmp_path) -> None:
    fake_module(monkeypatch, "eemt_workflow.drivers", monthly=lambda **kw: {})
    monkeypatch.chdir(tmp_path)
    argv = ["eemt-month", "--dem", "d", "--solar-dir", ".", "--daymet-dir", "x"]
    argv += ["--year", "2020", "--month", "1", "--product", "EEMT_Trad", "o/t.tif"]
    assert task_cli.main(argv) == 1
    assert not (tmp_path / "o" / "t.tif").exists()


def test_twi_task(monkeypatch, tmp_path: Path) -> None:
    calls = []

    def compute_twi(dem, out, *, workdir=None):
        calls.append((dem, out))
        out.write_text("twi")
        return out

    fake_module(monkeypatch, "eemt_workflow.twi", compute_twi=compute_twi)
    out = tmp_path / "terrain" / "twi.tif"
    assert task_cli.main(["twi", "--dem", "d.tif", "--out", str(out)]) == 0
    assert calls == [(Path("d.tif"), out)]


def fake_fetch(calls: list, *, elevation: bool = True):
    """A stand-in for eemt_workflow.daymet.fetch: writes the file and, like the
    single-pixel backend, elevation.nc next to it."""

    def fetch(var, year, bbox_lcc, out_path, *, backend="auto"):
        out_path = Path(out_path)
        calls.append((var, year, bbox_lcc, out_path))
        out_path.write_text(f"{var}{year}")
        if elevation:
            (out_path.parent / "elevation.nc").write_text(f"elev-{var}")
        return out_path

    return fetch


def fetch_argv(tmp_path: Path, *, elevation: bool) -> list[str]:
    argv = ["daymet-fetch", "--dem", "d.tif", "--year", "2020"]
    for v in ("tmax", "vp"):
        argv += ["--file", v, str(tmp_path / "daymet" / f"{v}_2020.nc")]
    if elevation:
        argv += ["--elevation", str(tmp_path / "daymet" / "elevation.nc")]
    return argv


def test_daymet_fetch_task(monkeypatch, tmp_path: Path) -> None:
    """Each variable is fetched into a private scratch directory and moved to its
    declared path; elevation.nc is kept only when the rule declares it."""
    from eemt_workflow import daymet

    calls: list = []
    monkeypatch.setattr(daymet, "fetch", fake_fetch(calls), raising=False)
    monkeypatch.setattr(task_cli, "dem_bbox_lcc", lambda dem: (1.0, 2.0, 3.0, 4.0))
    assert task_cli.main(fetch_argv(tmp_path, elevation=True)) == 0
    assert [(v, y, b) for v, y, b, _ in calls] == [
        ("tmax", 2020, (1.0, 2.0, 3.0, 4.0)),
        ("vp", 2020, (1.0, 2.0, 3.0, 4.0)),
    ]
    scratch = {p.parent for *_, p in calls}
    assert len(scratch) == 1 and not next(iter(scratch)).exists()
    out = tmp_path / "daymet"
    assert sorted(p.name for p in out.iterdir()) == [
        "elevation.nc",
        "tmax_2020.nc",
        "vp_2020.nc",
    ]
    assert (out / "vp_2020.nc").read_text() == "vp2020"


def test_daymet_fetch_without_elevation_leaves_none(monkeypatch, tmp_path) -> None:
    """A rule that does not declare elevation.nc never writes it (one producer)."""
    from eemt_workflow import daymet

    monkeypatch.setattr(daymet, "fetch", fake_fetch([]), raising=False)
    monkeypatch.setattr(task_cli, "dem_bbox_lcc", lambda dem: (1.0, 2.0, 3.0, 4.0))
    assert task_cli.main(fetch_argv(tmp_path, elevation=False)) == 0
    assert sorted(p.name for p in (tmp_path / "daymet").iterdir()) == [
        "tmax_2020.nc",
        "vp_2020.nc",
    ]


def test_daymet_fetch_fails_without_the_elevation_it_declares(
    monkeypatch, tmp_path: Path, capsys
) -> None:
    from eemt_workflow import daymet

    monkeypatch.setattr(daymet, "fetch", fake_fetch([], elevation=False), raising=False)
    monkeypatch.setattr(task_cli, "dem_bbox_lcc", lambda dem: (1.0, 2.0, 3.0, 4.0))
    assert task_cli.main(fetch_argv(tmp_path, elevation=True)) == 1
    assert "elevation.nc" in capsys.readouterr().err
    assert not (tmp_path / "daymet" / "elevation.nc").exists()


def test_daymet_fetch_refuses_early_when_no_elevation_can_come(
    monkeypatch, tmp_path: Path, capsys
) -> None:
    """Pipeline note 12 / SDR-046 A: a rule that declares elevation.nc for a window
    the single-pixel service cannot serve (16 x 16 + buffer cells -> Earthdata, no
    elevations) fails before downloading anything."""
    from eemt_workflow import daymet

    calls: list = []
    monkeypatch.setattr(daymet, "fetch", fake_fetch(calls), raising=False)
    x, y = daymet.cell_centres(daymet.Window(5600, 5615, 3950, 3965))
    box = (x[0] - 400, y[-1] - 400, x[-1] + 400, y[0] + 400)
    monkeypatch.setattr(task_cli, "dem_bbox_lcc", lambda dem: box)
    assert task_cli.main(fetch_argv(tmp_path, elevation=True)) == 1
    err = capsys.readouterr().err
    assert "elevation.nc" in err and "SDR-046" in err and "--daymet-dir" in err
    assert calls == []
    # the other years' rules (no --elevation) still fetch their variables
    assert task_cli.main(fetch_argv(tmp_path, elevation=False)) == 0
    assert len(calls) == 2


@pytest.mark.parametrize(
    "path",
    [
        "eemt/eemt/reemt.sh",
        "eemt/eemt/metget.sh",
        "eemt/eemt/twi.sh",
        "eemt/eemt/rsun.sh",
        "eemt/eemt/rsum.sh",
        "eemt/eemt/rsun_day.sh",
        "eemt/eemt/rsun_prep.sh",
        "eemt/eemt/Tiff.py",
        "eemt/eemt/parser.py",
        "eemt/eemt/read_meta.py",
        "eemt/eemt/tiffparser.py",
        "eemt/eemt/__pycache__",
    ],
)
def test_legacy_eemt_files_are_gone(path: str) -> None:
    """F-C-042, F-C-043, F-C-048, F-C-052, F-C-053, F-C-055, F-C-056, F-C-067,
    F-C-068, F-C-070..F-C-080, F-C-083, F-C-084, F-C-088: replaced by the generator,
    eemt-task and the drivers; no r.mapcalc arithmetic is left."""
    assert not (Path(__file__).resolve().parents[2] / path).exists()


# --- the worker checks it runs the manager's code (F-C-546) ------------------------


def _rsun_day_argv() -> list[str]:
    argv = ["rsun-day", "--dem", "d.tif", "--slope", "s.tif", "--aspect", "a.tif"]
    argv += ["-d", "1", "-s", "0.25", "-l", "1.9", "-a", "0.2"]
    return argv + [
        "--total",
        "t.tif",
        "--hours",
        "h.tif",
        "--beam",
        "b",
        "--diffuse",
        "f",
    ]


def test_expect_code_mismatch_refuses_before_running(captured, capsys) -> None:
    """F-C-546: a task whose own code version (eemt sources + toolchain lock) is not
    the manager's exits non-zero before it computes anything, so a worker with
    another eemt-task or GRASS build cannot add rasters to the tree."""
    from eemt_workflow import provenance

    argv = _rsun_day_argv()
    other = "0" * 64
    rc = task_cli.main([argv[0], "--expect-code", other, *argv[1:]])
    assert rc == task_cli.EXIT_CODE_MISMATCH != 0
    assert captured == []
    err = capsys.readouterr().err
    assert other in err
    assert provenance.code_digest(provenance.code_version()) in err


def test_expect_code_match_runs(captured) -> None:
    from eemt_workflow import provenance

    argv = _rsun_day_argv()
    own = provenance.code_digest(provenance.code_version())
    assert task_cli.main([argv[0], "--expect-code", own, *argv[1:]]) == 0
    assert len(captured) == 1


@pytest.mark.parametrize(
    "task", ["rsun-prep", "rsun-day", "rsum", "twi", "daymet-fetch", "eemt-month"]
)
def test_every_task_accepts_expect_code(task: str) -> None:
    parser = task_cli.build_parser()
    sub = parser._subparsers._group_actions[0].choices[task]  # type: ignore[union-attr]
    assert "--expect-code" in sub._option_string_actions
