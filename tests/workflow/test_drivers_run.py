# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""``eemt_workflow.drivers.run_year`` and ``cli_main``: one year end to end (outputs,
statistics, report, checks, provenance-checked reuse).

Run on a 40 x 50 crop of sol/examples/mcn_10m.tif with the committed Daymet fixture
(2020), a synthetic solar directory and a given TWI (no GRASS needed). Needs the GDAL
bindings and netCDF4 (workflow image).
"""

from __future__ import annotations

import csv
import json
from pathlib import Path

import numpy as np
import pytest

pytest.importorskip("osgeo.gdal")
pytest.importorskip("netCDF4")
pytestmark = pytest.mark.gdal

from eemt_core.aggregate import monthly_sum  # noqa: E402
from eemt_core.calendar import is_leap_year  # noqa: E402
from eemt_workflow import drivers as DR  # noqa: E402
from eemt_workflow import layout  # noqa: E402
from eemt_workflow import raster as R  # noqa: E402


def _solar_month(root: Path, kind: str, year: int, month: int) -> Path:
    """Monthly solar sum in the layout table (leap years: monthly_leap)."""
    return Path(root) / layout.solar_monthly(kind, month, leap=bool(is_leap_year(year)))


def _solar_day(root: Path, kind: str, day: int) -> Path:
    return Path(root) / layout.solar_daily(kind, day)


REPO = Path(__file__).resolve().parents[2]
MCN = REPO / "sol" / "examples" / "mcn_10m.tif"
FIX = REPO / "tests" / "fixtures" / "daymet"


def _main(argv: list[str], mode: str = "monthly") -> int:
    return DR.cli_main(argv, prog="t", description="t", default_mode=mode)


@pytest.fixture(scope="module")
def inputs(tmp_path_factory: pytest.TempPathFactory) -> dict[str, Path]:
    if not MCN.exists():
        pytest.skip("mcn_10m.tif missing")
    tmp = tmp_path_factory.mktemp("cli")
    dem, g = R.read(MCN)
    r0, c0 = 80, 90
    sub = dem[r0 : r0 + 40, c0 : c0 + 50]
    x0, dx, _, y0, _, dy = g.transform
    gs = R.Grid((x0 + c0 * dx, dx, 0.0, y0 + r0 * dy, 0.0, dy), sub.shape, g.crs_wkt)
    R.write(tmp / "dem.tif", sub, gs)
    rr, cc = np.mgrid[0:40, 0:50].astype(np.float64)
    doy = np.arange(1, 366, dtype=np.float64)[:, None, None]
    flat = 4500.0 + 3000.0 * np.sin(2 * np.pi * (doy - 80) / 365) + 0.0 * rr
    topo = flat * (0.8 + 0.4 * cc / 49.0) * (1.0 - 0.1 * rr / 39.0)
    # pipeline layout: S_topo = beam_sun + diff_sun (SDR-009 A)
    parts = {"beam": 0.8 * topo, "diffuse": 0.2 * topo}
    solar = tmp / "solar"
    for kind, a in parts.items():
        for d in range(1, 366):
            R.write(_solar_day(solar, kind, d), a[d - 1], gs)
        for m in range(1, 13):
            R.write(
                _solar_month(solar, kind, 2020, m),
                monthly_sum(2, a.astype(np.float32), m),
                gs,
            )
    for m in range(1, 13):
        R.write(
            _solar_month(solar, "flat", 2020, m),
            monthly_sum(2, flat.astype(np.float32), m),
            gs,
        )
    R.write(tmp / "twi.tif", 4.0 + 6.0 * ((rr * 7 + cc * 3) % 11) / 10.0, gs)
    return {"dem": tmp / "dem.tif", "solar": solar, "twi": tmp / "twi.tif", "tmp": tmp}


def _args(inp: dict[str, Path], out: Path, *extra: str) -> list[str]:
    return [
        "--dem",
        str(inp["dem"]),
        "--solar-dir",
        str(inp["solar"]),
        "--daymet-dir",
        str(FIX),
        "--output-dir",
        str(out),
        "--year",
        "2020",
        "--twi",
        str(inp["twi"]),
        "--quiet",
        *extra,
    ]


def test_required_paths(capsys: pytest.CaptureFixture[str]) -> None:
    with pytest.raises(SystemExit) as exc:
        _main(["--year", "2020"])
    assert exc.value.code == 2
    assert "--dem" in capsys.readouterr().err


@pytest.mark.parametrize("flag", ["--per-year-output", "--keep-cache"])
def test_removed_flags_explain(
    inputs: dict[str, Path], tmp_path: Path, flag: str
) -> None:
    with pytest.raises(SystemExit, match="removed"):
        _main(_args(inputs, tmp_path / "o", flag))


def test_monthly_run_outputs_and_report(
    inputs: dict[str, Path], tmp_path: Path
) -> None:
    """Outputs, CSV units and decimals (SDR-040 A; F-C-153, F-C-196, F-C-197,
    F-C-259), a dataset-neutral report (F-C-158), provenance record."""
    out = tmp_path / "m"
    assert _main(_args(inputs, out, "--label", "crop")) == 0
    for k in ("EEMT_Trad", "EEMT_Topo"):
        for mon in layout.MONTHS:
            assert (out / "eemt" / f"{k}_{mon}_2020.tif").exists()
    with open(out / "monthly_stats_2020.csv") as f:
        rows = list(csv.DictReader(f))
    assert len(rows) == 12 and rows[6]["month"] == "jul"
    assert "e_ppt_trad_mean_MJ_m2" in rows[0] and "t_mean_topo_degC" in rows[0]
    assert all(len(r["e_bio_trad_mean_MJ_m2"].split(".")[1]) >= 2 for r in rows)
    assert any(r["t_mean_topo_degC"] != r["t_mean_loc_degC"] for r in rows)
    report = (out / "eemt_report_2020.txt").read_text()
    assert "Gordon" not in report and "UTM 13N" not in report and "crop" in report
    assert "Lean" not in report
    prov = json.loads((out / "eemt_provenance_2020.json").read_text())
    assert prov["status"] == "complete" and prov["mode"] == "monthly"
    assert prov["params"]["lapse_rate"] == 0.00649


def test_skip_existing_and_provenance_refusal(
    inputs: dict[str, Path], tmp_path: Path
) -> None:
    """F-C-175, F-C-194, F-C-236, F-C-248 (critique: caches): a run reuses outputs
    only with identical provenance; other parameters or unknown outputs are refused
    (exit 3) instead of being mixed; --force recomputes."""
    out = tmp_path / "p"
    assert _main(_args(inputs, out)) == 0
    tif = out / "eemt" / "EEMT_Trad_jul_2020.tif"
    t0 = tif.stat().st_mtime_ns
    assert _main(_args(inputs, out, "--skip-existing")) == 0
    assert tif.stat().st_mtime_ns == t0
    assert _main(_args(inputs, out, "--lapse-rate", "0.0065")) == 3
    assert tif.stat().st_mtime_ns == t0
    assert _main(_args(inputs, out, "--lapse-rate", "0.0065", "--force")) == 0
    assert tif.stat().st_mtime_ns != t0
    stale = tmp_path / "stale"
    (stale / "eemt").mkdir(parents=True)
    (stale / "eemt" / "EEMT_Trad_jan_2020.tif").write_bytes(b"legacy output")
    assert _main(_args(inputs, stale)) == 3


def test_solar_digest_sees_recomputed_rasters_of_equal_size(tmp_path: Path) -> None:
    """Review should_fix (caches): a solar tree without a provenance sidecar (as the
    pipeline's) whose raster is recomputed with the same size is a different input;
    the pipeline's eemt-provenance.json is part of the digest when present."""
    import os

    solar = tmp_path / "s"
    for m in range(1, 13):
        for kind in ("beam", "diffuse", "flat"):
            f = _solar_month(solar, kind, 2019, m)
            f.parent.mkdir(parents=True, exist_ok=True)
            f.write_bytes(b"A" * 64)
            os.utime(f, ns=(1_000_000_000, 1_000_000_000))
    a = DR._solar_digest(solar, 2019, "monthly")
    assert a == DR._solar_digest(solar, 2019, "monthly")
    f = _solar_month(solar, "beam", 2019, 7)
    f.write_bytes(b"B" * 64)  # recomputed: same size, new content and mtime
    os.utime(f, ns=(2_000_000_000, 2_000_000_000))
    b = DR._solar_digest(solar, 2019, "monthly")
    assert b["files_sha256"] != a["files_sha256"]
    (solar / "eemt-provenance.json").write_text('{"linke": 1.9}')
    c = DR._solar_digest(solar, 2019, "monthly")
    assert c["sidecars"] == {"eemt-provenance.json": {"linke": 1.9}}
    assert c != b


def test_negative_penman_holes_are_reported(
    inputs: dict[str, Path], tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """Review should_fix: Budyko AET NaN where Penman PET < 0 (VPD < 0; open owner
    decision) leaves EEMT_TOPO holes that the checks did not see. The report counts
    them on a WARN line; the exit status stays 0 (no rule is approved)."""
    assert _main(_args(inputs, tmp_path / "ok")) == 0
    report = (tmp_path / "ok" / "eemt_report_2020.txt").read_text()
    assert "  ok Penman PET < 0" in report and "on 0 valid cells" in report

    class NegativePet(DR.Canonical):
        def outputs(self, st, p, inp, rows):  # type: ignore[no-untyped-def]
            out = dict(super().outputs(st, p, inp, rows))
            if np.ndim(inp["prcp"]) == 2 and inp["n_days"] > 1:  # monthly basis
                for k in ("AET", "EEMT_Topo", "E_PPT_Topo"):
                    out[k] = out[k].copy()
                    out[k][5:7, 10:13] = np.nan
            return out

    monkeypatch.setattr(DR, "CANONICAL", NegativePet())
    assert _main(_args(inputs, tmp_path / "neg")) == 0
    report = (tmp_path / "neg" / "eemt_report_2020.txt").read_text()
    assert "  WARN Penman PET < 0" in report
    assert "on 6 valid cells (72 cell-months)" in report


def test_failed_check_sets_exit_status(
    inputs: dict[str, Path], tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """F-C-151, F-C-152: a failing check changes the exit status (2)."""

    class Broken(DR.Canonical):
        def outputs(self, *a, **k):  # type: ignore[no-untyped-def]
            out = dict(super().outputs(*a, **k))
            out["E_PPT_Trad"] = out["E_PPT_Trad"] - 1.0
            return out

    monkeypatch.setattr(DR, "CANONICAL", Broken())
    assert _main(_args(inputs, tmp_path / "b")) == 2
    report = (tmp_path / "b" / "eemt_report_2020.txt").read_text()
    assert "FAIL" in report


def test_daily_output_matches_driver(inputs: dict[str, Path], tmp_path: Path) -> None:
    """The CLI writes what drivers.daily_arrays computes (no other arithmetic)."""
    out = tmp_path / "d"
    assert _main(_args(inputs, out), mode="daily") == 0
    src = DR.FileSource(inputs["dem"], inputs["solar"], FIX, twi=inputs["twi"])
    ((_, arrays),) = DR.daily_arrays(src, 2020, months=[3])
    got, _ = R.read(out / "eemt" / "EEMT_Topo_mar_2020.tif")
    np.testing.assert_allclose(
        got, arrays["EEMT_Topo"].astype(np.float32), rtol=0, atol=0, equal_nan=True
    )
