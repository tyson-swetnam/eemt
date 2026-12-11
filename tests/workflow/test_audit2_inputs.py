# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""Inputs the EEMT drivers must refuse (closing audit part 2).

* F-C-571: a DEM in a geographic or non-metre CRS. The Horn gradient (northness,
  NPP_topo) and the TWI catchment area take the cell size as metres; on a 10 m DEM in
  EPSG:4326 every slope was about 90 degrees and the run exited 0.
* F-C-572: Daymet files or elevation.nc that cover only part of the DEM. The
  uncovered cells became NaN and the run exited 0 with "finite values on the valid
  DEM" in its report.
* F-C-573: no elevation.nc with the default --zref-source daymet: an uncaught
  FileNotFoundError left the provenance record at "running", and the message
  recommended the single-pixel backend even for windows it cannot serve.

Run on sol/examples/mcn_10m.tif (EPSG:26913) with the committed 2020 Daymet fixture,
synthetic monthly solar sums and a synthetic TWI. Needs GDAL and netCDF4 (workflow
image), hence the grass marker.
"""

from __future__ import annotations

import json
import shutil
from pathlib import Path

import numpy as np
import pytest

pytestmark = pytest.mark.grass

pytest.importorskip("osgeo.gdal")
pytest.importorskip("netCDF4")

from osgeo import gdal  # noqa: E402

from eemt_core.aggregate import monthly_sum  # noqa: E402
from eemt_workflow import daymet as D  # noqa: E402
from eemt_workflow import drivers as DR  # noqa: E402
from eemt_workflow import layout  # noqa: E402
from eemt_workflow import raster as R  # noqa: E402
from eemt_workflow import twi as T  # noqa: E402

REPO = Path(__file__).resolve().parents[2]
MCN = REPO / "sol" / "examples" / "mcn_10m.tif"
FIX = REPO / "tests" / "fixtures" / "daymet"
YEAR = 2020


def _solar(root: Path, grid: R.Grid) -> None:
    """Synthetic monthly beam/diffuse/flat sums on ``grid`` (leap year: 2020)."""
    rr, cc = np.mgrid[0 : grid.rows, 0 : grid.cols].astype(np.float64)
    doy = np.arange(1, 366, dtype=np.float64)[:, None, None]
    flat = 4500.0 + 3000.0 * np.sin(2 * np.pi * (doy - 80) / 365) + 0.0 * rr
    topo = flat * (0.8 + 0.4 * cc / (grid.cols - 1))
    for kind, a in (("beam", 0.8 * topo), ("diffuse", 0.2 * topo), ("flat", flat)):
        for m in range(1, 13):
            path = root / layout.solar_monthly(kind, m, leap=True)
            R.write(path, monthly_sum(2, a.astype(np.float32), m), grid)


def _tree(tmp: Path, dem: Path) -> dict[str, Path]:
    _, g = R.read(dem)
    _solar(tmp / "solar", g)
    rr, cc = np.mgrid[0 : g.rows, 0 : g.cols].astype(np.float64)
    R.write(tmp / "twi.tif", 4.0 + 6.0 * ((rr * 7 + cc * 3) % 11) / 10.0, g)
    return {"dem": dem, "solar": tmp / "solar", "twi": tmp / "twi.tif"}


@pytest.fixture(scope="module")
def utm(tmp_path_factory: pytest.TempPathFactory) -> dict[str, Path]:
    if not MCN.exists():
        pytest.skip("mcn_10m.tif missing")
    return _tree(tmp_path_factory.mktemp("utm"), MCN)


@pytest.fixture(scope="module")
def geographic(tmp_path_factory: pytest.TempPathFactory) -> dict[str, Path]:
    if not MCN.exists():
        pytest.skip("mcn_10m.tif missing")
    tmp = tmp_path_factory.mktemp("geo")
    gdal.UseExceptions()
    gdal.Warp(str(tmp / "dem.tif"), str(MCN), dstSRS="EPSG:4326", resampleAlg="near")
    return _tree(tmp, tmp / "dem.tif")


@pytest.fixture(scope="module")
def us_feet(tmp_path_factory: pytest.TempPathFactory) -> dict[str, Path]:
    """mcn_10m reprojected to a projected CRS in international feet (EPSG:2223)."""
    if not MCN.exists():
        pytest.skip("mcn_10m.tif missing")
    tmp = tmp_path_factory.mktemp("ft")
    gdal.UseExceptions()
    gdal.Warp(str(tmp / "dem.tif"), str(MCN), dstSRS="EPSG:2223", resampleAlg="near")
    return _tree(tmp, tmp / "dem.tif")


def _main(inp: dict[str, Path], daymet: Path, out: Path, *extra: str) -> int:
    argv = [
        "--dem",
        str(inp["dem"]),
        "--solar-dir",
        str(inp["solar"]),
        "--daymet-dir",
        str(daymet),
        "--output-dir",
        str(out),
        "--year",
        str(YEAR),
        "--twi",
        str(inp["twi"]),
        "--mode",
        "monthly",
        *extra,
    ]
    return DR.cli_main(argv, prog="t", description="t", default_mode="monthly")


# ------------------------------------------------------------------------ F-C-571


@pytest.mark.parametrize(
    ("crs", "expect"),
    [
        ("EPSG:26913", None),
        ("EPSG:32612", None),
        ("EPSG:26913+5703", None),  # NAD83 / UTM 13N + NAVD88 height (m)
        ("EPSG:4326", "geographic"),
        ("EPSG:4269", "geographic"),
        ("EPSG:2223", "horizontal units of foot (0.3048 m)"),  # international ft
        ("EPSG:2229", "horizontal units of US survey foot (0.304801 m)"),  # ftUS
        ("EPSG:26913+6360", "vertical units"),  # + NAVD88 height (ftUS)
    ],
)
def test_metre_crs_problem(crs: str, expect: str | None) -> None:
    got = R.metre_crs_problem(R.crs_wkt(crs))
    if expect is None:
        assert got is None
    else:
        assert got is not None and expect in got, got


def test_metre_crs_problem_without_crs() -> None:
    assert R.metre_crs_problem("") == "has no coordinate reference system"


def _no_outputs(out: Path) -> None:
    assert not (out / "eemt").exists()
    assert not (out / f"eemt_provenance_{YEAR}.json").exists()
    assert not (out / "inputs").exists()


@pytest.mark.parametrize("which", ["geographic", "us_feet"])
def test_run_year_refuses_non_metre_dem(
    which: str,
    request: pytest.FixtureRequest,
    tmp_path: Path,
    capsys: pytest.CaptureFixture[str],
) -> None:
    """F-C-571: before the fix the geographic DEM ran to exit 0 (median slope
    90 deg, annual EEMT_Topo 19.05 vs 18.36 MJ m-2 on UTM). Now: exit 4, a clear
    error, nothing written (no TWI, no outputs, no provenance)."""
    inp = request.getfixturevalue(which)
    out = tmp_path / "o"
    rc = _main(inp, FIX, out)
    assert rc == 4
    assert rc == DR.EXIT_BAD_INPUT
    err = capsys.readouterr().out
    assert "ERROR: 2020: DEM" in err and "projected CRS in metres" in err
    _no_outputs(out)


def test_run_year_refuses_before_computing_the_twi(
    geographic: dict[str, Path],
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """Without --twi the run would compute one from the DEM first: refused before."""
    called = []
    monkeypatch.setattr(T, "ensure_twi", lambda *a, **k: called.append(a))
    argv = [
        "--dem",
        str(geographic["dem"]),
        "--solar-dir",
        str(geographic["solar"]),
        "--daymet-dir",
        str(FIX),
        "--output-dir",
        str(tmp_path / "o"),
        "--year",
        str(YEAR),
    ]
    assert DR.cli_main(argv, prog="t", description="t", default_mode="monthly") == 4
    assert called == []


@pytest.mark.parametrize("which", ["geographic", "us_feet"])
def test_file_source_and_monthly_refuse_non_metre_dem(
    which: str, request: pytest.FixtureRequest, tmp_path: Path
) -> None:
    inp = request.getfixturevalue(which)
    with pytest.raises(R.CrsError, match="projected CRS in metres"):
        DR.FileSource(inp["dem"], inp["solar"], FIX, twi=inp["twi"])
    with pytest.raises(R.CrsError):
        DR.monthly(
            dem=inp["dem"],
            solar_dir=inp["solar"],
            daymet_dir=FIX,
            out_dir=tmp_path,
            year=YEAR,
            month=7,
            twi=inp["twi"],
        )


def test_twi_refuses_non_metre_dem(
    geographic: dict[str, Path],
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
) -> None:
    """F-C-571: the TWI used degrees as metres (ln(a) shifted by about ln(1e-5))."""

    def no_grass(*a: object, **k: object) -> None:
        raise AssertionError("GRASS must not run for a refused DEM")

    monkeypatch.setattr(T, "accumulation", no_grass)
    with pytest.raises(R.CrsError, match="geographic"):
        T.compute_twi(geographic["dem"], tmp_path / "twi.tif")
    z, g = R.read(geographic["dem"])
    with pytest.raises(R.CrsError):
        T.twi_from_accumulation(np.ones_like(z), z, g)
    rc = T.main(["--dem", str(geographic["dem"]), "--out", str(tmp_path / "t.tif")])
    assert rc == 2
    assert "ERROR:" in capsys.readouterr().err
    assert not (tmp_path / "t.tif").exists()


# ------------------------------------------------------------------------ F-C-572


def _partial_dir(tmp: Path, *, crop: str) -> Path:
    """The fixture directory with one file cut to the western 4 of its 7 columns:
    ``crop`` = ``elevation`` (the state download() leaves when a single-pixel
    directory is re-fetched for a larger window with earthdata) or a variable."""
    d = tmp / f"daymet-{crop}"
    shutil.copytree(FIX, d)
    if crop == "elevation":
        e, x, y = D.read_elevation(FIX)
        (d / "elevation.nc").unlink()
        D.write_elevation(d / "elevation.nc", x[:4], y, e[:, :4], source="test crop")
    else:
        dd = D.read(FIX / f"{crop}_{YEAR}.nc", crop)
        (d / f"{crop}_{YEAR}.nc").unlink()
        D.write_netcdf(
            d / f"{crop}_{YEAR}.nc",
            crop,
            YEAR,
            dd.x[:4],
            dd.y,
            dd.values[:, :, :4],
            source="test crop",
        )
    return d


@pytest.mark.parametrize(
    ("crop", "named"),
    [("elevation", "elevation.nc"), ("tmin", "tmin_2020.nc"), ("prcp", "prcp_2020.nc")],
)
def test_partial_daymet_coverage_is_refused(
    utm: dict[str, Path],
    tmp_path: Path,
    capsys: pytest.CaptureFixture[str],
    crop: str,
    named: str,
) -> None:
    """F-C-572: before the fix the elevation crop ran to exit 0 with EEMT_Trad
    finite on 31023 of 48016 valid cells and "all passed: ... finite values on the
    valid DEM". Now: exit 4 naming the file and the count, no product written and no
    provenance record (a refusal writes nothing, like the DEM refusal)."""
    daymet = _partial_dir(tmp_path, crop=crop)
    out = tmp_path / "o"
    assert _main(utm, daymet, out) == 4
    text = capsys.readouterr().out
    assert named in text and "does not cover" in text and "valid DEM cells" in text
    if crop == "elevation":  # the audit's count: 48016 - 31023 uncovered
        assert "does not cover 16993 of 48016 valid DEM cells" in text
    assert not (out / "eemt").exists()
    assert not (out / f"eemt_provenance_{YEAR}.json").exists()


@pytest.mark.parametrize("skip", [False, True])
def test_refused_year_reruns_once_the_input_is_fixed(
    utm: dict[str, Path],
    tmp_path: Path,
    capsys: pytest.CaptureFixture[str],
    skip: bool,
) -> None:
    """The retry the refusal recommends must work: fetch the full files into the
    same Daymet directory and re-run into the same output directory (the runners do
    this with --skip-existing). Before the fix the refusal left a provenance record
    with status failed-input and the retry failed with exit 3, "outputs for 2020 ...
    were made with different inputs", although no output existed."""
    daymet = _partial_dir(tmp_path, crop="elevation")
    out = tmp_path / "o"
    assert _main(utm, daymet, out) == 4
    shutil.rmtree(daymet)
    shutil.copytree(FIX, daymet)
    capsys.readouterr()
    extra = ("--skip-existing",) if skip else ()
    assert _main(utm, daymet, out, *extra) == 0, capsys.readouterr().out
    prov = json.loads((out / f"eemt_provenance_{YEAR}.json").read_text())
    assert prov["status"] == "complete"


def test_refusal_keeps_the_record_of_existing_outputs(
    utm: dict[str, Path], tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    """A refused --force recompute leaves the complete outputs and their record as
    they were, so the next run with the original inputs is still up to date."""
    daymet = tmp_path / "daymet"
    shutil.copytree(FIX, daymet)
    out = tmp_path / "o"
    assert _main(utm, daymet, out) == 0
    record = out / f"eemt_provenance_{YEAR}.json"
    before = record.read_text()
    partial = _partial_dir(tmp_path, crop="tmin")
    assert _main(utm, partial, out) == 3  # other inputs, no --force
    assert _main(utm, partial, out, "--force") == 4
    assert record.read_text() == before
    capsys.readouterr()
    assert _main(utm, daymet, out, "--skip-existing") == 0
    assert "up to date" in capsys.readouterr().out


def test_monthly_task_refuses_partial_coverage(
    utm: dict[str, Path], tmp_path: Path
) -> None:
    """The pipeline's eemt-month task (drivers.monthly) refuses too."""
    daymet = _partial_dir(tmp_path, crop="elevation")
    with pytest.raises(DR.InputError, match="elevation.nc .* does not cover"):
        DR.monthly(
            dem=utm["dem"],
            solar_dir=utm["solar"],
            daymet_dir=daymet,
            out_dir=tmp_path / "o",
            year=YEAR,
            month=7,
            twi=utm["twi"],
        )
    assert not (tmp_path / "o").exists()


def test_full_coverage_runs_and_report_states_its_checks(
    utm: dict[str, Path], tmp_path: Path
) -> None:
    src = DR.FileSource(utm["dem"], utm["solar"], FIX, twi=utm["twi"])
    st = DR.CANONICAL.prepare(src, DR.Params())
    assert DR.check_coverage(src, st, YEAR) == []
    out = tmp_path / "o"
    assert _main(utm, FIX, out) == 0
    report = (out / f"eemt_report_{YEAR}.txt").read_text()
    assert "finite values on the valid DEM" not in report
    assert "cover every valid DEM cell" in report
    assert "EEMT_Trad finite on every valid DEM cell" in report
    assert "annual EEMT_Topo is NaN on" in report
    valid = np.isfinite(src.dem()) & (src.dem() > 0)
    trad, _ = R.read(out / "eemt" / f"EEMT_Trad_jul_{YEAR}.tif")
    assert np.isfinite(trad[valid]).all()


def test_trad_nan_on_a_valid_cell_fails_the_checks(
    utm: dict[str, Path], tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """A NaN EEMT_Trad on a valid cell (a missing input there) is a failed check
    (exit 2), not "all passed"."""

    class Hole(DR.Canonical):
        def outputs(self, *a, **k):  # type: ignore[no-untyped-def]
            out = dict(super().outputs(*a, **k))
            for key in ("EEMT_Trad", "E_PPT_Trad", "E_BIO_Trad"):
                v = np.array(out[key], dtype=np.float64, copy=True)
                v[100:102, 100:103] = np.nan
                out[key] = v
            return out

    monkeypatch.setattr(DR, "CANONICAL", Hole())
    out = tmp_path / "o"
    assert _main(utm, FIX, out) == 2
    report = (out / f"eemt_report_{YEAR}.txt").read_text()
    assert "FAIL jan: EEMT_Trad NaN on 6 of" in report


# ------------------------------------------------------------------------ F-C-573


def test_missing_elevation_is_refused_with_working_options(
    utm: dict[str, Path], tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    """F-C-573: no elevation.nc with --zref-source daymet. Before: an uncaught
    FileNotFoundError recommending the single-pixel backend, provenance left at
    "running". Now: exit 4 before anything is written, naming the options that work;
    --zref-source dem-block-mean runs."""
    d = tmp_path / "daymet"
    shutil.copytree(FIX, d)
    (d / "elevation.nc").unlink()
    out = tmp_path / "o"
    assert _main(utm, d, out) == 4
    text = capsys.readouterr().out
    assert "--zref-source dem-block-mean" in text
    assert "EEMT_ZREF_SOURCE=dem-block-mean" in text
    assert "at most 121 cells" in text
    _no_outputs(out)
    assert _main(utm, d, tmp_path / "b", "--zref-source", "dem-block-mean") == 0


def test_read_elevation_message_names_working_options(tmp_path: Path) -> None:
    with pytest.raises(FileNotFoundError) as exc:
        D.read_elevation(tmp_path)
    msg = str(exc.value)
    assert "at most 121 cells" in msg and "dem-block-mean" in msg
