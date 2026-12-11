# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""Daymet download scripts: scripts/download_seaz_daymet.py and
pinaleno/scripts/download_pinaleno_daymet.py, thin CLIs over
eemt_workflow.daymet.download_main. Network access is replaced by the fake
single-pixel service of test_daymet_io.py."""

from __future__ import annotations

import importlib.util
import sys
from pathlib import Path
from types import ModuleType

import numpy as np
import pytest

pytest.importorskip("netCDF4")
pytest.importorskip("osgeo.gdal")
pytestmark = pytest.mark.gdal

from eemt_workflow import daymet as D  # noqa: E402

sys.path.insert(0, str(Path(__file__).resolve().parent))
import test_daymet_io as IO  # noqa: E402

REPO = Path(__file__).resolve().parents[2]
FIX = REPO / "tests" / "fixtures" / "daymet"
MCN = REPO / "sol" / "examples" / "mcn_10m.tif"
SEAZ = REPO / "scripts" / "download_seaz_daymet.py"
PIN = REPO / "pinaleno" / "scripts" / "download_pinaleno_daymet.py"
ACCESS = REPO / "scripts" / "test_daymet_access.py"


def _load(path: Path) -> ModuleType:
    spec = importlib.util.spec_from_file_location(path.stem + "_cli", path)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def test_download_scripts_are_thin() -> None:
    """F-C-216, F-C-237, F-C-250, F-C-228, F-C-263: no hard-wired paths, no grid
    constants of their own (x_last), no two-corner window, no curl/netrc."""
    for p in (SEAZ, PIN):
        text = p.read_text()
        assert "from eemt_workflow.daymet import download_main" in text
        for bad in ("/opt/", "/home/", "x_last", "--netrc", "curl", "gdaltransform"):
            assert bad not in text, (p, bad)


@pytest.mark.skipif(not MCN.exists(), reason="mcn_10m.tif missing")
def test_download_by_dem_reproduces_fixture(tmp_path: Path) -> None:
    """The window of mcn_10m (hull of the DEM boundary in LCC + 2 cells, SDR-064 A)
    is the fixture's 7 x 7 window; the files equal the fixture; a second run fetches
    nothing; a truncated file is fetched again (F-C-249)."""
    fake = IO._FakeSinglePixel()
    argv = ["--dem", str(MCN), "--out-dir", str(tmp_path), "--year", "2020"]
    assert D.download_main(argv, prog="t", session=fake) == 0
    assert len(fake.calls) == 49
    for v in D.VARIABLES:
        got, want = D.read(tmp_path / f"{v}_2020.nc"), D.read(FIX / f"{v}_2020.nc")
        np.testing.assert_allclose(got.values, want.values, atol=6e-3)
    assert D.download_main(argv, prog="t", session=fake) == 0
    assert len(fake.calls) == 49
    (tmp_path / "tmin_2020.nc").write_bytes(b"partial")
    assert D.download_main(argv, prog="t", session=fake) == 0
    assert D.read(tmp_path / "tmin_2020.nc").values.shape == (365, 7, 7)


def test_download_failure_sets_exit_status(tmp_path: Path) -> None:
    class Down:
        def get(self, *a, **k):  # type: ignore[no-untyped-def]
            raise ConnectionError("network down")

    argv = [
        "--bbox",
        "-106.63",
        "35.80",
        "-106.62",
        "35.81",
        "--out-dir",
        str(tmp_path),
        "--year",
        "2020",
        "--vars",
        "tmin",
        "prcp",
    ]
    import eemt_workflow.daymet as mod

    old = mod._time.sleep
    mod._time.sleep = lambda s: None
    try:
        assert D.download_main(argv, prog="t", session=Down()) == 1
    finally:
        mod._time.sleep = old
    assert not list(tmp_path.glob("*.nc"))


def test_download_scripts_parse(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    for p in (SEAZ, PIN):
        with pytest.raises(SystemExit):
            _load(p).main(["--help"])
        assert "--dem" in capsys.readouterr().out
