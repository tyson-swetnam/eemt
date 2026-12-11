# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""The Daymet diagnostic scripts/test_daymet_access.py (not a pytest module). Network
access is replaced by the fake single-pixel service of test_daymet_io.py."""

from __future__ import annotations

import importlib.util
import sys
from pathlib import Path
from types import ModuleType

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


def test_access_diagnostic_is_not_a_test_module() -> None:
    """F-C-253, F-C-256: no test_* functions for pytest to collect; no netrc reading
    or printing."""
    text = ACCESS.read_text()
    assert "def test_" not in text
    assert "import netrc" not in text and ".netrc" not in text


def test_access_offline_files(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    """F-C-251, F-C-255, F-C-260: the file check passes on the fixture and fails on an
    empty directory or a broken file; nothing checked is a failure; exit status 1."""
    acc = _load(ACCESS)
    assert acc.main(["--offline", "--daymet-dir", str(FIX)]) == 0
    assert "PASS files (4)" in capsys.readouterr().out
    assert acc.main(["--offline", "--daymet-dir", str(tmp_path)]) == 1
    assert acc.main(["--offline"]) == 1
    (tmp_path / "vp_2020.nc").write_bytes(b"broken")
    assert acc.main(["--offline", "--daymet-dir", str(tmp_path)]) == 1
    assert "FAIL" in capsys.readouterr().out


def test_access_single_pixel_check(monkeypatch: pytest.MonkeyPatch) -> None:
    """F-C-252: the single-pixel check reads 365 data rows of the requested cell
    (the six header lines are not days) and validates the values."""
    acc = _load(ACCESS)
    fake = IO._FakeSinglePixel()
    real = D.fetch
    monkeypatch.setattr(
        acc.D, "fetch", lambda *a, **k: real(*a, **{**k, "session": fake})
    )
    assert acc.check_backend("single-pixel", 35.8057, -106.6264, 2020) == []
    assert len(fake.calls) == 1  # one cell, all four variables from one response
