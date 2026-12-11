# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""notebooks/utilities/data_access.py: nodata-aware checks and the OpenTopography call.

No network: the HTTP client is replaced by a fake. The rasterio test runs where
rasterio is installed (the notebook environment).
"""

from __future__ import annotations

import importlib.util
import sys
import types
from pathlib import Path

import numpy as np
import pytest

ROOT = Path(__file__).resolve().parents[2]


@pytest.fixture(scope="module")
def da():
    spec = importlib.util.spec_from_file_location(
        "data_access", ROOT / "notebooks" / "utilities" / "data_access.py"
    )
    assert spec and spec.loader
    mod = importlib.util.module_from_spec(spec)
    sys.modules["data_access"] = mod  # dataclasses look the module up while loading
    try:
        spec.loader.exec_module(mod)
        yield mod
    finally:
        sys.modules.pop("data_access", None)


def test_coverage_counts_nodata_and_nan(da) -> None:
    """F-C-505, F-C-503: half the cells -9999 -> coverage 50 %, min not -9999, FAIL."""
    a = np.full((4, 4), 2500.0)
    a[:2] = -9999.0
    r = da.validate_dataset(a, "elevation", nodata=-9999.0)
    assert r["coverage_pct"] == 50.0
    assert r["min"] == 2500.0
    assert r["checks"]["coverage"] is False and r["passed"] is False
    b = np.full((4, 4), 2500.0)
    b[0, 0] = np.nan
    r = da.validate_dataset(b, "elevation", min_coverage_pct=90.0)
    assert r["valid_cells"] == 15 and r["passed"] is True


def test_nan_does_not_trigger_range_failures(da) -> None:
    """F-C-505: NaN cells are missing values, not 'unrealistic' or 'negative'."""
    t = np.array([2.0, 35.0, np.nan, 10.0])
    r = da.validate_dataset(t, "temperature", min_coverage_pct=50.0)
    assert r["out_of_range_cells"] == 0 and r["checks"]["plausible_range"] is True
    p = np.array([0.0, 4.0, np.nan, 40.0])
    assert da.validate_dataset(p, "precipitation", min_coverage_pct=50.0)["passed"]
    neg = np.array([0.0, -1.0, 3.0])
    assert (
        da.validate_dataset(neg, "precipitation")["checks"]["plausible_range"] is False
    )


def test_data_type_is_explicit(da) -> None:
    """F-C-506: the broken 'auto' detection is gone; the type must be named."""
    with pytest.raises(ValueError):
        da.validate_dataset(np.ones(3), "auto")


def test_opentopo_needs_a_key_before_any_request(da, monkeypatch) -> None:
    """F-C-504: without a key the call fails before contacting anything."""
    monkeypatch.delenv("OPENTOPOGRAPHY_API_KEY", raising=False)
    calls: list = []
    fake = types.SimpleNamespace(get=lambda *a, **k: calls.append((a, k)))
    monkeypatch.setitem(sys.modules, "requests", fake)
    with pytest.raises(da.DataAccessError, match="API key"):
        da.download_opentopo_dem((-110.2, 32.2, -110.0, 32.4), "unused.tif")
    assert calls == []


def test_opentopo_request_and_response_checks(da, monkeypatch, tmp_path) -> None:
    """F-C-504: the real globaldem endpoint with API_Key; a non-GeoTIFF answer is an
    error, a GeoTIFF is written."""
    seen: dict = {}

    def get(url, params, timeout):
        seen.update(url=url, params=params)
        body = seen.get("body", b"II*\x00rest")
        return types.SimpleNamespace(status_code=seen.get("status", 200), content=body)

    monkeypatch.setitem(sys.modules, "requests", types.SimpleNamespace(get=get))
    out = da.download_opentopo_dem(
        (-110.2, 32.2, -110.0, 32.4), tmp_path / "a" / "dem.tif", api_key="k123456"
    )
    assert seen["url"] == "https://portal.opentopography.org/API/globaldem"
    assert seen["params"]["API_Key"] == "k123456"
    assert seen["params"]["demtype"] == "SRTMGL1"
    assert (seen["params"]["west"], seen["params"]["north"]) == (-110.2, 32.4)
    assert out.read_bytes() == b"II*\x00rest"
    seen.update(status=401, body=b"<error>Error: API Key required</error>")
    with pytest.raises(da.DataAccessError, match="HTTP 401"):
        da.download_opentopo_dem((-1, -1, 1, 1), tmp_path / "b.tif", api_key="k123456")
    assert not (tmp_path / "b.tif").exists()


class _FakeConnectionError(Exception):
    """Like requests.ConnectionError: its message holds the full request URL."""


def test_failed_request_does_not_leak_the_key(da, monkeypatch, tmp_path) -> None:
    """The client's exception message carries ...&API_Key=<key>; the error raised to
    the notebook must not, neither in its text nor in its chained exceptions."""
    secret = "SECRETKEY123"

    def get(url, params, timeout):
        query = "&".join(f"{k}={v}" for k, v in params.items())
        raise _FakeConnectionError(f"Max retries exceeded with url: {url}?{query}")

    monkeypatch.setitem(sys.modules, "requests", types.SimpleNamespace(get=get))
    with pytest.raises(da.DataAccessError) as info:
        da.download_opentopo_dem((-1, -1, 1, 1), tmp_path / "c.tif", api_key=secret)
    err = info.value
    assert "request failed (_FakeConnectionError)" in str(err)
    chain, e = [], err
    while e is not None:
        chain.append(e)
        e = e.__cause__ or e.__context__
    assert chain == [err]
    assert all(secret not in str(x) and secret not in repr(x.args) for x in chain)
    assert not (tmp_path / "c.tif").exists()


def test_service_error_text_masks_the_key(da, monkeypatch, tmp_path) -> None:
    secret = "SECRETKEY123"

    def get(url, params, timeout):
        body = f"<error>invalid key {params['API_Key']}</error>".encode()
        return types.SimpleNamespace(status_code=401, content=body)

    monkeypatch.setitem(sys.modules, "requests", types.SimpleNamespace(get=get))
    with pytest.raises(da.DataAccessError, match=r"invalid key \*\*\*") as info:
        da.download_opentopo_dem((-1, -1, 1, 1), tmp_path / "d.tif", api_key=secret)
    assert secret not in str(info.value)


def test_load_dem_nodata_and_cell_size(da, tmp_path) -> None:
    rasterio = pytest.importorskip("rasterio")
    from rasterio.transform import from_origin

    p = tmp_path / "d.tif"
    with rasterio.open(
        p, "w", driver="GTiff", width=3, height=2, count=1, dtype="float32",
        crs="EPSG:26913", transform=from_origin(350000, 3960000, 10, 10),
        nodata=-9999.0,
    ) as dst:  # fmt: skip
        dst.write(np.array([[1, 2, -9999], [4, 5, 6]], dtype=np.float32), 1)
    d = da.load_dem(p)
    assert d.is_projected and (d.dx, d.dy) == (10.0, 10.0)
    assert np.isnan(d.elevation[0, 2]) and d.elevation[1, 0] == 4.0
    assert d.bounds == (350000.0, 3959980.0, 350030.0, 3960000.0)


def test_docstring_lists_real_functions_and_no_fabricated_download() -> None:
    """F-C-508, F-C-507: the module docstring names only functions that exist; the
    synthetic 'download' functions (made-up DEM, climate with wrong units) are gone."""
    import ast
    import re

    tree = ast.parse((ROOT / "notebooks" / "utilities" / "data_access.py").read_text())
    defined = {n.name for n in tree.body if isinstance(n, ast.FunctionDef)}
    named = set(re.findall(r":func:`(\w+)`", ast.get_docstring(tree) or ""))
    assert named and named <= defined
    assert not {"download_sample_dem", "download_sample_climate_data"} & defined
