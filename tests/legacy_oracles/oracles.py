# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""Harness around the frozen legacy EEMT kernels (characterisation oracles).

``eemt_smoke_test.py``, ``seaz_eemt_streaming.py`` and ``eemt_pinaleno_year.py`` in this
directory are byte-identical copies of the scripts at master 1bc6e9d plus the SPDX
header commit (sha256 in :data:`FROZEN`). They are never edited. This module

* loads them without their side effects (``eemt_pinaleno_year.py`` imports
  ``seaz_eemt_streaming`` from an absolute path: the frozen copy is put in
  ``sys.modules`` first),
* builds seeded synthetic inputs on a small grid (:func:`synthetic`), and
* runs each script's own EEMT loop on them with its raster reader and writer replaced
  by an in-memory lookup (:func:`run_smoke_monthly`, :func:`run_smoke_daily`,
  :func:`run_seaz`, :func:`run_pinaleno`), so the numbers are the legacy code's own.

All arithmetic is float64 (CONTRACT-W2: characterisation in float64, rel 1e-12). The
legacy scripts read every raster as float32 (GDAL ENVI) and partly computed in float32;
the synthetic values are float32-representable, so only the arithmetic precision
differs from a production run, not the inputs.

``capture.py`` records the outputs in ``outputs.json``; the characterisation tests
(``tests/workflow/test_drivers_characterisation.py``) check that the refactored driver
layer reproduces them when it is given the legacy formulas.
"""

from __future__ import annotations

import hashlib
import importlib.util
import sys
from pathlib import Path
from types import ModuleType
from typing import Any

import numpy as np

HERE = Path(__file__).resolve().parent

#: sha256 of the frozen files (equal to the sha256 pinned by
#: tests/refvec/legacy/python_legacy_outputs.json for the original scripts).
FROZEN = {
    "eemt_smoke_test.py": (
        "778ccbb73b7966f0a76cbb6bffd87b5907ef23f30b94439412199a392b91a1cf"
    ),
    "seaz_eemt_streaming.py": (
        "4fddfa9ee9de4a4d6ad016a17de68bc2396ffcdb1a490378a01cc5623db6897c"
    ),
    "eemt_pinaleno_year.py": (
        "3634e29348aedd910fc43aa022fa11084df85b5ecc74abfd634ab8a21b15d2d4"
    ),
}

MONTHS = [
    "jan",
    "feb",
    "mar",
    "apr",
    "may",
    "jun",
    "jul",
    "aug",
    "sep",
    "oct",
    "nov",
    "dec",
]
#: The legacy non-leap month table (every legacy script bins with it in every year).
LEGACY_MONTH_DAYS = [31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31]
#: Keys of the per-month result dicts that the legacy loops return.
RESULT_KEYS = (
    "EEMT_Trad",
    "EEMT_Topo",
    "NPP_trad",
    "E_ppt_trad",
    "E_bio_trad",
    "tmean_loc",
)
SEED = 20261210
SHAPE = (4, 5)
YEAR = 2019  # non-leap: the legacy and Daymet calendars agree


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _load(name: str, modname: str) -> ModuleType:
    path = HERE / name
    if sha256(path) != FROZEN[name]:
        raise RuntimeError(f"{path} is not the frozen legacy file")
    spec = importlib.util.spec_from_file_location(modname, path)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def load_smoke() -> ModuleType:
    return _load("eemt_smoke_test.py", "legacy_eemt_smoke_test")


def load_seaz() -> ModuleType:
    return _load("seaz_eemt_streaming.py", "legacy_seaz_eemt_streaming")


def load_pinaleno() -> ModuleType:
    """The Pinaleno runner; a fresh frozen ``seaz_eemt_streaming`` is its ``st``."""
    seaz = load_seaz()
    saved = sys.modules.get("seaz_eemt_streaming")
    saved_path = list(sys.path)
    sys.modules["seaz_eemt_streaming"] = seaz
    try:
        return _load("eemt_pinaleno_year.py", "legacy_eemt_pinaleno_year")
    finally:
        sys.path[:] = saved_path  # undo its sys.path.insert(0, "/home/...")
        if saved is None:
            sys.modules.pop("seaz_eemt_streaming", None)
        else:
            sys.modules["seaz_eemt_streaming"] = saved


# --------------------------------------------------------------------------- inputs


def synthetic(seed: int = SEED, shape: tuple[int, int] = SHAPE) -> dict[str, Any]:
    """Seeded synthetic inputs on the DEM grid (float64; the legacy readers return
    float32, so every field is rounded to float32 first and both sides see the same
    values).

    ``daily[var]`` has 365 days for tmin, tmax (degC), prcp (mm/day), vp (Pa);
    ``solar_daily[kind]`` 365 days of total_sun (Wh m-2 day-1), hours_sun (h) and
    flat_total_sun; ``static`` holds dem, dem_1km (reference elevation), slope_rad,
    aspect_rad (gdaldem conventions), twi. Cell (0, 0) has dem = 0 (invalid under the
    legacy ``dem > 0`` mask).
    """
    rng = np.random.default_rng(seed)
    r, c = shape
    doy = np.arange(1, 366, dtype=np.float64)[:, None, None]
    season = np.sin(2.0 * np.pi * (doy - 105.0) / 365.0)
    f32 = np.float32

    tmin = -5.0 + 12.0 * season + rng.normal(0.0, 3.0, (365, r, c))
    tmax = tmin + 6.0 + 8.0 * rng.random((365, r, c))
    wet = rng.random((365, r, c)) < 0.35
    prcp = np.where(wet, rng.gamma(1.2, 9.0, (365, r, c)), 0.0)
    vp = 300.0 + 900.0 * (season + 1.0) / 2.0 + rng.normal(0.0, 60.0, (365, r, c))
    total = 2500.0 + 2500.0 * season + 1500.0 * rng.random((365, r, c))
    flat = 2600.0 + 2400.0 * season + 300.0 * rng.random((365, r, c))
    hours = np.clip(11.0 + 3.0 * season + rng.normal(0.0, 1.0, (365, r, c)), 0.0, 15.0)

    dem = 1500.0 + 1500.0 * rng.random((r, c))
    dem[0, 0] = 0.0
    static = {
        "dem": dem,
        "dem_1km": 2000.0 + 400.0 * rng.random((r, c)),
        "slope_rad": 0.6 * rng.random((r, c)),
        "aspect_rad": 2.0 * np.pi * rng.random((r, c)),
        "twi": 2.0 + 10.0 * rng.random((r, c)),
    }
    out = {
        "seed": seed,
        "year": YEAR,
        "shape": list(shape),
        "daily": {
            k: v.astype(f32).astype(np.float64)
            for k, v in {"tmin": tmin, "tmax": tmax, "prcp": prcp, "vp": vp}.items()
        },
        "solar_daily": {
            k: v.astype(f32).astype(np.float64)
            for k, v in {
                "total_sun": total,
                "hours_sun": hours,
                "flat_total_sun": flat,
            }.items()
        },
        "static": {k: v.astype(f32).astype(np.float64) for k, v in static.items()},
    }
    return out


def legacy_month_slices() -> list[slice]:
    out, start = [], 0
    for n in LEGACY_MONTH_DAYS:
        out.append(slice(start, start + n))
        start += n
    return out


def solar_monthly_sums(data: dict[str, Any], kind: str) -> list[np.ndarray]:
    """Monthly sums of a daily solar field over the legacy month table, rounded to
    float32 as a GeoTIFF would store them."""
    d = data["solar_daily"][kind]
    return [
        d[s].sum(axis=0).astype(np.float32).astype(np.float64)
        for s in legacy_month_slices()
    ]


# ------------------------------------------------------------------------- runners


class _Store:
    """In-memory stand-in for the legacy ``read_raster``/``write_raster``."""

    def __init__(self, data: dict[str, Any], solar_dir: str) -> None:
        self.files: dict[str, np.ndarray] = {}
        self.written: dict[str, np.ndarray] = {}
        sd = data["solar_daily"]
        for d in range(365):
            n = d + 1
            self.files[f"{solar_dir}/global/daily/total_sun_day_{n}.tif"] = sd[
                "total_sun"
            ][d]
            self.files[f"{solar_dir}/insol/daily/hours_sun_day_{n}.tif"] = sd[
                "hours_sun"
            ][d]
        for mi, m in enumerate(MONTHS):
            self.files[f"{solar_dir}/global/monthly/total_sun_{m}_sum.tif"] = (
                solar_monthly_sums(data, "total_sun")[mi]
            )
            self.files[f"{solar_dir}/insol/monthly/hours_sun_{m}_sum.tif"] = (
                solar_monthly_sums(data, "hours_sun")[mi]
            )

    def read(self, path: str, band: int | None = None) -> np.ndarray:
        arr = self.files[str(path)]
        if band is not None:
            return arr[band - 1].copy()
        return arr.copy()

    def write(self, array: np.ndarray, path: str, ref_tif: str) -> None:
        self.written[str(path)] = np.array(array, dtype=np.float64)


def _tmpdir() -> str:
    """A scratch output directory (the legacy loops create ``<out>/eemt`` even though
    their writer is replaced)."""
    import tempfile

    return tempfile.mkdtemp(prefix="eemt-legacy-oracle-")


def _results(monthly: list[dict[str, np.ndarray]]) -> dict[str, list[list[float]]]:
    """Per key, the 12 monthly arrays flattened (float64 values of the legacy
    float32/float64 results)."""
    return {
        k: [np.asarray(m[k], dtype=np.float64).ravel().tolist() for m in monthly]
        for k in RESULT_KEYS
    }


def run_smoke_monthly(data: dict[str, Any]) -> dict[str, list[list[float]]]:
    """``eemt_smoke_test.main`` monthly mode, minus file I/O: Daymet aggregated with
    the legacy non-leap table (sum for prcp, mean otherwise, as
    ``process_daymet_monthly``), ``flat_sun_mean`` = mean of the month's total_sun over
    valid cells, then ``compute_eemt_month``."""
    est = load_smoke()
    s = data["static"]
    valid = s["dem"] > 0
    tsum = solar_monthly_sums(data, "total_sun")
    hsum = solar_monthly_sums(data, "hours_sun")
    out = []
    with np.errstate(all="ignore"):
        for mi, sl in enumerate(legacy_month_slices()):
            agg = {}
            for var in ("tmin", "tmax", "prcp", "vp"):
                d = data["daily"][var][sl]
                agg[var] = np.sum(d, axis=0) if var == "prcp" else np.mean(d, axis=0)
            total_sun = tsum[mi]
            res = est.compute_eemt_month(
                s["dem"],
                s["dem_1km"],
                agg["tmin"],
                agg["tmax"],
                agg["vp"],
                agg["prcp"],
                total_sun,
                hsum[mi],
                np.mean(total_sun[valid]),
                s["slope_rad"],
                s["aspect_rad"],
                s["twi"],
                valid,
            )
            out.append(res)
    return _results(out)


def run_smoke_daily(data: dict[str, Any]) -> dict[str, list[list[float]]]:
    """``eemt_smoke_test.compute_eemt_daily_to_monthly`` with in-memory I/O."""
    est = load_smoke()
    est.SOLAR_DIR = "/solar"
    store = _Store(data, est.SOLAR_DIR)
    est.read_raster = store.read
    est.write_raster = store.write
    s = data["static"]
    valid = s["dem"] > 0
    # float64 throughout (CONTRACT-W2 characterisation rule); the legacy reader's
    # float32 rounding is already applied to the synthetic values.
    daymet = dict(data["daily"])
    import contextlib
    import io

    with np.errstate(all="ignore"), contextlib.redirect_stdout(io.StringIO()):
        res = est.compute_eemt_daily_to_monthly(
            s["dem"],
            s["dem_1km"],
            daymet,
            valid,
            s["slope_rad"],
            s["aspect_rad"],
            s["twi"],
            data["year"],
            "/out",
            "/dem.tif",
        )
    return _results(res)


def run_seaz(data: dict[str, Any]) -> dict[str, list[list[float]]]:
    """``seaz_eemt_streaming.compute_eemt_streaming`` with in-memory I/O."""
    st = load_seaz()
    st.SOLAR_DIR = "/solar"
    store = _Store(data, st.SOLAR_DIR)
    year = data["year"]
    for var in ("tmin", "tmax", "prcp", "vp"):
        for d in range(365):
            store.files[f"/cache/{var}_{year}_day_{d + 1:03d}.tif"] = data["daily"][
                var
            ][d]
    st.read_raster = store.read
    st.write_raster = store.write
    st.prewarp_daymet_year = lambda *a, **k: "/cache"
    s = data["static"]
    valid = s["dem"] > 0
    with np.errstate(all="ignore"):
        res = st.compute_eemt_streaming(
            year,
            s["dem"],
            s["dem_1km"],
            valid,
            s["slope_rad"],
            s["aspect_rad"],
            s["twi"],
            "/dem.tif",
            _tmpdir(),
            quiet=True,
        )
    return _results(res)


def run_pinaleno(data: dict[str, Any]) -> dict[str, list[list[float]]]:
    """``eemt_pinaleno_year.compute_eemt_multiband`` with in-memory I/O."""
    pin = load_pinaleno()
    st = pin.st
    pin.SOLAR_DIR = "/solar"
    store = _Store(data, pin.SOLAR_DIR)
    year = data["year"]
    for var in ("tmin", "tmax", "prcp", "vp"):
        store.files[f"/cache/{var}_{year}_multiband.tif"] = data["daily"][var]
    st.read_raster = store.read
    st.write_raster = store.write
    pin.multiband_prewarp = lambda *a, **k: "/cache"
    s = data["static"]
    valid = s["dem"] > 0
    with np.errstate(all="ignore"):
        res = pin.compute_eemt_multiband(
            year,
            s["dem"],
            s["dem_1km"],
            valid,
            s["slope_rad"],
            s["aspect_rad"],
            s["twi"],
            "/dem.tif",
            _tmpdir(),
            quiet=True,
        )
    return _results(res)


RUNNERS = {
    "smoke_monthly": run_smoke_monthly,
    "smoke_daily": run_smoke_daily,
    "seaz_daily": run_seaz,
    "pinaleno_daily": run_pinaleno,
}
