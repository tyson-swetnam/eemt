# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""EEMT workflow: animation of monthly EEMT z-scores (scripts/eemt_zscore_animation.py).

For every pixel and calendar month the EEMT values of all years are standardised,
``z = (x - mean) / s``, with the sample standard deviation (ddof = 1), a floor on ``s``
below which ``z`` is undefined (missing, never clamped) and a clip of ``|z|`` that the
caption states (:func:`eemt_workflow.stats.zscore_monthly`; SDR-063 A). One frame per
(year, month) is drawn with Matplotlib and written as an animated GIF (Pillow); an MP4
is written only on request and only through an ``ffmpeg`` that exits with status 0.

Runtime dependencies: NumPy, GDAL's Python bindings (``osgeo``), Matplotlib and Pillow,
all in the notebook environment (``notebooks/conda-lock.yml``); ``ffmpeg`` is optional
(MP4 only) and in no lock file.

Input layout (the drivers' output tree): ``<input_dir>/<year>/eemt/EEMT_<Trad|Topo>_
<mon>_<year>.tif`` with ``<mon>`` = ``jan`` .. ``dec``. Nodata: the band's declared
nodata value and, as in the legacy script, every value below -9000 are read as NaN
(the general nodata policy, SDR-070, is not decided).
"""

from __future__ import annotations

import os
import shutil
import subprocess
import tempfile
from collections.abc import Callable, Iterable, Mapping, Sequence
from dataclasses import dataclass
from pathlib import Path
from typing import Any

import numpy as np
from numpy.typing import NDArray

from eemt_workflow import stats
from eemt_workflow.report import MONTHS, PRODUCTS

__all__ = [
    "LEGACY_NODATA_BELOW",
    "MONTH_NAMES",
    "Anomalies",
    "Stack",
    "anomalies",
    "caption",
    "frame_rgba",
    "load_stack",
    "raster_path",
    "read_raster",
    "render_frames",
    "write_gif",
    "write_mp4",
    "year_counts",
]

MONTH_NAMES: tuple[str, ...] = (
    "January", "February", "March", "April", "May", "June", "July",
    "August", "September", "October", "November", "December",
)  # fmt: skip

#: Values below this are nodata in the legacy rasters (scripts/eemt_zscore_animation.py
#: at 1bc6e9d, line 117).
LEGACY_NODATA_BELOW = -9000.0

#: Colours (RGBA, 0..1) of the cells that carry no z value.
NO_DATA_RGBA = (0.85, 0.85, 0.85, 1.0)  # light grey: no data in any raster
UNDEFINED_RGBA = (0.30, 0.30, 0.30, 1.0)  # dark grey: s <= floor or fewer than 2 years
#: Diverging colour map: anomalies of either sign are coloured, neither end is black.
CMAP = "RdBu_r"

_FILE_PRODUCT = {"trad": "Trad", "topo": "Topo"}
_UNIT = "MJ m⁻² month⁻¹"


def raster_path(input_dir: Path, year: int, month: int, product: str = "trad") -> Path:
    """Path of the monthly EEMT raster of ``year`` and ``month`` (1..12)."""
    return (
        input_dir
        / str(year)
        / "eemt"
        / f"EEMT_{_FILE_PRODUCT[product]}_{MONTHS[month - 1]}_{year}.tif"
    )


def read_raster(path: Path) -> NDArray[np.float64]:
    """Band 1 of a GeoTIFF as float64 with nodata as NaN (declared nodata value, and
    values below :data:`LEGACY_NODATA_BELOW`). Reads in memory through GDAL; writes no
    temporary files."""
    from osgeo import gdal

    gdal.UseExceptions()
    ds = gdal.Open(str(path))
    try:
        band = ds.GetRasterBand(1)
        a = np.asarray(band.ReadAsArray(), dtype=np.float64)
        nd = band.GetNoDataValue()
    finally:
        ds = None
    if nd is not None and not np.isnan(nd):
        a[a == nd] = np.nan
    a[a < LEGACY_NODATA_BELOW] = np.nan
    return a


@dataclass
class Stack:
    """Monthly rasters of a run of years: ``data[year, month, row, col]`` (NaN where a
    raster is missing), ``present[year, month]``."""

    years: tuple[int, ...]
    data: NDArray[np.float64]
    present: NDArray[np.bool_]


def load_stack(
    input_dir: Path,
    years: Sequence[int],
    product: str = "trad",
    reader: Callable[[Path], NDArray[Any]] = read_raster,
) -> Stack:
    """Read every monthly raster of ``years``. A missing raster stays NaN and is marked
    absent; rasters of different shapes raise ``ValueError``; no raster at all raises
    ``FileNotFoundError``."""
    if product not in PRODUCTS:
        raise ValueError(f"product must be one of {sorted(PRODUCTS)}, got {product!r}")
    arrays: dict[tuple[int, int], NDArray[Any]] = {}
    shape: tuple[int, ...] | None = None
    for yi, y in enumerate(years):
        for m in range(1, 13):
            p = raster_path(input_dir, y, m, product)
            if not p.is_file():
                continue
            a = np.asarray(reader(p), dtype=np.float64)
            if shape is None:
                shape = a.shape
            elif a.shape != shape:
                raise ValueError(f"{p}: shape {a.shape} differs from {shape}")
            arrays[(yi, m - 1)] = a
    if shape is None:
        raise FileNotFoundError(f"no EEMT rasters under {input_dir} for {product}")
    data = np.full((len(years), 12, *shape), np.nan, dtype=np.float64)
    present = np.zeros((len(years), 12), dtype=bool)
    for (yi, mi), a in arrays.items():
        data[yi, mi] = a
        present[yi, mi] = True
    return Stack(tuple(years), data, present)


@dataclass
class Anomalies:
    """z-scores and the masks a frame needs."""

    z: NDArray[np.float64]
    valid: NDArray[np.bool_]
    undefined: NDArray[np.bool_]
    sigma_floor: float
    clip: float | None


def anomalies(
    stack: Stack,
    *,
    sigma_floor: float = stats.ZSCORE_SIGMA_FLOOR,
    clip: float | None = stats.ZSCORE_CLIP,
) -> Anomalies:
    """Per-pixel, per-month z-scores over the years (:func:`stats.zscore_monthly`).

    ``valid``: pixel has a value in at least one raster. ``undefined``: the raster has a
    value but z is missing (``s <= sigma_floor``, or fewer than two years with data).
    """
    z = np.asarray(
        stats.zscore_monthly(stack.data, axis=0, sigma_floor=sigma_floor, clip=clip),
        dtype=np.float64,
    )
    finite = np.isfinite(stack.data)
    valid = finite.any(axis=(0, 1))
    undefined = finite & ~np.isfinite(z)
    return Anomalies(z, valid, undefined, sigma_floor, clip)


def frame_rgba(
    z: NDArray[Any],
    valid: NDArray[np.bool_],
    undefined: NDArray[np.bool_],
    vmax: float = 3.0,
) -> NDArray[np.float64]:
    """RGBA image of one frame: z on the diverging map over [-vmax, vmax] (saturating
    beyond), :data:`NO_DATA_RGBA` outside ``valid`` and where this raster has no value,
    :data:`UNDEFINED_RGBA` where z is undefined."""
    from matplotlib import colormaps

    cmap = colormaps[CMAP]
    norm = (np.clip(np.nan_to_num(z, nan=0.0), -vmax, vmax) + vmax) / (2.0 * vmax)
    rgba = np.asarray(cmap(norm), dtype=np.float64)
    nodata = ~valid | (~np.isfinite(z) & ~undefined)
    rgba[nodata] = NO_DATA_RGBA
    rgba[undefined] = UNDEFINED_RGBA
    return rgba


def year_counts(stack: Stack) -> tuple[int, int, int]:
    """``(years with at least one raster, min n, max n)``: ``n`` is the number of
    years with a value per pixel and calendar month (the sample
    :func:`stats.zscore_monthly` uses), over the pixel-months where z can be defined
    (``n >= 2``; with one year z is undefined and drawn dark grey). Min and max are 0
    when no pixel-month has two years; ``(0, 0, 0)`` without data."""
    n_years = int(np.count_nonzero(stack.present.any(axis=1)))
    n = np.isfinite(stack.data).sum(axis=0)
    n = n[n >= 2]
    if n.size == 0:
        return (n_years, 0, 0)
    return (n_years, int(n.min()), int(n.max()))


def caption(
    n_years: int,
    sigma_floor: float,
    clip: float | None,
    vmax: float,
    *,
    n_range: tuple[int, int] | None = None,
) -> str:
    """The caption every frame carries (SDR-063 A: the clip is stated).

    ``n_years`` is the number of years that have data; ``n_range`` the smallest and
    largest number of years per pixel and calendar month where z is defined (n >= 2,
    :func:`year_counts`; ``(0, 0)`` when z is defined nowhere)."""
    clip_txt = f"|z| clipped at {clip:g}; " if clip is not None else ""
    if n_range is None or n_range[0] == n_range[1] == n_years:
        over = f"over {n_years} years"
    elif n_range[1] == 0:
        over = (
            f"over the years with data ({n_years} years have rasters; z undefined "
            "everywhere: fewer than 2 years per pixel and month)"
        )
    else:
        lo, hi = n_range
        per = f"{lo}" if lo == hi else f"{lo}–{hi}"
        over = (
            f"over the years with data ({n_years} years have rasters; n = {per} "
            "years per pixel and month where z is defined)"
        )
    return (
        f"z = (x - mean) / s per pixel and calendar month {over} "
        f"(s: sample SD, ddof = 1). {clip_txt}colours saturate at ±{vmax:g}. "
        f"Light grey: no data. Dark grey: s ≤ {sigma_floor:g} or < 2 years "
        "(z undefined)."
    )


def render_frames(
    stack: Stack,
    an: Anomalies,
    out_dir: Path,
    *,
    product: str = "trad",
    site: str | None = None,
    phases: Mapping[int, str] | None = None,
    width_px: int = 1920,
    height_px: int = 1080,
    dpi: int = 100,
    vmax: float = 3.0,
) -> list[Path]:
    """Draw one PNG per (year, month) into ``out_dir``; return the paths in order."""
    import matplotlib

    matplotlib.use("Agg")
    from matplotlib import pyplot as plt
    from matplotlib.cm import ScalarMappable
    from matplotlib.colors import Normalize

    name = PRODUCTS[product][1]
    n_years, n_lo, n_hi = year_counts(stack)
    cap = caption(n_years, an.sigma_floor, an.clip, vmax, n_range=(n_lo, n_hi))
    labels = {
        "strong_el_nino": "strong El Niño",
        "el_nino": "El Niño",
        "la_nina": "La Niña",
        "strong_la_nina": "strong La Niña",
    }
    out: list[Path] = []
    k = 0
    for yi, year in enumerate(stack.years):
        for mi in range(12):
            fig = plt.figure(figsize=(width_px / dpi, height_px / dpi), dpi=dpi)
            ax = fig.add_axes((0.02, 0.12, 0.84, 0.76))
            ax.set_axis_off()
            if stack.present[yi, mi]:
                img = frame_rgba(an.z[yi, mi], an.valid, an.undefined[yi, mi], vmax)
                ax.imshow(img, interpolation="nearest")
                vals = stack.data[yi, mi][np.isfinite(stack.data[yi, mi])]
                mean_txt = (
                    f"spatial mean {name}: {float(np.mean(vals)):.2f} {_UNIT}"
                    if vals.size
                    else "no valid cells"
                )
            else:
                ax.imshow(np.broadcast_to(NO_DATA_RGBA, (*an.valid.shape, 4)))
                ax.text(
                    0.5, 0.5, "no raster", transform=ax.transAxes,
                    ha="center", va="center", fontsize=28,
                )  # fmt: skip
                mean_txt = "no raster for this month"
            title = f"{name} z-score — {MONTH_NAMES[mi]} {year}"
            if site:
                title += f" — {site}"
            phase = (phases or {}).get(year, "neutral")
            if phase in labels:
                title += f" ({labels[phase]})"
            fig.suptitle(title, fontsize=20, y=0.97)
            fig.text(0.02, 0.90, mean_txt, fontsize=13)
            fig.text(0.02, 0.03, cap, fontsize=10, wrap=True)
            cax = fig.add_axes((0.89, 0.15, 0.025, 0.7))
            sm = ScalarMappable(norm=Normalize(-vmax, vmax), cmap=CMAP)
            fig.colorbar(sm, cax=cax, label="z (sample SD units)")
            p = out_dir / f"frame_{k:04d}.png"
            fig.savefig(p, dpi=dpi)
            plt.close(fig)
            out.append(p)
            k += 1
    return out


def _atomic_target(out_path: Path) -> Path:
    out_path.parent.mkdir(parents=True, exist_ok=True)
    fd, tmp = tempfile.mkstemp(
        prefix=f".{out_path.stem}.", suffix=out_path.suffix, dir=out_path.parent
    )
    os.close(fd)
    return Path(tmp)


def write_gif(frames: Iterable[Path], out_path: Path, fps: float = 3.0) -> Path:
    """Animated GIF of ``frames`` (Pillow), written atomically: an existing file at
    ``out_path`` is replaced only when the new one is complete."""
    from PIL import Image

    paths = list(frames)
    if not paths:
        raise ValueError("no frames")
    tmp = _atomic_target(out_path)
    try:
        first = Image.open(paths[0]).convert("RGB")
        rest = (Image.open(p).convert("RGB") for p in paths[1:])
        first.save(
            tmp,
            format="GIF",
            save_all=True,
            append_images=rest,
            duration=int(round(1000.0 / fps)),
            loop=0,
        )
        os.replace(tmp, out_path)
    except BaseException:
        tmp.unlink(missing_ok=True)
        raise
    return out_path


def write_mp4(
    frame_dir: Path, out_path: Path, fps: float = 3.0, ffmpeg: str = "ffmpeg"
) -> Path:
    """H.264 MP4 of ``frame_dir/frame_%04d.png`` through ``ffmpeg``. Raises
    ``FileNotFoundError`` when ``ffmpeg`` is not found and ``RuntimeError`` when it
    exits non-zero; an existing ``out_path`` is replaced only on success."""
    exe = shutil.which(ffmpeg)
    if exe is None:
        raise FileNotFoundError(f"ffmpeg not found: {ffmpeg!r} (needed for MP4 only)")
    tmp = _atomic_target(out_path)
    cmd = [
        exe, "-y", "-loglevel", "error", "-framerate", f"{fps:g}",
        "-i", str(frame_dir / "frame_%04d.png"),
        "-c:v", "libx264", "-pix_fmt", "yuv420p", "-crf", "18",
        "-vf", "pad=ceil(iw/2)*2:ceil(ih/2)*2", str(tmp),
    ]  # fmt: skip
    try:
        res = subprocess.run(cmd, capture_output=True, text=True, check=False)
        if res.returncode != 0:
            tail = (res.stderr or "").strip().splitlines()[-5:]
            raise RuntimeError(
                f"ffmpeg exited with status {res.returncode}: " + " | ".join(tail)
            )
        os.replace(tmp, out_path)
    except BaseException:
        tmp.unlink(missing_ok=True)
        raise
    return out_path
