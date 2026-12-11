#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""Write a tiny synthetic DEM as a georeferenced GeoTIFF, with the standard library
only (the kind CI job runs it on the runner, which has no GDAL).

The surface is a plane rising 0.2 m per metre towards the north-east with a 30 m
Gaussian hill in the middle, in metres, as Float32 cells of ``--cell`` metres in UTM
zone 12N (EPSG:32612) with its north-west corner at (``--x0``, ``--y0``). It is test
input for the workflow plumbing, not a real landscape.

Usage: make_dem.py OUT.tif [--size N] [--cell METRES]
"""

from __future__ import annotations

import argparse
import math
import struct
from pathlib import Path

EPSG_UTM_12N = 32612
NODATA = "-9999"

# TIFF field types
SHORT, LONG, DOUBLE, ASCII = 3, 4, 12, 2
_SIZES = {SHORT: 2, LONG: 4, DOUBLE: 8, ASCII: 1}
_FORMATS = {SHORT: "H", LONG: "I", DOUBLE: "d"}


def elevations(size: int, cell: float) -> list[float]:
    """Row-major elevations (north row first) in metres."""
    centre = (size - 1) / 2
    out = []
    for row in range(size):
        for col in range(size):
            east, north = col * cell, (size - 1 - row) * cell
            hill = 30.0 * math.exp(-(((col - centre) ** 2 + (row - centre) ** 2) / 8))
            out.append(1000.0 + 0.2 * (east + north) + hill)
    return out


def geotiff(size: int, cell: float, x0: float, y0: float) -> bytes:
    """A little-endian, single-strip, Float32 GeoTIFF of :func:`elevations`."""
    pixels = struct.pack(f"<{size * size}f", *elevations(size, cell))
    geokeys = [
        1, 1, 0, 3,  # GeoKeyDirectory version 1.1.0, 3 keys
        1024, 0, 1, 1,  # GTModelTypeGeoKey = ModelTypeProjected
        1025, 0, 1, 1,  # GTRasterTypeGeoKey = RasterPixelIsArea
        3072, 0, 1, EPSG_UTM_12N,  # ProjectedCSTypeGeoKey
    ]  # fmt: skip
    tags: list[tuple[int, int, list]] = [
        (256, SHORT, [size]),  # ImageWidth
        (257, SHORT, [size]),  # ImageLength
        (258, SHORT, [32]),  # BitsPerSample
        (259, SHORT, [1]),  # Compression: none
        (262, SHORT, [1]),  # PhotometricInterpretation: BlackIsZero
        (273, LONG, [0]),  # StripOffsets (patched below)
        (277, SHORT, [1]),  # SamplesPerPixel
        (278, SHORT, [size]),  # RowsPerStrip
        (279, LONG, [len(pixels)]),  # StripByteCounts
        (284, SHORT, [1]),  # PlanarConfiguration: contiguous
        (339, SHORT, [3]),  # SampleFormat: IEEE float
        (33550, DOUBLE, [cell, cell, 0.0]),  # ModelPixelScaleTag
        (33922, DOUBLE, [0.0, 0.0, 0.0, x0, y0, 0.0]),  # ModelTiepointTag
        (34735, SHORT, geokeys),  # GeoKeyDirectoryTag
        (42113, ASCII, list(NODATA.encode() + b"\0")),  # GDAL_NODATA
    ]
    ifd_size = 2 + 12 * len(tags) + 4
    extra_at = 8 + ifd_size
    extra = b""
    entries = []
    for tag, kind, values in tags:
        if kind == ASCII:
            data = bytes(values)
        else:
            data = struct.pack(f"<{len(values)}{_FORMATS[kind]}", *values)
        if len(data) <= 4:
            entries.append((tag, kind, len(values), data.ljust(4, b"\0")))
        else:
            if len(extra) % 2:
                extra += b"\0"  # word alignment
            entries.append(
                (tag, kind, len(values), struct.pack("<I", extra_at + len(extra)))
            )
            extra += data
    if len(extra) % 2:
        extra += b"\0"
    strip_at = extra_at + len(extra)
    ifd = struct.pack("<H", len(entries))
    for tag, kind, count, value in entries:
        if tag == 273:
            value = struct.pack("<I", strip_at)
        ifd += struct.pack("<HHI", tag, kind, count) + value
    ifd += struct.pack("<I", 0)  # no next IFD
    return b"II*\0" + struct.pack("<I", 8) + ifd + extra + pixels


def main(argv: list[str] | None = None) -> int:
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument("out", type=Path)
    p.add_argument("--size", type=int, default=16, help="cells per side [16]")
    p.add_argument("--cell", type=float, default=10.0, help="cell size, m [10]")
    p.add_argument("--x0", type=float, default=500000.0, help="west edge, m")
    p.add_argument("--y0", type=float, default=3600000.0, help="north edge, m")
    args = p.parse_args(argv)
    if not 2 <= args.size <= 4096:
        p.error("--size must be 2-4096")
    args.out.write_bytes(geotiff(args.size, args.cell, args.x0, args.y0))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
