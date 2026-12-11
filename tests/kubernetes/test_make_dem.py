# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""The synthetic DEM the kind CI job uploads is a readable, georeferenced GeoTIFF.

Read back here with a minimal TIFF parser (the test environment has no GDAL); it
was also checked once with gdalinfo in the workflow image (commit message).
"""

from __future__ import annotations

import struct
from pathlib import Path

import pytest
from make_dem import EPSG_UTM_12N, elevations, main


def read_tags(data: bytes) -> dict[int, tuple]:
    assert data[:4] == b"II*\x00"
    (ifd,) = struct.unpack_from("<I", data, 4)
    (n,) = struct.unpack_from("<H", data, ifd)
    sizes = {1: ("B", 1), 2: ("s", 1), 3: ("H", 2), 4: ("I", 4), 12: ("d", 8)}
    tags = {}
    previous = -1
    for i in range(n):
        tag, kind, count = struct.unpack_from("<HHI", data, ifd + 2 + 12 * i)
        assert tag > previous  # tags in ascending order
        previous = tag
        fmt, size = sizes[kind]
        at = ifd + 2 + 12 * i + 8
        if count * size > 4:
            (at,) = struct.unpack_from("<I", data, at)
        if kind == 2:
            tags[tag] = (data[at : at + count].rstrip(b"\0").decode(),)
        else:
            tags[tag] = struct.unpack_from(f"<{count}{fmt}", data, at)
    (next_ifd,) = struct.unpack_from("<I", data, ifd + 2 + 12 * n)
    assert next_ifd == 0
    return tags


def test_geotiff_structure_and_values(tmp_path: Path) -> None:
    out = tmp_path / "dem.tif"
    assert main([str(out), "--size", "12", "--cell", "5"]) == 0
    data = out.read_bytes()
    tags = read_tags(data)
    assert tags[256] == (12,) and tags[257] == (12,)
    assert tags[258] == (32,) and tags[339] == (3,)  # Float32
    assert tags[259] == (1,)  # uncompressed
    assert tags[33550] == (5.0, 5.0, 0.0)
    assert tags[33922] == (0.0, 0.0, 0.0, 500000.0, 3600000.0, 0.0)
    keys = tags[34735]
    assert keys[:4] == (1, 1, 0, 3)
    entries = {keys[i]: keys[i + 3] for i in range(4, len(keys), 4)}
    assert entries == {1024: 1, 1025: 1, 3072: EPSG_UTM_12N}
    assert tags[42113] == ("-9999",)
    (offset,), (count,) = tags[273], tags[279]
    assert offset + count == len(data)
    pixels = struct.unpack_from(f"<{12 * 12}f", data, offset)
    expected = elevations(12, 5.0)
    assert pixels == pytest.approx(expected, rel=1e-6)
    assert min(pixels) == pytest.approx(1000.0, abs=0.1)  # SW corner, hill ~0
    # The north-west corner is higher than the south-west one (plane rises north).
    assert pixels[0] > pixels[11 * 12]


def test_size_is_checked(tmp_path: Path) -> None:
    with pytest.raises(SystemExit):
        main([str(tmp_path / "x.tif"), "--size", "1"])
