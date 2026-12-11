# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
#
# SPDX-License-Identifier: GPL-2.0-or-later
"""``rsun.compute_day_from_file``: a GeoTIFF DEM in, one day of radiation out.

The function reads the DEM, takes the cell size in metres from its CRS (F-C-426: a
geographic, non-metre or Web Mercator CRS raises ValueError; F-C-559: so does a CRS whose
point scale factor at the DEM is more than 1 % from 1), derives the latitude and
longitude of every cell, and runs terrain and radiation without the GIL (F-C-484).

* ``FromFileTests`` writes small GeoTIFFs with a minimal writer below (no GDAL in Python)
  and compares the result with ``rsun.compute_day`` on the same DEM, with latitudes from an
  independent inverse of the UTM projection on its central meridian (Snyder 1987).
* ``Mcn10mTests`` reads ``sol/examples/mcn_10m.tif`` (UTM 13N, 10 m) and checks named
  pixels against the rsun-cli CPU output for the same day and step.
"""

from __future__ import annotations

import math
import struct
import tempfile
import unittest
from pathlib import Path

import numpy as np

import rsun

# The repository root is three levels above this file (rsun/rsun-py/tests/).
_UP = Path(__file__).resolve().parents
MCN_10M = (_UP[3] if len(_UP) > 3 else _UP[-1]) / "sol" / "examples" / "mcn_10m.tif"

# GeoTIFF GeoKeys (OGC GeoTIFF 1.1): model type, raster type, geographic and projected CRS.
_GT_MODEL_TYPE, _GT_RASTER_TYPE, _GEOGRAPHIC_TYPE, _PROJECTED_CS_TYPE = 1024, 1025, 2048, 3072
_VERTICAL_CS_TYPE = 4096


def _geokeys(epsg: int | None, geographic: bool = False) -> dict[int, int]:
    """GeoKeys for an EPSG CRS (pixel-is-area); empty for a raster without a CRS."""
    if epsg is None:
        return {}
    if geographic:
        return {_GT_MODEL_TYPE: 2, _GT_RASTER_TYPE: 1, _GEOGRAPHIC_TYPE: epsg}
    return {_GT_MODEL_TYPE: 1, _GT_RASTER_TYPE: 1, _PROJECTED_CS_TYPE: epsg}


def write_geotiff(
    path: Path, dem: np.ndarray, x0: float, y0: float, res: float, geokeys: dict[int, int]
) -> None:
    """Write `dem` as an uncompressed little-endian Float32 GeoTIFF, north up: the upper-left
    corner of cell (0, 0) at (x0, y0), square cells of `res` CRS units."""
    rows, cols = dem.shape
    data = np.ascontiguousarray(dem, dtype="<f4").tobytes()
    entries: list[tuple[int, int, int, bytes]] = []

    def add(tag: int, typ: int, values: list[float] | list[int]) -> None:
        fmt = {3: "H", 4: "I", 12: "d"}[typ]
        entries.append((tag, typ, len(values), struct.pack(f"<{len(values)}{fmt}", *values)))

    add(256, 4, [cols])  # ImageWidth
    add(257, 4, [rows])  # ImageLength
    add(258, 3, [32])  # BitsPerSample
    add(259, 3, [1])  # Compression: none
    add(262, 3, [1])  # PhotometricInterpretation: min is black
    add(273, 4, [8])  # StripOffsets: the data follows the 8-byte header
    add(277, 3, [1])  # SamplesPerPixel
    add(278, 4, [rows])  # RowsPerStrip: one strip
    add(279, 4, [len(data)])  # StripByteCounts
    add(339, 3, [3])  # SampleFormat: IEEE floating point
    add(33550, 12, [res, res, 0.0])  # ModelPixelScale
    add(33922, 12, [0.0, 0.0, 0.0, x0, y0, 0.0])  # ModelTiepoint
    if geokeys:
        keys = [1, 1, 0, len(geokeys)]
        for key in sorted(geokeys):
            keys += [key, 0, 1, geokeys[key]]
        add(34735, 3, keys)  # GeoKeyDirectory
    entries.sort()

    extra = bytearray()
    extra_at = 8 + len(data)
    ifd = bytearray(struct.pack("<H", len(entries)))
    for tag, typ, count, payload in entries:
        if len(payload) <= 4:
            ifd += struct.pack("<HHI", tag, typ, count) + payload.ljust(4, b"\0")
        else:
            ifd += struct.pack("<HHII", tag, typ, count, extra_at + len(extra))
            extra += payload
    ifd += struct.pack("<I", 0)
    header = b"II" + struct.pack("<HI", 42, extra_at + len(extra))
    path.write_bytes(header + data + bytes(extra) + bytes(ifd))


def utm_central_meridian_latitude(northing: float) -> float:
    """Latitude [degrees] of a point on a WGS84 UTM central meridian (northern zone): the
    inverse of the meridian arc M(phi) = northing / k0 (Snyder 1987, Map Projections - A
    Working Manual, eq. 3-21), by bisection."""
    a, f, k0 = 6378137.0, 1.0 / 298.257223563, 0.9996
    e2 = f * (2.0 - f)
    e4, e6 = e2 * e2, e2 * e2 * e2

    def arc(phi: float) -> float:
        return a * (
            (1.0 - e2 / 4.0 - 3.0 * e4 / 64.0 - 5.0 * e6 / 256.0) * phi
            - (3.0 * e2 / 8.0 + 3.0 * e4 / 32.0 + 45.0 * e6 / 1024.0) * math.sin(2.0 * phi)
            + (15.0 * e4 / 256.0 + 45.0 * e6 / 1024.0) * math.sin(4.0 * phi)
            - (35.0 * e6 / 3072.0) * math.sin(6.0 * phi)
        )

    lo, hi = 0.0, math.pi / 2.0
    for _ in range(100):
        mid = 0.5 * (lo + hi)
        if arc(mid) * k0 < northing:
            lo = mid
        else:
            hi = mid
    return math.degrees(0.5 * (lo + hi))


class FromFileTests(unittest.TestCase):
    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory()
        self.dir = Path(self._tmp.name)
        # A tilted, non-symmetric surface (rows != cols): a row flip, a transposition or a
        # wrong cell size changes the slopes and so the radiation.
        r, c = np.mgrid[0:12, 0:9].astype(np.float64)
        self.dem = (2500.0 + 4.0 * c - 1.5 * r + 0.2 * r * c).astype(np.float32)

    def tearDown(self) -> None:
        self._tmp.cleanup()

    def _write(
        self, name: str, geokeys: dict[int, int], x0: float, y0: float, res: float
    ) -> str:
        path = self.dir / name
        write_geotiff(path, self.dem, x0, y0, res, geokeys)
        return str(path)

    def test_utm_file_matches_the_arrays(self) -> None:
        """UTM 13N (EPSG:32613) DEM centred on the central meridian (-105 deg), 10 m cells:
        the file result equals compute_day on the same DEM with latitudes from the
        independent UTM inverse and the 10 m cell size."""
        x0, y0, res = 500_000.0 - 45.0, 3_964_060.0, 10.0
        path = self._write("utm.tif", _geokeys(32613), x0, y0, res)
        rows, cols = self.dem.shape
        lat = np.empty((rows, cols), dtype=np.float32)
        lon = np.empty((rows, cols), dtype=np.float32)
        e2 = 0.0066943799901  # WGS84 first eccentricity squared
        for i in range(rows):
            phi = math.radians(utm_central_meridian_latitude(y0 - (i + 0.5) * res))
            # Off the central meridian by at most 45 m: dlon = dx / (k0 N cos phi), with N
            # the prime-vertical radius of curvature.
            n_rad = 6378137.0 / math.sqrt(1.0 - e2 * math.sin(phi) ** 2)
            for j in range(cols):
                dx = x0 + (j + 0.5) * res - 500_000.0
                lat[i, j] = phi
                lon[i, j] = math.radians(-105.0) + dx / (0.9996 * n_rad * math.cos(phi))
        for day in (80, 172, 355):
            got = rsun.compute_day_from_file(path, day, step=0.25, gpu=False)
            ref = rsun.compute_day(
                self.dem, lat, lon, day, ew_res=res, ns_res=res, step=0.25, gpu=False
            )
            self.assertEqual(got.backend, "cpu")
            self.assertEqual(got.day, day)
            self.assertEqual(got.glob_rad.shape, self.dem.shape)
            np.testing.assert_array_equal(np.isnan(got.glob_rad), np.isnan(ref.glob_rad))
            np.testing.assert_allclose(got.glob_rad, ref.glob_rad, rtol=1e-5, equal_nan=True)
            np.testing.assert_array_equal(got.insol_time, ref.insol_time)

    def test_cell_size_comes_from_the_file(self) -> None:
        """The same DEM with 20 m cells has half the slopes, so other radiation."""
        p10 = self._write("utm10.tif", _geokeys(32613), 499_955.0, 3_964_060.0, 10.0)
        p20 = self._write("utm20.tif", _geokeys(32613), 499_910.0, 3_964_120.0, 20.0)
        g10 = rsun.compute_day_from_file(p10, 355, step=0.25, gpu=False).glob_rad
        g20 = rsun.compute_day_from_file(p20, 355, step=0.25, gpu=False).glob_rad
        inner = np.s_[1:-1, 1:-1]
        self.assertGreater(float(np.max(np.abs(g10[inner] - g20[inner]))), 10.0)

    def test_missing_or_unreadable_file_is_an_os_error(self) -> None:
        with self.assertRaises(OSError):
            rsun.compute_day_from_file(str(self.dir / "absent.tif"), 172, gpu=False)
        not_tiff = self.dir / "not.tif"
        not_tiff.write_text("not a GeoTIFF\n")
        with self.assertRaises(OSError):
            rsun.compute_day_from_file(str(not_tiff), 172, gpu=False)

    def test_crs_without_ground_metres_is_a_value_error(self) -> None:
        """No CRS, geographic degrees, US survey feet, Web Mercator, World Mercator
        (EPSG:3395 at 35.8 N: point scale factor 1.23, F-C-559) and a vertical CRS in feet
        (F-C-563) are refused with a message saying why."""
        cases = {
            "no coordinate reference system": (None, False, 450_000.0, 4_430_000.0, 10.0),
            "geographic": (4326, True, -105.5, 40.0, 1.0 / 3600.0),
            "foot": (2232, False, 3_000_000.0, 1_700_000.0, 32.8083),
            "Web Mercator": (3857, False, -11_700_000.0, 4_860_000.0, 10.0),
            "scale factor": (3395, False, -11_855_526.0, 4_248_141.0, 10.0),
            # NAD83 / UTM 13N with VerticalCSTypeGeoKey NAVD88 height (ftUS), F-C-563: GDAL
            # reads this GeoTIFF 1.0 file as UTM with the band unit type "US survey foot".
            "elevations are in": (26913, False, 450_000.0, 4_430_000.0, 10.0),
        }
        for needle, (epsg, geographic, x0, y0, res) in cases.items():
            with self.subTest(needle):
                keys = _geokeys(epsg, geographic)
                if needle == "elevations are in":
                    keys[_VERTICAL_CS_TYPE] = 6360
                path = self._write(f"{needle[:4]}.tif", keys, x0, y0, res)
                with self.assertRaises(ValueError) as cm:
                    rsun.compute_day_from_file(path, 172, gpu=False)
                self.assertIn(needle, str(cm.exception).replace("Foot", "foot"))

    def test_invalid_parameters_are_a_value_error(self) -> None:
        path = self._write("utm.tif", _geokeys(32613), 499_955.0, 3_964_060.0, 10.0)
        for kwargs in ({"step": 0.0}, {"linke": 9.0}, {"albedo": 1.5}):
            with self.subTest(**kwargs), self.assertRaises(ValueError):
                rsun.compute_day_from_file(path, 172, gpu=False, **kwargs)


@unittest.skipUnless(MCN_10M.is_file(), f"{MCN_10M} is not in this checkout")
class Mcn10mTests(unittest.TestCase):
    """sol/examples/mcn_10m.tif, day 172 and 355, step 0.25 h, Linke 1.9, albedo 0.2, no
    horizons, CPU. Reference: rsun-cli compute --gpu cpu --step 0.25 on the same file (rsun
    e4b324e), read at the named (row, col) cells with gdallocationinfo; the border cells have
    no slope and are NaN. Row 1 is near the north edge and col 191 near the east edge, so a
    row flip or transposition moves every probe."""

    # (row, col): (glob_rad day 172 [Wh m-2], insol_time day 172 [h], glob_rad day 355)
    PROBES = {
        (1, 1): (5040.72509765625, 14.5, 252.102935791016),
        (105, 114): (9852.2294921875, 13.0, 3623.75854492188),
        (37, 191): (9257.671875, 11.5, 4486.4228515625),
        (150, 20): (9872.9248046875, 13.25, 3472.61767578125),
    }

    def test_named_pixels_match_rsun_cli(self) -> None:
        d172 = rsun.compute_day_from_file(str(MCN_10M), 172, step=0.25, gpu=False)
        d355 = rsun.compute_day_from_file(str(MCN_10M), 355, step=0.25, gpu=False)
        self.assertEqual(d172.glob_rad.shape, (211, 228))
        for (r, c), (g172, t172, g355) in self.PROBES.items():
            with self.subTest(row=r, col=c):
                self.assertAlmostEqual(float(d172.glob_rad[r, c]), g172, delta=g172 * 1e-6)
                self.assertEqual(float(d172.insol_time[r, c]), t172)
                self.assertAlmostEqual(float(d355.glob_rad[r, c]), g355, delta=g355 * 1e-6)
        for r, c in ((0, 0), (0, 227), (210, 0), (210, 227)):
            self.assertTrue(math.isnan(float(d172.glob_rad[r, c])))


if __name__ == "__main__":
    unittest.main()
