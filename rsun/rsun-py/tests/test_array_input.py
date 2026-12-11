# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
#
# SPDX-License-Identifier: GPL-2.0-or-later
"""Array input of the rsun Python bindings (findings F-C-468, F-C-469; rust-numpy 0.30
alignment change).

The bindings flatten every 2-D array to a row-major float32 buffer. These tests feed the
same values in C order, Fortran order, as a strided view, as an unaligned buffer and as
float64, and require identical results; mismatched shapes and invalid parameters must raise
ValueError instead of panicking or computing.

Run after installing the wheel (stdlib unittest, NumPy 2)::

    python -m unittest discover -s rsun/rsun-py/tests -v
"""

from __future__ import annotations

import unittest

import numpy as np

import rsun


def _inputs(rows: int = 12, cols: int = 9) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    """A tilted, non-symmetric surface so that a transposed or mis-ordered read changes
    the numbers (rows != cols, slope differs along rows and columns)."""
    r, c = np.mgrid[0:rows, 0:cols].astype(np.float32)
    dem = (1500.0 + 0.4 * c - 0.15 * r + 0.02 * r * c).astype(np.float32)
    lat = np.full((rows, cols), np.radians(35.8), dtype=np.float32)
    lon = np.full((rows, cols), np.radians(-106.6), dtype=np.float32)
    return dem, lat, lon


def _unaligned(a: np.ndarray) -> np.ndarray:
    """A C-contiguous float32 copy of ``a`` whose data pointer is offset by one byte."""
    buf = np.zeros(a.nbytes + 1, dtype=np.uint8)
    out = np.ndarray(a.shape, dtype=np.float32, buffer=buf, offset=1)
    out[...] = a
    assert out.flags.c_contiguous and not out.flags.aligned
    return out


def _run(dem: np.ndarray, lat: np.ndarray, lon: np.ndarray) -> tuple[np.ndarray, ...]:
    res = rsun.compute_day(dem, lat, lon, 172, gpu=False)
    return res.glob_rad, res.insol_time


class ArrayInputTests(unittest.TestCase):
    def setUp(self) -> None:
        self.dem, self.lat, self.lon = _inputs()
        self.glob, self.insol = _run(self.dem, self.lat, self.lon)
        # The interior must be computed (finite, positive) for the comparisons to mean
        # anything; the one-cell border is NaN (Horn needs all 8 neighbours).
        self.assertTrue(np.all(np.isfinite(self.glob[1:-1, 1:-1])))
        self.assertTrue(np.all(self.glob[1:-1, 1:-1] > 0.0))

    def assert_same(self, dem: np.ndarray, lat: np.ndarray, lon: np.ndarray) -> None:
        glob, insol = _run(dem, lat, lon)
        np.testing.assert_array_equal(glob, self.glob)
        np.testing.assert_array_equal(insol, self.insol)

    def test_fortran_order_gives_the_c_order_result(self) -> None:
        self.assert_same(
            np.asfortranarray(self.dem),
            np.asfortranarray(self.lat),
            np.asfortranarray(self.lon),
        )

    def test_strided_view_gives_the_contiguous_result(self) -> None:
        big = np.zeros((self.dem.shape[0] * 2, self.dem.shape[1] * 2), dtype=np.float32)
        big[::2, ::2] = self.dem
        view = big[::2, ::2]
        self.assertFalse(view.flags.c_contiguous)
        self.assert_same(view, self.lat, self.lon)

    def test_unaligned_buffer_gives_the_aligned_result(self) -> None:
        self.assert_same(_unaligned(self.dem), _unaligned(self.lat), _unaligned(self.lon))

    def test_float64_input_is_converted(self) -> None:
        self.assert_same(
            self.dem.astype(np.float64), self.lat.astype(np.float64), self.lon
        )

    def test_compute_terrain_accepts_unaligned_and_fortran_input(self) -> None:
        s0, a0 = rsun.compute_terrain(self.dem, 10.0, 10.0)
        for dem in (_unaligned(self.dem), np.asfortranarray(self.dem)):
            s1, a1 = rsun.compute_terrain(dem, 10.0, 10.0)
            np.testing.assert_array_equal(s1, s0)
            np.testing.assert_array_equal(a1, a0)

    def test_mismatched_shapes_raise_value_error(self) -> None:
        with self.assertRaisesRegex(ValueError, "latitude grid"):
            rsun.compute_day(self.dem, self.lat[:-1], self.lon, 172, gpu=False)

    def test_invalid_parameters_raise_value_error(self) -> None:
        with self.assertRaisesRegex(ValueError, "step"):
            rsun.compute_day(self.dem, self.lat, self.lon, 172, step=0.0, gpu=False)
        with self.assertRaisesRegex(ValueError, "day"):
            rsun.compute_day(self.dem, self.lat, self.lon, 0, gpu=False)

    def test_non_2d_input_raises_value_error(self) -> None:
        with self.assertRaisesRegex(ValueError, "dem must be a 2-D array"):
            rsun.compute_day(self.dem.ravel(), self.lat, self.lon, 172, gpu=False)

    def test_default_linke_is_1_9(self) -> None:
        """SDR-069 A: the default Linke turbidity factor is 1.9 (was 3.0)."""
        default = rsun.compute_day(self.dem, self.lat, self.lon, 172, gpu=False)
        explicit = rsun.compute_day(
            self.dem, self.lat, self.lon, 172, linke=1.9, gpu=False
        )
        old = rsun.compute_day(self.dem, self.lat, self.lon, 172, linke=3.0, gpu=False)
        np.testing.assert_array_equal(default.glob_rad, explicit.glob_rad)
        self.assertFalse(np.array_equal(default.glob_rad, old.glob_rad))

    def test_result_records_the_backend(self) -> None:
        res = rsun.compute_day(self.dem, self.lat, self.lon, 172, gpu=False)
        self.assertEqual(res.backend, "cpu")


if __name__ == "__main__":
    unittest.main()
