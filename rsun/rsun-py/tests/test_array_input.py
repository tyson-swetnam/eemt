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

import threading
import time
import unittest

import numpy as np

import rsun

# Keyword arguments for a CPU run on 10 m cells (ew_res and ns_res are required, SDR-034).
CPU_10M = {"ew_res": 10.0, "ns_res": 10.0, "gpu": False}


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
    res = rsun.compute_day(dem, lat, lon, 172, **CPU_10M)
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
            rsun.compute_day(self.dem, self.lat[:-1], self.lon, 172, **CPU_10M)

    def test_invalid_parameters_raise_value_error(self) -> None:
        with self.assertRaisesRegex(ValueError, "step"):
            rsun.compute_day(self.dem, self.lat, self.lon, 172, step=0.0, **CPU_10M)
        with self.assertRaisesRegex(ValueError, "day"):
            rsun.compute_day(self.dem, self.lat, self.lon, 0, **CPU_10M)

    def test_latitude_in_degrees_raises_value_error(self) -> None:
        """F-C-562: latitudes are radians; 35.8 (degrees) used to give zero radiation and
        -100 a plausible-looking day, with no error. NaN stays nodata."""
        for bad in (35.8, -100.0, np.inf):
            lat = self.lat.copy()
            lat[3, 4] = bad
            with self.assertRaisesRegex(ValueError, "latitude.*radians"):
                rsun.compute_day(self.dem, lat, self.lon, 172, **CPU_10M)
        lat = self.lat.copy()
        lat[3, 4] = np.nan
        res = rsun.compute_day(self.dem, lat, self.lon, 172, **CPU_10M)
        self.assertTrue(np.isnan(res.glob_rad[3, 4]))
        self.assertTrue(np.isnan(res.insol_time[3, 4]))
        # The wgpu path too (only where an adapter exists): it used to return 0.0 here.
        if rsun.gpu_info():
            gpu10 = dict(CPU_10M, gpu=True)
            res = rsun.compute_day(self.dem, lat, self.lon, 172, **gpu10)
            self.assertTrue(res.backend.startswith("wgpu"), res.backend)
            self.assertTrue(np.isnan(res.glob_rad[3, 4]), res.glob_rad[3, 4])
            self.assertTrue(np.isnan(res.insol_time[3, 4]), res.insol_time[3, 4])
            self.assertTrue(np.isfinite(res.glob_rad[3, 3]))
        pole = np.full_like(self.lat, np.float32(np.pi / 2))
        rsun.compute_day(self.dem, pole, self.lon, 172, **CPU_10M)

    def test_non_2d_input_raises_value_error(self) -> None:
        with self.assertRaisesRegex(ValueError, "dem must be a 2-D array"):
            rsun.compute_day(self.dem.ravel(), self.lat, self.lon, 172, **CPU_10M)

    def test_default_linke_is_1_9(self) -> None:
        """SDR-069 A: the default Linke turbidity factor is 1.9 (was 3.0)."""
        default = rsun.compute_day(self.dem, self.lat, self.lon, 172, **CPU_10M)
        explicit = rsun.compute_day(
            self.dem, self.lat, self.lon, 172, linke=1.9, **CPU_10M
        )
        old = rsun.compute_day(self.dem, self.lat, self.lon, 172, linke=3.0, **CPU_10M)
        np.testing.assert_array_equal(default.glob_rad, explicit.glob_rad)
        self.assertFalse(np.array_equal(default.glob_rad, old.glob_rad))

    def test_cell_size_is_required(self) -> None:
        """SDR-034 A: ew_res and ns_res are required (keyword-only, no default)."""
        with self.assertRaises(TypeError):
            rsun.compute_day(self.dem, self.lat, self.lon, 172, gpu=False)
        with self.assertRaisesRegex(ValueError, "ew_res"):
            rsun.compute_day(
                self.dem, self.lat, self.lon, 172, ew_res=0.0, ns_res=10.0, gpu=False
            )

    def test_compute_terrain_requires_the_cell_size(self) -> None:
        """SDR-034 A for compute_terrain: no default cell size; a 2-degree plane of 10 m
        cells comes out at 2 degrees (with the former default of 1 m: 19.25 degrees)."""
        with self.assertRaises(TypeError):
            rsun.compute_terrain(self.dem)
        with self.assertRaisesRegex(ValueError, "ns_res"):
            rsun.compute_terrain(self.dem, 10.0, -1.0)
        n, t = 7, np.tan(np.radians(2.0))
        c = np.arange(n, dtype=np.float64)[None, :] * np.ones((n, 1))
        dem = (1000.0 + t * 10.0 * c).astype(np.float32)  # rises to the east, faces west
        slope, aspect = rsun.compute_terrain(dem, ew_res=10.0, ns_res=10.0)
        self.assertAlmostEqual(float(np.degrees(slope[3, 3])), 2.0, places=4)
        self.assertAlmostEqual(float(aspect[3, 3]), 270.0, places=3)

    def test_plane_daily_total_matches_grass_with_10m_cells(self) -> None:
        """SDR-034 A: a 30-degree south-facing plane of 10 m cells at 32.51 N, 1500 m,
        day 355, step 0.5 h, Linke 3.0: GRASS r.sun -p gives 6304.54 Wh m-2 (S1 run,
        equations/decisions.toml SDR-021 effect). With the former 1 m cell size the Horn
        slope was arctan(10 tan 30) = 80.2 degrees."""
        n, t = 21, np.tan(np.radians(30.0))
        r = np.arange(n, dtype=np.float64)[:, None] * np.ones((1, n))
        dem = (1500.0 + t * 10.0 * (10.0 - r)).astype(np.float32)  # rises to the north
        lat = np.full((n, n), np.radians(32.510246936326084), dtype=np.float32)
        lon = np.zeros((n, n), dtype=np.float32)
        res = rsun.compute_day(dem, lat, lon, 355, step=0.5, linke=3.0, **CPU_10M)
        self.assertAlmostEqual(float(res.glob_rad[10, 10]), 6304.54, delta=0.06)

    def test_result_records_the_backend(self) -> None:
        res = rsun.compute_day(self.dem, self.lat, self.lon, 172, **CPU_10M)
        self.assertEqual(res.backend, "cpu")


class BindingCostTests(unittest.TestCase):
    """F-C-484: the bindings held the GIL for the whole computation and copied the full
    grid on every ``.glob_rad`` / ``.insol_time`` access."""

    def test_result_arrays_are_made_once(self) -> None:
        dem, lat, lon = _inputs()
        res = rsun.compute_day(dem, lat, lon, 172, **CPU_10M)
        self.assertIs(res.glob_rad, res.glob_rad)
        self.assertIs(res.insol_time, res.insol_time)
        self.assertEqual(res.glob_rad.shape, dem.shape)
        self.assertEqual(res.glob_rad.dtype, np.float32)
        self.assertTrue(res.glob_rad.flags.c_contiguous)

    def test_compute_day_releases_the_gil(self) -> None:
        """While one thread computes a large grid, another thread keeps running Python.

        With the GIL held, the main thread woke at most once or twice during the call,
        however long it took (1 wake-up in 0.36 s before the fix). With the GIL released it
        wakes many times, but not every 2 ms: when the computation's thread pool takes every
        core (4 CPUs, as on a GitHub runner), the main thread gets a turn only about every
        10 ms (about 680 wake-ups in 7.2 s). The bound is therefore a fixed count that a
        GIL-holding call cannot reach, not a fraction of seconds / 2 ms."""
        n = 700
        dem = np.full((n, n), 2500.0, dtype=np.float32)
        lat = np.full((n, n), np.radians(40.0), dtype=np.float32)
        lon = np.full((n, n), np.radians(-105.0), dtype=np.float32)
        done = threading.Event()
        seconds: list[float] = []

        def work() -> None:
            t0 = time.perf_counter()
            rsun.compute_day(dem, lat, lon, 172, step=0.05, **CPU_10M)
            seconds.append(time.perf_counter() - t0)
            done.set()

        worker = threading.Thread(target=work)
        worker.start()
        wakeups = 0
        while not done.is_set():
            time.sleep(0.002)
            wakeups += 1
        worker.join()
        # Meaningful only when the call lasts long enough for 10 wake-ups: 0.3 s on 255
        # cores (about 130 wake-ups), 7.2 s on 4 (about 700), 14 s on 2 (about 1350).
        self.assertGreater(seconds[0], 0.1, "the workload is too small to test")
        self.assertGreaterEqual(wakeups, 10, f"{wakeups} wake-ups in {seconds[0]:.2f} s")


if __name__ == "__main__":
    unittest.main()
