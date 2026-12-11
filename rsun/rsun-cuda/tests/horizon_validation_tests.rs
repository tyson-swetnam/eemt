// SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
//
// SPDX-License-Identifier: GPL-2.0-or-later

//! F-C-560: `CudaHorizonContext::compute_horizons` validates its arguments as
//! `rsun_core::horizon::compute_horizons` (assert) and `HorizonPipeline::compute` (Err) do.
//! A NaN cell size made the march step NaN, the kernel's bounds test was false for NaN and
//! the loop never ended (a hung process on a GPU without a watchdog); a cell size of 0
//! returned all-zero horizons with no error.
//!
//! Runs with `RSUN_GPU_TESTS=1` on a host with an NVIDIA GPU (CUDA 12 NVRTC); prints
//! SKIPPED otherwise. Each call runs on its own thread and must return within
//! [`DEADLINE`], so a hang is a failure, not a stuck test run.

use rsun_core::types::Grid;
use rsun_cuda::CudaHorizonContext;
use std::sync::mpsc;
use std::time::Duration;

const DEADLINE: Duration = Duration::from_secs(60);

fn enabled() -> bool {
    let on = std::env::var("RSUN_GPU_TESTS").is_ok_and(|v| v == "1");
    if !on {
        eprintln!("SKIPPED: set RSUN_GPU_TESTS=1 on a host with an NVIDIA GPU (CUDA 12)");
    }
    on
}

/// A 5 x 5 DEM with a ridge to the east of the centre.
fn dem() -> Grid {
    let mut g = Grid::new(5, 5, f32::NAN);
    for r in 0..5 {
        for c in 0..5 {
            g.set(r, c, 1000.0 + if c == 4 { 20.0 } else { 0.0 });
        }
    }
    g
}

/// `compute_horizons(dem, ew, ns, n)` on a fresh context, on a thread; `None` when it did
/// not return within the deadline.
fn call(ew: f64, ns: f64, n: usize) -> Option<Result<Vec<f32>, String>> {
    let (tx, rx) = mpsc::channel();
    std::thread::spawn(move || {
        let r = CudaHorizonContext::new(0)
            .and_then(|ctx| ctx.compute_horizons(&dem(), ew, ns, n))
            .map(|h| h.angles);
        tx.send(r).ok();
    });
    rx.recv_timeout(DEADLINE).ok()
}

#[test]
fn invalid_cell_size_or_direction_count_is_an_error() {
    if !enabled() {
        return;
    }
    // A valid call computes real angles (the ridge rises 20 m two cells to the east).
    let ok = call(10.0, 10.0, 8)
        .expect("valid call did not return")
        .unwrap();
    assert_eq!(ok.len(), 25 * 8);
    assert!(ok.iter().any(|&a| a > 0.1), "{ok:?}");

    for (ew, ns, n) in [
        (f64::NAN, 10.0, 8),
        (10.0, f64::NAN, 8),
        (0.0, 10.0, 8),
        (10.0, -1.0, 8),
        (f64::INFINITY, 10.0, 8),
        (1e300, 10.0, 8), // finite in f64, infinite in the kernel's f32
        (10.0, 10.0, 0),
    ] {
        let got = call(ew, ns, n)
            .unwrap_or_else(|| panic!("compute_horizons({ew}, {ns}, {n}) did not return"));
        let e = got.expect_err(&format!("compute_horizons({ew}, {ns}, {n}) returned Ok"));
        assert!(
            e.contains("cell size") || e.contains("direction"),
            "({ew}, {ns}, {n}): {e}"
        );
    }
}

/// F-C-456: `CudaHorizonContext` reports the device's total memory (cuDeviceTotalMem), not
/// a field called vram_bytes that was always 0. A Tesla T4 has 15 GiB.
#[test]
fn context_reports_the_device_memory() {
    if !enabled() {
        return;
    }
    let ctx = CudaHorizonContext::new(0).unwrap();
    let bytes = ctx.total_memory_bytes.expect("no total memory reported");
    eprintln!("{}: {bytes} bytes", ctx.device_name);
    assert!(bytes >= 1 << 30, "{bytes} bytes");
}
