// SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
//
// SPDX-License-Identifier: GPL-2.0-or-later

//! F-C-562 (review): `CudaRadiationContext` treats a cell whose latitude is nodata (NaN, or
//! the latitude grid's own nodata value) as nodata, as `rsun_core::compute_day` does. Its
//! validity mask used to come from the DEM alone, so such a cell was computed with a NaN
//! (or sentinel) latitude and came back as a number instead of NaN.
//!
//! Runs with `RSUN_GPU_TESTS=1` on a host with an NVIDIA GPU (CUDA 12 NVRTC); prints
//! SKIPPED otherwise.

use rsun_core::types::{Grid, SolarParams};
use rsun_cuda::CudaRadiationContext;

fn enabled() -> bool {
    let on = std::env::var("RSUN_GPU_TESTS").is_ok_and(|v| v == "1");
    if !on {
        eprintln!("SKIPPED: set RSUN_GPU_TESTS=1 on a host with an NVIDIA GPU (CUDA 12)");
    }
    on
}

fn filled(v: f32) -> Grid {
    let mut g = Grid::new(5, 5, f32::NAN);
    g.data.fill(v);
    g
}

#[test]
fn nodata_latitude_cell_is_nodata_as_on_the_cpu() {
    if !enabled() {
        return;
    }
    let dem = filled(1000.0);
    let slope = filled(0.0);
    let aspect = filled(0.0);
    let lon = filled((-106.5f32).to_radians());
    let mut lat = filled(35.8f32.to_radians());
    lat.nodata = -9999.0;
    lat.set(2, 2, f32::NAN);
    lat.set(1, 3, -9999.0);
    let p = SolarParams {
        day: 172,
        step: 0.25,
        linke: 1.9,
        albedo: 0.2,
        solar_constant: 1367.0,
    };

    let cpu = rsun_core::compute_day(&dem, &slope, &aspect, &lat, &lon, None, &p);
    let gpu = CudaRadiationContext::new(0, &dem, &slope, &aspect, &lat, None)
        .and_then(|ctx| ctx.compute_day(&p))
        .unwrap();
    for i in 0..25 {
        let (cg, ct) = (cpu.glob_rad.data[i], cpu.insol_time.data[i]);
        let (g, t) = (gpu.glob_rad.data[i], gpu.insol_time.data[i]);
        if i == 2 * 5 + 2 || i == 5 + 3 {
            assert!(cg.is_nan() && ct.is_nan(), "CPU cell {i}: {cg}, {ct}");
            assert!(
                g.is_nan() && t.is_nan(),
                "CUDA cell {i} with nodata latitude: glob {g}, insol {t} (CPU: NaN)"
            );
        } else {
            assert!(cg > 0.0 && g.is_finite(), "cell {i}: CPU {cg}, CUDA {g}");
            let rel = (g as f64 - cg as f64).abs() / cg as f64;
            assert!(rel < 1e-3, "cell {i}: CPU {cg}, CUDA {g}");
        }
    }
}
