// SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
//
// SPDX-License-Identifier: GPL-2.0-or-later

//! CPU (rsun-core, f64) against the wgpu WGSL shaders and the CUDA kernels (both f32) on
//! the synthetic 30-degree planes of the GRASS fixtures and on `sol/examples/mcn_10m.tif`,
//! days 1, 80, 172, 266 and 355 at a step of 0.25 h, and days 172 and 355 at steps of 0.1 h
//! and 1/60 h (one minute, the smallest step of the pipeline's --step-minutes): steps that
//! are not binary fractions, so that a sample time accumulated in f32 (`t += step`) drifts
//! from t_1 + k step (F-C-561). Runs only with `RSUN_GPU_TESTS=1` on a host with an NVIDIA
//! GPU (CUDA 12 NVRTC, Vulkan); prints SKIPPED otherwise. This is the GPU acceptance check
//! of the direction conventions: the three back ends must agree on every pixel, so a
//! convention applied to one kernel and not another fails here.
//!
//! Compared: daily global irradiation and insolation time without horizons (CPU, WGSL,
//! CUDA); with 36-direction CPU horizons fed to CPU and CUDA (WGSL radiation has no
//! shading); and the horizon angles themselves (CPU, WGSL, CUDA).
//!
//! Tolerances (stated before the comparison; f32 unit roundoff u = 6e-8):
//! * daily global irradiation: each sample's irradiance carries an f32 relative error of a
//!   few hundred u (trigonometry, exp, pow); the daily sum of <= 50 samples (step 0.25 h)
//!   stays below 1e-4 relative, and so does the f32 sum of <= 1000 samples (step 1/60 h),
//!   whose rounding adds at most about 1000 u / 2 = 3e-5. A pixel whose first or last sample has the sun within f32 rounding of
//!   the horizon or of the surface plane can gain or lose that sample in f32: such pixels
//!   (insolation time differing by exactly one step) are counted, not failed, and must stay
//!   below 0.5 % of the valid pixels; their global irradiation may differ by that sample.
//! * horizon angles: f32 positions and atan2 differ from f64 by < 1e-5 rad, except where
//!   the rounding of a ray position to a cell changes which cell is sampled (an exact tie
//!   or an f32-accumulated position); those directions are counted and must stay below
//!   0.5 % of the angles.

#![cfg(feature = "cuda")]

use rsun_core::horizon::{compute_horizons, HorizonGrid};
use rsun_core::types::{DayResult, Grid, SolarParams};
use rsun_gpu::buffers::GpuBuffers;
use rsun_gpu::context::GpuContext;
use rsun_gpu::pipeline::{HorizonPipeline, RadiationPipeline};

const DAYS: [u16; 5] = [1, 80, 172, 266, 355];
/// Days and steps [h] of the fine-step comparison (steps that are not binary fractions).
const FINE_DAYS: [u16; 2] = [172, 355];
const FINE_STEPS: [f64; 2] = [0.1, 1.0 / 60.0];
const DIRECTIONS: usize = 36;
const GLOB_REL_TOL: f64 = 1e-4;
const SAMPLE_FLIP_SHARE: f64 = 0.005;
const HORIZON_ABS_TOL: f64 = 1e-5;
const HORIZON_OUTLIER_SHARE: f64 = 0.005;

fn enabled() -> bool {
    let on = std::env::var("RSUN_GPU_TESTS").is_ok_and(|v| v == "1");
    if !on {
        eprintln!("SKIPPED: set RSUN_GPU_TESTS=1 on a host with an NVIDIA GPU (CUDA + Vulkan)");
    }
    on
}

struct Inputs {
    name: String,
    dem: Grid,
    slope: Grid,
    aspect: Grid,
    lat: Grid,
    lon: Grid,
    ew_res: f64,
    ns_res: f64,
}

/// A 200 x 200 plane of 10 m cells sloping 30 degrees towards `facing`, at 32.51 N (the
/// geometry of the GRASS fixtures).
fn plane(facing: char) -> Inputs {
    let (n, res) = (200usize, 10.0f64);
    let t = 30f64.to_radians().tan();
    let mut dem = Grid::new(n, n, f32::NAN);
    for r in 0..n {
        for c in 0..n {
            let (x, y) = ((c as f64 - 100.0) * res, (100.0 - r as f64) * res);
            let z = match facing {
                'N' => 1500.0 - t * y,
                'S' => 1500.0 + t * y,
                'E' => 1500.0 - t * x,
                _ => 1500.0 + t * x,
            };
            dem.set(r, c, z as f32);
        }
    }
    let (slope, aspect) = rsun_core::terrain::slope_aspect(&dem, res, res);
    let lat = Grid {
        data: vec![32.510247_f32.to_radians(); n * n],
        rows: n,
        cols: n,
        nodata: f32::NAN,
    };
    let lon = Grid {
        data: vec![(-111.0_f32).to_radians(); n * n],
        rows: n,
        cols: n,
        nodata: f32::NAN,
    };
    Inputs {
        name: format!("plane_{facing}"),
        dem,
        slope,
        aspect,
        lat,
        lon,
        ew_res: res,
        ns_res: res,
    }
}

fn mcn_10m() -> Inputs {
    let path = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../sol/examples/mcn_10m.tif"
    );
    let (dem, geo) = rsun_core::io::read_geotiff(path).expect("sol/examples/mcn_10m.tif");
    let (slope, aspect) = rsun_core::terrain::slope_aspect(&dem, geo.x_res, geo.y_res);
    let (lat, lon) = rsun_core::io::compute_latlon_grid(dem.rows, dem.cols, &geo).unwrap();
    Inputs {
        name: "mcn_10m".into(),
        dem,
        slope,
        aspect,
        lat,
        lon,
        ew_res: geo.x_res,
        ns_res: geo.y_res,
    }
}

/// Pixel-wise comparison of one back end with the CPU. Returns a description and whether
/// it is within the tolerances above.
fn compare(label: &str, got: &DayResult, cpu: &DayResult, step: f64) -> (String, bool) {
    let (mut n, mut n_flip, mut n_insol, mut n_glob, mut n_nan) = (0usize, 0, 0, 0, 0);
    // relative global differences of the pixels whose insolation time agrees, and of all
    let (mut rels, mut all): (Vec<f64>, Vec<f64>) = (Vec::new(), Vec::new());
    for i in 0..cpu.glob_rad.data.len() {
        let (gc, gg) = (cpu.glob_rad.data[i] as f64, got.glob_rad.data[i] as f64);
        let (ic, ig) = (cpu.insol_time.data[i] as f64, got.insol_time.data[i] as f64);
        if gc.is_nan() || gg.is_nan() {
            n_nan += (gc.is_nan() != gg.is_nan()) as usize;
            continue;
        }
        n += 1;
        let rel = (gg - gc).abs() / gc.abs().max(1.0);
        all.push(rel);
        let d_insol = (ic - ig).abs();
        if d_insol > 1e-4 {
            // a sample gained or lost at the edge of the day or of the lit period
            if (d_insol - step).abs() < 1e-4 {
                n_flip += 1;
            } else {
                n_insol += 1;
            }
            continue;
        }
        rels.push(rel);
        if rel > GLOB_REL_TOL {
            n_glob += 1;
        }
    }
    let q = |v: &mut Vec<f64>, p: f64| -> f64 {
        if v.is_empty() {
            return 0.0;
        }
        v.sort_by(|a, b| a.partial_cmp(b).unwrap());
        v[((v.len() - 1) as f64 * p) as usize]
    };
    let ok = n > 0
        && n_glob == 0
        && n_insol == 0
        && n_nan == 0
        && (n_flip as f64) <= SAMPLE_FLIP_SHARE * n as f64;
    (
        format!(
            "{label}: {n} px; glob rel diff (same insol) median {:.2e} p99 {:.2e} max {:.2e}, \
             (all px) max {:.2e}; > tol {n_glob}; insol differs by one step {n_flip}, by more \
             {n_insol}; NaN mismatches {n_nan} -> {}",
            q(&mut rels, 0.5),
            q(&mut rels, 0.99),
            q(&mut rels, 1.0),
            q(&mut all, 1.0),
            if ok { "ok" } else { "FAIL" }
        ),
        ok,
    )
}

fn compare_horizons(label: &str, got: &[f32], cpu: &HorizonGrid) -> (String, bool) {
    let mut n_out = 0usize;
    let mut max = 0.0f64;
    for (a, b) in got.iter().zip(&cpu.angles) {
        let d = (*a as f64 - *b as f64).abs();
        if d > HORIZON_ABS_TOL {
            n_out += 1;
        }
        max = max.max(d);
    }
    let ok =
        got.len() == cpu.angles.len() && n_out as f64 <= HORIZON_OUTLIER_SHARE * got.len() as f64;
    (
        format!(
            "{label}: {} angles; |diff| > {HORIZON_ABS_TOL:e} rad: {n_out}; max {max:.3e} rad -> {}",
            got.len(),
            if ok { "ok" } else { "FAIL" }
        ),
        ok,
    )
}

#[test]
fn cpu_wgsl_cuda_agree() {
    if !enabled() {
        return;
    }
    let ctx = GpuContext::new().expect("RSUN_GPU_TESTS=1 but no wgpu adapter");
    eprintln!("wgpu adapter: {} ({})", ctx.adapter_name, ctx.backend);
    let mut failures = Vec::new();
    let mut inputs: Vec<Inputs> = ['N', 'E', 'S', 'W'].into_iter().map(plane).collect();
    inputs.push(mcn_10m());
    for inp in &inputs {
        let Inputs {
            dem,
            slope,
            aspect,
            lat,
            lon,
            ..
        } = inp;
        // Horizons: CPU, WGSL, CUDA.
        let hz_cpu = compute_horizons(dem, inp.ew_res, inp.ns_res, DIRECTIONS);
        let buffers = GpuBuffers::new(&ctx, dem, slope, aspect, lat).unwrap();
        let hp = HorizonPipeline::new(&ctx);
        let hbuf = hp
            .create_buffer(&ctx, buffers.n_pixels, DIRECTIONS as u32)
            .unwrap();
        hp.compute(&ctx, &buffers, &hbuf, inp.ew_res, inp.ns_res)
            .unwrap();
        let hz_wgsl = hp.readback(&ctx, &hbuf).unwrap();
        let hz_cuda = rsun_cuda::CudaHorizonContext::new(0)
            .and_then(|c| c.compute_horizons(dem, inp.ew_res, inp.ns_res, DIRECTIONS))
            .expect("CUDA horizons");
        for (label, got) in [("WGSL", &hz_wgsl), ("CUDA", &hz_cuda.angles)] {
            let (msg, ok) = compare_horizons(
                &format!("{} horizons {label} vs CPU", inp.name),
                got,
                &hz_cpu,
            );
            eprintln!("{msg}");
            if !ok {
                failures.push(msg);
            }
        }

        let rp = RadiationPipeline::new(&ctx);
        let cuda_plain =
            rsun_cuda::CudaRadiationContext::new(0, dem, slope, aspect, lat, None).unwrap();
        let cuda_shaded =
            rsun_cuda::CudaRadiationContext::new(0, dem, slope, aspect, lat, Some(&hz_cpu))
                .unwrap();
        let runs = DAYS.iter().map(|&d| (d, 0.25)).chain(
            FINE_DAYS
                .iter()
                .flat_map(|&d| FINE_STEPS.iter().map(move |&s| (d, s))),
        );
        for (day, step) in runs {
            let p = SolarParams {
                day,
                step,
                linke: 1.9,
                albedo: 0.2,
                solar_constant: 1367.0,
            };
            let cpu = rsun_core::compute_day(dem, slope, aspect, lat, lon, None, &p);
            let wgsl = rp.compute_day(&ctx, &buffers, &p).unwrap();
            let cuda = cuda_plain.compute_day(&p).unwrap();
            let cpu_h = rsun_core::compute_day(dem, slope, aspect, lat, lon, Some(&hz_cpu), &p);
            let cuda_h = cuda_shaded.compute_day(&p).unwrap();
            for (label, got, reference) in [
                ("WGSL vs CPU, no horizons", &wgsl, &cpu),
                ("CUDA vs CPU, no horizons", &cuda, &cpu),
                ("CUDA vs CPU, CPU horizons", &cuda_h, &cpu_h),
            ] {
                let (msg, ok) = compare(
                    &format!("{} d{day} step {step:.4} {label}", inp.name),
                    got,
                    reference,
                    p.step,
                );
                eprintln!("{msg}");
                if !ok {
                    failures.push(msg);
                }
            }
        }
    }
    assert!(failures.is_empty(), "\n{}", failures.join("\n"));
}
