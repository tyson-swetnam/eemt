// SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
//
// SPDX-License-Identifier: GPL-2.0-or-later

//! Gating of the rsun-gpu tests, which need a real GPU adapter (`mod support;`).
//!
//! The tests run only when `RSUN_GPU_TESTS=1`; otherwise each prints "SKIPPED" and returns,
//! so `cargo test --workspace` passes on machines without a GPU (CI). When the variable is
//! set, a missing adapter is a failure, not a skip. On an NVIDIA host the container needs
//! `--gpus`, `NVIDIA_DRIVER_CAPABILITIES=all` and `VK_ICD_FILENAMES` pointing at an ICD file
//! for `libEGL_nvidia.so.0`.

#![allow(dead_code)]

#[path = "../../../rsun-core/tests/common/mod.rs"]
pub mod core_common;

use rsun_gpu::context::GpuContext;

/// Environment variable that enables the GPU tests.
pub const GPU_TESTS_ENV: &str = "RSUN_GPU_TESTS";

/// Whether the GPU tests are enabled (prints a SKIPPED line when not).
pub fn enabled() -> bool {
    let on = std::env::var(GPU_TESTS_ENV).is_ok_and(|v| v == "1");
    if !on {
        eprintln!(
            "SKIPPED: set {GPU_TESTS_ENV}=1 to run the GPU tests (a GPU adapter is required)"
        );
    }
    on
}

/// A wgpu context, or `None` when the GPU tests are disabled. Panics when they are enabled
/// and no adapter is available.
pub fn gpu() -> Option<GpuContext> {
    if !enabled() {
        return None;
    }
    Some(GpuContext::new().expect("RSUN_GPU_TESTS=1 but no wgpu adapter is available"))
}

/// Tolerances of a WGSL (f32) day against rsun-core (f64), as in
/// rsun-cli/tests/backend_parity.rs: each sample's irradiance carries an f32 relative error
/// of a few hundred unit roundoffs, so the daily sum stays below 1e-4 relative; a pixel whose
/// first or last sample has the sun within f32 rounding of the horizon or of the surface
/// plane may gain or lose that one sample (its insolation time then differs by exactly one
/// step), which is counted, not failed, up to 0.5 % of the valid pixels.
pub const GLOB_REL_TOL: f64 = 1e-4;
pub const SAMPLE_FLIP_SHARE: f64 = 0.005;

/// Pixel-wise comparison of a GPU day with the CPU day. Panics (with `label`) unless: the
/// NaN masks are identical, at least one pixel is compared, every pixel whose insolation
/// time agrees has a global irradiation within [`GLOB_REL_TOL`], and pixels one sample apart
/// are at most [`SAMPLE_FLIP_SHARE`] of the compared ones. Returns the number of compared
/// (non-NaN) pixels.
pub fn assert_day_matches_cpu(
    label: &str,
    got: &rsun_core::types::DayResult,
    cpu: &rsun_core::types::DayResult,
    step: f64,
) -> usize {
    assert_eq!(got.glob_rad.data.len(), cpu.glob_rad.data.len(), "{label}");
    let (mut n, mut n_flip, mut n_nan, mut max_rel) = (0usize, 0usize, 0usize, 0.0f64);
    let mut bad: Vec<String> = Vec::new();
    for i in 0..cpu.glob_rad.data.len() {
        let (gc, gg) = (cpu.glob_rad.data[i] as f64, got.glob_rad.data[i] as f64);
        let (ic, ig) = (cpu.insol_time.data[i] as f64, got.insol_time.data[i] as f64);
        if gc.is_nan() || gg.is_nan() || ic.is_nan() || ig.is_nan() {
            if gc.is_nan() != gg.is_nan() || ic.is_nan() != ig.is_nan() {
                n_nan += 1;
            }
            continue;
        }
        n += 1;
        let d_insol = (ic - ig).abs();
        if d_insol > 1e-4 {
            if (d_insol - step).abs() < 1e-4 {
                n_flip += 1;
            } else if bad.len() < 5 {
                bad.push(format!("pixel {i}: insol {ig} vs {ic}"));
            }
            continue;
        }
        let rel = (gg - gc).abs() / gc.abs().max(1.0);
        max_rel = max_rel.max(rel);
        if rel > GLOB_REL_TOL && bad.len() < 5 {
            bad.push(format!("pixel {i}: glob {gg} vs {gc} (rel {rel:.2e})"));
        }
    }
    eprintln!(
        "{label}: {n} px compared, max rel glob diff {max_rel:.2e}, one-sample flips {n_flip}, \
         NaN mismatches {n_nan}"
    );
    assert!(n > 0, "{label}: no pixel could be compared");
    assert_eq!(n_nan, 0, "{label}: NaN masks differ in {n_nan} pixels");
    assert!(bad.is_empty(), "{label}: outside tolerance: {bad:?}");
    assert!(
        n_flip as f64 <= SAMPLE_FLIP_SHARE * n as f64,
        "{label}: {n_flip} of {n} pixels gain or lose a sample"
    );
    n
}
