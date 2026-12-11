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
