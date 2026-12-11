// SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
//
// SPDX-License-Identifier: GPL-2.0-or-later

//! GPU-accelerated solar radiation via wgpu compute shaders.
//!
//! Runs rsun-core's daily radiation (without terrain shading) and its horizon march as WGSL
//! compute shaders in single precision, in the same conventions as rsun-core (compass frame,
//! r.sun sample times, r.horizon march). There is no CPU fallback in this crate:
//! `GpuContext::new()` returns `None` without an adapter and the caller chooses what to do
//! (rsun-cli falls back to rsun-core).

pub mod buffers;
pub mod context;
pub mod pipeline;
