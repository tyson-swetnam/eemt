// SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
//
// SPDX-License-Identifier: GPL-2.0-or-later

//! GPU device and queue management via wgpu.
//!
//! Handles adapter discovery, device creation, and provides
//! the GPU context needed by all compute operations.

use wgpu;

/// GPU compute context — holds the wgpu device and queue.
pub struct GpuContext {
    pub device: wgpu::Device,
    pub queue: wgpu::Queue,
    pub adapter_name: String,
    pub backend: String,
    /// The adapter's `max_buffer_size` limit [bytes] (not its memory size).
    pub vram_bytes: u64,
}

/// Information about an available GPU adapter.
#[derive(Debug, Clone)]
pub struct GpuInfo {
    pub name: String,
    pub backend: String,
    pub device_type: String,
    pub vram_bytes: u64,
}

impl GpuContext {
    /// Create a GPU context, preferring high-performance discrete GPUs.
    ///
    /// Returns None if no suitable GPU is found.
    pub fn new() -> Option<Self> {
        pollster::block_on(Self::new_async(None))
    }

    /// Create a GPU context using a specific adapter index from `list_adapters()`.
    pub fn with_index(index: usize) -> Option<Self> {
        pollster::block_on(Self::new_async(Some(index)))
    }

    async fn new_async(device_index: Option<usize>) -> Option<Self> {
        let instance = wgpu::Instance::new(&wgpu::InstanceDescriptor {
            backends: wgpu::Backends::VULKAN | wgpu::Backends::METAL | wgpu::Backends::DX12,
            ..Default::default()
        });

        let adapter = if let Some(idx) = device_index {
            let adapters: Vec<_> = instance
                .enumerate_adapters(
                    wgpu::Backends::VULKAN | wgpu::Backends::METAL | wgpu::Backends::DX12,
                )
                .into_iter()
                .collect();
            if idx >= adapters.len() {
                return None;
            }
            adapters.into_iter().nth(idx)?
        } else {
            instance
                .request_adapter(&wgpu::RequestAdapterOptions {
                    power_preference: wgpu::PowerPreference::HighPerformance,
                    compatible_surface: None,
                    force_fallback_adapter: false,
                })
                .await?
        };

        let info = adapter.get_info();
        let adapter_name = info.name.clone();
        let backend = format!("{:?}", info.backend);
        let vram_bytes = adapter.limits().max_buffer_size;

        let (device, queue) = adapter
            .request_device(
                &wgpu::DeviceDescriptor {
                    label: Some("rsun-gpu"),
                    required_features: wgpu::Features::empty(),
                    required_limits: wgpu::Limits {
                        max_storage_buffer_binding_size: 1 << 30, // 1 GB per binding
                        max_buffer_size: 1 << 34,                 // 16 GB (u64)
                        max_compute_workgroup_size_x: 256,
                        max_compute_workgroup_size_y: 256,
                        max_compute_invocations_per_workgroup: 256,
                        ..wgpu::Limits::default()
                    },
                    memory_hints: wgpu::MemoryHints::Performance,
                },
                None,
            )
            .await
            .ok()?;

        Some(GpuContext {
            device,
            queue,
            adapter_name,
            backend,
            vram_bytes,
        })
    }

    /// The device's `max_storage_buffer_binding_size` [bytes]: the largest buffer a shader
    /// can bind whole (rsun-gpu requests 1 GiB).
    pub fn max_binding_bytes(&self) -> u64 {
        self.device.limits().max_storage_buffer_binding_size as u64
    }

    /// `Err` when a storage buffer of `bytes` cannot be bound whole on this device (or
    /// allocated at all). wgpu reports such a binding as a validation error, and its
    /// default handler panics; rsun-gpu checks first so that callers get an error they can
    /// act on (F-C-451).
    pub fn check_binding(&self, what: &str, bytes: u64) -> Result<(), String> {
        let limit = self.max_binding_bytes();
        let max_buffer = self.device.limits().max_buffer_size;
        if bytes > limit || bytes > max_buffer {
            return Err(format!(
                "{what} needs a {bytes}-byte storage buffer; this device binds at most \
                 {limit} bytes (max buffer {max_buffer} bytes)"
            ));
        }
        Ok(())
    }

    /// Capture validation and out-of-memory errors of the calls that follow, instead of
    /// letting wgpu's default handler panic. Pair with [`Self::pop_error_scopes`].
    pub(crate) fn push_error_scopes(&self) {
        self.device.push_error_scope(wgpu::ErrorFilter::OutOfMemory);
        self.device.push_error_scope(wgpu::ErrorFilter::Validation);
    }

    /// End the scopes opened by [`Self::push_error_scopes`]; the first captured error, if
    /// any, becomes `Err`.
    pub(crate) fn pop_error_scopes(&self, what: &str) -> Result<(), String> {
        let validation = pollster::block_on(self.device.pop_error_scope());
        let oom = pollster::block_on(self.device.pop_error_scope());
        match validation.or(oom) {
            Some(e) => Err(format!("{what}: wgpu error: {e}")),
            None => Ok(()),
        }
    }

    /// List all available GPU adapters.
    pub fn list_adapters() -> Vec<GpuInfo> {
        let instance = wgpu::Instance::new(&wgpu::InstanceDescriptor {
            backends: wgpu::Backends::all(),
            ..Default::default()
        });

        instance
            .enumerate_adapters(wgpu::Backends::all())
            .into_iter()
            .map(|adapter| {
                let info = adapter.get_info();
                GpuInfo {
                    name: info.name,
                    backend: format!("{:?}", info.backend),
                    device_type: format!("{:?}", info.device_type),
                    vram_bytes: adapter.limits().max_buffer_size,
                }
            })
            .collect()
    }
}

/// Map a staging buffer that holds one 4-byte value per element and copy it out.
pub(crate) fn read_staging<T: bytemuck::Pod>(
    ctx: &GpuContext,
    staging: &wgpu::Buffer,
    what: &str,
) -> Result<Vec<T>, String> {
    let buffer_slice = staging.slice(..);
    let (tx, rx) = std::sync::mpsc::channel();
    buffer_slice.map_async(wgpu::MapMode::Read, move |result| {
        // The receiver lives until the poll below has run the callback.
        let _ = tx.send(result);
    });
    ctx.device.poll(wgpu::Maintain::Wait);
    rx.recv()
        .map_err(|_| format!("{what}: the map callback did not run"))?
        .map_err(|e| format!("{what} failed: {e}"))?;

    let data = buffer_slice.get_mapped_range();
    let result: Vec<T> = bytemuck::cast_slice(&data).to_vec();
    drop(data);
    staging.unmap();
    Ok(result)
}
