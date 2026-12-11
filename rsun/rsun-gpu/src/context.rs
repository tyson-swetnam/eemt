// SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
//
// SPDX-License-Identifier: GPL-2.0-or-later

//! GPU device and queue management via wgpu.
//!
//! Handles adapter discovery, device creation, and provides
//! the GPU context needed by all compute operations.

/// GPU compute context — holds the wgpu device and queue.
pub struct GpuContext {
    pub device: wgpu::Device,
    pub queue: wgpu::Queue,
    pub adapter_name: String,
    pub backend: String,
    /// The adapter's `max_buffer_size` limit [bytes]: the largest buffer the device can
    /// create. wgpu reports no memory size (a Tesla T4 on Vulkan reports u64::MAX here), so
    /// this is not the GPU's memory (F-C-456).
    pub max_buffer_bytes: u64,
}

/// Information about an available GPU adapter.
#[derive(Debug, Clone)]
pub struct GpuInfo {
    pub name: String,
    pub backend: String,
    pub device_type: String,
    /// The adapter's `max_buffer_size` limit [bytes], not its memory size (see
    /// [`GpuContext::max_buffer_bytes`]).
    pub max_buffer_bytes: u64,
}

/// The wgpu back ends rsun-gpu uses: Vulkan, Metal, DX12 (and WebGPU in a browser), not
/// OpenGL. [`GpuContext::list_adapters`], [`GpuContext::with_index`] and
/// [`GpuContext::new`] all use this set, so the index `rsun info` prints for an adapter is
/// the index that selects it.
pub const BACKENDS: wgpu::Backends = wgpu::Backends::PRIMARY;

impl GpuContext {
    /// Create a GPU context on the default adapter, preferring high-performance discrete
    /// GPUs. `None` if there is no usable adapter; [`Self::try_new`] says why.
    pub fn new() -> Option<Self> {
        Self::try_new(None).ok()
    }

    /// Create a GPU context on adapter `index` of [`Self::list_adapters`]. `None` if it does
    /// not exist or cannot be used; [`Self::try_new`] says why.
    pub fn with_index(index: usize) -> Option<Self> {
        Self::try_new(Some(index)).ok()
    }

    /// Create a GPU context on adapter `index` of [`Self::list_adapters`], or on the default
    /// adapter for `None`; `Err` says why there is none.
    ///
    /// The device is requested with the adapter's own limits, so the largest buffer and
    /// storage binding rsun-gpu can use are what the adapter supports
    /// ([`Self::check_binding`] refuses larger grids). Fixed limits above an adapter's
    /// (16 GiB buffers, 1 GiB bindings) used to make `request_device` fail on every adapter
    /// below them, e.g. Mesa lavapipe (2 GiB buffers, 128 MiB bindings), and the failure
    /// read as "no GPU".
    pub fn try_new(index: Option<usize>) -> Result<Self, String> {
        let _guard = creation_lock();
        pollster::block_on(Self::new_async(index))
    }

    async fn new_async(device_index: Option<usize>) -> Result<Self, String> {
        let instance = wgpu::Instance::new(&wgpu::InstanceDescriptor {
            backends: BACKENDS,
            ..Default::default()
        });

        let adapter = if let Some(idx) = device_index {
            let adapters = instance.enumerate_adapters(BACKENDS);
            let n = adapters.len();
            adapters
                .into_iter()
                .nth(idx)
                .ok_or_else(|| format!("wgpu adapter {idx} does not exist ({n} adapters)"))?
        } else {
            instance
                .request_adapter(&wgpu::RequestAdapterOptions {
                    power_preference: wgpu::PowerPreference::HighPerformance,
                    compatible_surface: None,
                    force_fallback_adapter: false,
                })
                .await
                .ok_or_else(|| "no wgpu adapter is available".to_string())?
        };

        let info = adapter.get_info();
        let adapter_name = info.name.clone();
        let backend = format!("{:?}", info.backend);
        let limits = adapter.limits();
        let max_buffer_bytes = limits.max_buffer_size;

        let (device, queue) = adapter
            .request_device(
                &wgpu::DeviceDescriptor {
                    label: Some("rsun-gpu"),
                    required_features: wgpu::Features::empty(),
                    required_limits: limits,
                    memory_hints: wgpu::MemoryHints::Performance,
                },
                None,
            )
            .await
            .map_err(|e| format!("wgpu adapter {adapter_name} ({backend}): no device: {e}"))?;

        Ok(GpuContext {
            device,
            queue,
            adapter_name,
            backend,
            max_buffer_bytes,
        })
    }

    /// The device's `max_storage_buffer_binding_size` [bytes]: the largest buffer a shader
    /// can bind whole (the adapter's limit, e.g. 2 GiB - 1 on a Tesla T4).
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
    ///
    /// wgpu 24 keeps one error-scope stack per device, not per thread, so a context must not
    /// run two computations at once: another thread's pop would take this call's scopes.
    /// Callers that share a context between threads serialise its use (rsun-py holds its
    /// device behind a mutex).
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

    /// List the adapters of the [`BACKENDS`] rsun-gpu uses; the position in this list is the
    /// index [`Self::with_index`] takes.
    pub fn list_adapters() -> Vec<GpuInfo> {
        let _guard = creation_lock();
        let instance = wgpu::Instance::new(&wgpu::InstanceDescriptor {
            backends: BACKENDS,
            ..Default::default()
        });

        instance
            .enumerate_adapters(BACKENDS)
            .into_iter()
            .map(|adapter| {
                let info = adapter.get_info();
                GpuInfo {
                    name: info.name,
                    backend: format!("{:?}", info.backend),
                    device_type: format!("{:?}", info.device_type),
                    max_buffer_bytes: adapter.limits().max_buffer_size,
                }
            })
            .collect()
    }
}

/// Serialises wgpu instance and device creation within the process. On the NVIDIA Vulkan
/// driver (535.216.03, Tesla T4) threads that created instances and devices at the same time
/// hung now and then: the rsun-gpu test binaries, whose tests run in parallel, hung in 11 of
/// 40 runs without this lock and in none of 40 with one test thread.
fn creation_lock() -> std::sync::MutexGuard<'static, ()> {
    static LOCK: std::sync::Mutex<()> = std::sync::Mutex::new(());
    // A panic while holding the lock leaves nothing to repair.
    LOCK.lock().unwrap_or_else(|e| e.into_inner())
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
