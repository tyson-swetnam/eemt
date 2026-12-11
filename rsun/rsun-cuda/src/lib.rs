// SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
//
// SPDX-License-Identifier: GPL-2.0-or-later

//! CUDA-accelerated solar radiation computation for rsun.
//!
//! Uses cudarc for CUDA runtime access with NVRTC for JIT kernel compilation (libcuda and
//! libnvrtc 12.x are loaded at run time; see [`cuda_available`]). Grids are limited by the
//! device memory; indices into the horizon table are 64-bit.
//!
//! Two pipelines:
//! - `CudaHorizonContext::compute_horizons()` — horizon pre-computation
//! - `CudaRadiationContext::compute_day()` — full daily radiation with horizon shading

use cudarc::driver::{
    CudaContext, CudaFunction, CudaModule, CudaSlice, LaunchConfig, PushKernelArg,
};
use cudarc::nvrtc;
use rsun_core::horizon::HorizonGrid;
use rsun_core::types::{DayResult, Grid, SolarParams};
use std::sync::Arc;

const HORIZON_KERNEL_SRC: &str = include_str!("kernels/horizon.cu");
const RADIATION_KERNEL_SRC: &str = include_str!("kernels/radiation.cu");

/// Whether the CUDA driver library (`libcuda`) and NVRTC (`libnvrtc`) can be loaded.
///
/// cudarc loads both lazily and *panics* when a library is missing, so without this check
/// every constructor and [`CudaHorizonContext::list_devices`] aborted the process on hosts
/// without an NVIDIA driver instead of returning an error. The probe runs once, with the
/// panic hook silenced for its duration, and the result is cached. Every public entry point
/// of this crate calls it before touching cudarc.
pub fn cuda_available() -> Result<(), String> {
    use std::sync::OnceLock;
    static PROBE: OnceLock<Result<(), String>> = OnceLock::new();
    PROBE
        .get_or_init(|| {
            let hook = std::panic::take_hook();
            std::panic::set_hook(Box::new(|_| {}));
            let probe = |what: &str, f: fn()| {
                std::panic::catch_unwind(f).map_err(|p| {
                    let msg = p
                        .downcast_ref::<String>()
                        .map(String::as_str)
                        .or_else(|| p.downcast_ref::<&str>().copied())
                        .unwrap_or("unknown error");
                    format!("{what} cannot be loaded: {msg}")
                })
            };
            // SAFETY: culib() only loads the shared library and resolves its symbols.
            let r = probe("CUDA driver library (libcuda)", || unsafe {
                cudarc::driver::sys::culib();
            })
            .and_then(|_| {
                probe("NVRTC (libnvrtc 12.x)", || unsafe {
                    cudarc::nvrtc::sys::culib();
                })
            });
            std::panic::set_hook(hook);
            r
        })
        .clone()
}

/// The launch geometry of a kernel over `n` threads: blocks of 256 threads. `Err` when the
/// block count does not fit CUDA's grid dimension (2^31 - 1 blocks in x).
fn launch_config(n: usize) -> Result<LaunchConfig, String> {
    let block_size = 256u32;
    let blocks = u32::try_from(n.div_ceil(block_size as usize))
        .ok()
        .filter(|&b| b <= i32::MAX as u32)
        .ok_or_else(|| format!("{n} threads exceed CUDA's grid size"))?;
    Ok(LaunchConfig {
        grid_dim: (blocks, 1, 1),
        block_dim: (block_size, 1, 1),
        shared_mem_bytes: 0,
    })
}

/// `v` as the `int` a kernel argument takes; `Err` naming `what` when it does not fit.
fn kernel_int(v: usize, what: &str) -> Result<i32, String> {
    i32::try_from(v).map_err(|_| format!("{what} {v} exceeds the kernels' int range"))
}

// ==========================================================================
// Horizon Pipeline
// ==========================================================================

/// `Err` unless the arguments of [`CudaHorizonContext::compute_horizons`] are valid: both
/// cell sizes positive and finite in f64 and in the kernel's f32, at least one direction,
/// and `dem.rows * dem.cols` values. The CPU (`rsun_core::horizon::compute_horizons`)
/// asserts the same and `HorizonPipeline::compute` returns `Err`; unchecked, a NaN cell
/// size made the kernel's march endless (F-C-560) and 0 gave all-zero horizons.
pub fn check_horizon_inputs(
    dem: &Grid,
    ew_res: f64,
    ns_res: f64,
    n_directions: usize,
) -> Result<(), String> {
    let ok = |v: f64| v.is_finite() && v > 0.0 && (v as f32).is_finite() && v as f32 > 0.0;
    if !(ok(ew_res) && ok(ns_res)) {
        return Err(format!(
            "CUDA horizons: the cell size must be positive and finite (in metres), got \
             {ew_res} x {ns_res}"
        ));
    }
    if n_directions == 0 {
        return Err("CUDA horizons: the number of directions must be > 0".to_string());
    }
    if dem.data.len() != dem.rows * dem.cols {
        return Err(format!(
            "CUDA horizons: the DEM holds {} values for {} x {} cells",
            dem.data.len(),
            dem.rows,
            dem.cols
        ));
    }
    Ok(())
}

/// CUDA context for horizon computation.
pub struct CudaHorizonContext {
    ctx: Arc<CudaContext>,
    pub device_name: String,
    /// The device's total memory [bytes] (cuDeviceTotalMem); `None` when the driver did
    /// not report it.
    pub total_memory_bytes: Option<usize>,
}

impl CudaHorizonContext {
    pub fn new(device_idx: usize) -> Result<Self, String> {
        cuda_available()?;
        let ctx = CudaContext::new(device_idx)
            .map_err(|e| format!("Failed to create CUDA context on device {device_idx}: {e}"))?;
        let device_name = ctx
            .name()
            .unwrap_or_else(|_| format!("CUDA device {device_idx}"));
        // SAFETY: cu_device() is the device of a live context made by CudaContext::new.
        let total_memory_bytes =
            unsafe { cudarc::driver::result::device::total_mem(ctx.cu_device()) }.ok();
        Ok(CudaHorizonContext {
            ctx,
            device_name,
            total_memory_bytes,
        })
    }

    /// Horizon angles [radians] of every pixel of `dem` in `n_directions` directions, as
    /// `rsun_core::horizon::compute_horizons` computes them. `Err` (before anything runs
    /// on the device) when the cell size is not positive and finite, also as the kernel's
    /// f32, when `n_directions` is 0, or when the DEM holds the wrong number of values; see
    /// [`check_horizon_inputs`].
    pub fn compute_horizons(
        &self,
        dem: &Grid,
        ew_res: f64,
        ns_res: f64,
        n_directions: usize,
    ) -> Result<HorizonGrid, String> {
        check_horizon_inputs(dem, ew_res, ns_res, n_directions)?;
        let rows = dem.rows;
        let cols = dem.cols;
        let n_pixels = rows * cols;

        let validity: Vec<i32> = (0..n_pixels)
            .map(|i| {
                if dem.is_nodata(i / cols, i % cols) {
                    0i32
                } else {
                    1i32
                }
            })
            .collect();

        let ptx = nvrtc::compile_ptx(HORIZON_KERNEL_SRC)
            .map_err(|e| format!("NVRTC horizon compilation failed: {e}"))?;
        let module = self
            .ctx
            .load_module(ptx)
            .map_err(|e| format!("Failed to load horizon module: {e}"))?;
        let func = module
            .load_function("compute_horizon")
            .map_err(|e| format!("Failed to load compute_horizon: {e}"))?;

        let stream = self.ctx.default_stream();
        let d_dem = stream
            .memcpy_stod(&dem.data)
            .map_err(|e| format!("Failed to upload DEM: {e}"))?;
        let d_validity = stream
            .memcpy_stod(&validity)
            .map_err(|e| format!("Failed to upload validity: {e}"))?;

        let total_angles = n_pixels * n_directions;
        let mut d_angles: CudaSlice<f32> = stream.alloc_zeros(total_angles).map_err(|e| {
            format!(
                "Failed to allocate horizon buffer ({:.1} GB): {e}",
                (total_angles * 4) as f64 / 1e9
            )
        })?;

        // Row, column and direction are kernel ints; the pixel and table indices are 64-bit
        // in the kernel (the table can pass 2^31 values).
        let cfg = launch_config(n_pixels)?;
        let rows_i32 = kernel_int(rows, "rows")?;
        let cols_i32 = kernel_int(cols, "columns")?;
        let n_dirs_i32 = kernel_int(n_directions, "directions")?;
        let ew_res_f32 = ew_res as f32;
        let ns_res_f32 = ns_res as f32;
        let azimuths: Vec<f64> = (0..n_directions)
            .map(|d| 2.0 * std::f64::consts::PI * d as f64 / n_directions as f64)
            .collect();
        // The same f32 march steps as rsun-core, so CPU and CUDA sample the same cells.
        let steps = rsun_core::horizon::march_steps(ew_res, ns_res, &azimuths);

        for (dir, &(dcol, drow)) in steps.iter().enumerate() {
            let dir_i32 = dir as i32;
            unsafe {
                stream
                    .launch_builder(&func)
                    .arg(&d_dem)
                    .arg(&d_validity)
                    .arg(&mut d_angles)
                    .arg(&rows_i32)
                    .arg(&cols_i32)
                    .arg(&n_dirs_i32)
                    .arg(&dir_i32)
                    .arg(&ew_res_f32)
                    .arg(&ns_res_f32)
                    .arg(&dcol)
                    .arg(&drow)
                    .launch(cfg)
            }
            .map_err(|e| format!("Horizon kernel failed (dir {dir}): {e}"))?;
        }

        self.ctx
            .synchronize()
            .map_err(|e| format!("CUDA sync failed: {e}"))?;
        let angles_flat: Vec<f32> = stream
            .memcpy_dtov(&d_angles)
            .map_err(|e| format!("Failed to read back horizons: {e}"))?;

        Ok(HorizonGrid {
            angles: angles_flat,
            rows,
            cols,
            n_directions,
            azimuths,
        })
    }

    /// One line per CUDA device; empty when CUDA is unavailable (see [`cuda_available`]).
    pub fn list_devices() -> Vec<String> {
        if cuda_available().is_err() {
            return Vec::new();
        }
        let count = CudaContext::device_count().unwrap_or(0) as usize;
        (0..count)
            .filter_map(|i| {
                CudaContext::new(i).ok().map(|ctx| {
                    let name = ctx.name().unwrap_or_else(|_| format!("Device {i}"));
                    format!("[{i}] {name}")
                })
            })
            .collect()
    }
}

// ==========================================================================
// Radiation Pipeline
// ==========================================================================

/// CUDA-accelerated full-day radiation computation with horizon shading.
///
/// Each `compute_day()` call launches one kernel that processes all pixels
/// for a single day. The horizon grid and input data are uploaded once and
/// reused across multiple days.
pub struct CudaRadiationContext {
    ctx: Arc<CudaContext>,
    /// Kept so the compiled module outlives every launch of `func`.
    _module: Arc<CudaModule>,
    func: CudaFunction,
    // Persistent GPU buffers (uploaded once, reused for all days)
    d_dem: CudaSlice<f32>,
    d_slope: CudaSlice<f32>,
    d_aspect: CudaSlice<f32>,
    d_lat: CudaSlice<f32>,
    d_validity: CudaSlice<i32>,
    d_horizons: CudaSlice<f32>, // may be empty if no horizons
    n_pixels: usize,
    rows: usize,
    cols: usize,
    n_directions: i32,
    pub device_name: String,
}

impl CudaRadiationContext {
    /// Create a CUDA radiation context, uploading all input data to GPU.
    ///
    /// The `horizons` parameter is optional — pass `None` for no shading.
    /// All data stays on GPU until the context is dropped.
    pub fn new(
        device_idx: usize,
        dem: &Grid,
        slope: &Grid,
        aspect: &Grid,
        lat_grid: &Grid,
        horizons: Option<&HorizonGrid>,
    ) -> Result<Self, String> {
        // The kernel indexes every input with the DEM's pixel index (and the horizon table with
        // pixel * n_directions): reject grids of another shape before anything is uploaded.
        let no_lon = Grid {
            data: vec![0.0; dem.rows * dem.cols],
            rows: dem.rows,
            cols: dem.cols,
            nodata: f32::NAN,
        };
        let probe = SolarParams::default();
        rsun_core::check_inputs(dem, slope, aspect, lat_grid, &no_lon, horizons, &probe)?;
        cuda_available()?;
        let ctx = CudaContext::new(device_idx)
            .map_err(|e| format!("Failed to create CUDA context: {e}"))?;
        let device_name = ctx
            .name()
            .unwrap_or_else(|_| format!("CUDA device {device_idx}"));

        // Compile radiation kernel
        let ptx = nvrtc::compile_ptx(RADIATION_KERNEL_SRC)
            .map_err(|e| format!("NVRTC radiation compilation failed: {e}"))?;
        let module = ctx
            .load_module(ptx)
            .map_err(|e| format!("Failed to load radiation module: {e}"))?;
        let func = module
            .load_function("compute_day_radiation")
            .map_err(|e| format!("Failed to load compute_day_radiation: {e}"))?;

        let rows = dem.rows;
        let cols = dem.cols;
        let n_pixels = rows * cols;
        kernel_int(n_pixels, "pixels")?;

        // Validity mask: a cell is computed when neither its elevation nor its latitude is
        // nodata, as in rsun_core::compute_day. A nodata latitude (NaN or the grid's nodata
        // value, which check_latitudes lets through) used to be computed as a latitude and
        // came back as 0 Wh/m2 where the CPU writes NaN (F-C-562). Horizons come in
        // precomputed, so this mask does not change any obstruction.
        let validity: Vec<i32> = (0..n_pixels)
            .map(|i| {
                let (r, c) = (i / cols, i % cols);
                i32::from(!dem.is_nodata(r, c) && !lat_grid.is_nodata(r, c))
            })
            .collect();

        let stream = ctx.default_stream();

        // Upload all input grids
        let d_dem = stream
            .memcpy_stod(&dem.data)
            .map_err(|e| format!("Failed to upload DEM: {e}"))?;
        let d_slope = stream
            .memcpy_stod(&slope.data)
            .map_err(|e| format!("Failed to upload slope: {e}"))?;
        let d_aspect = stream
            .memcpy_stod(&aspect.data)
            .map_err(|e| format!("Failed to upload aspect: {e}"))?;
        let d_lat = stream
            .memcpy_stod(&lat_grid.data)
            .map_err(|e| format!("Failed to upload lat: {e}"))?;
        let d_validity = stream
            .memcpy_stod(&validity)
            .map_err(|e| format!("Failed to upload validity: {e}"))?;

        // Upload horizon grid if provided
        let (d_horizons, n_directions) = if let Some(hg) = horizons {
            let dh = stream
                .memcpy_stod(&hg.angles)
                .map_err(|e| format!("Failed to upload horizons: {e}"))?;
            (dh, kernel_int(hg.n_directions, "directions")?)
        } else {
            // Allocate a tiny dummy buffer (CUDA needs a valid pointer)
            let dh: CudaSlice<f32> = stream
                .alloc_zeros(1)
                .map_err(|e| format!("Failed to allocate dummy: {e}"))?;
            (dh, 0i32)
        };

        ctx.synchronize()
            .map_err(|e| format!("Upload sync failed: {e}"))?;

        Ok(CudaRadiationContext {
            ctx,
            _module: module,
            func,
            d_dem,
            d_slope,
            d_aspect,
            d_lat,
            d_validity,
            d_horizons,
            n_pixels,
            rows,
            cols,
            n_directions,
            device_name,
        })
    }

    /// Compute radiation for a single day. Returns DayResult with glob_rad and insol_time.
    ///
    /// This dispatches one kernel covering all pixels. The kernel handles
    /// the full sunrise→sunset time loop, solar geometry, beam/diffuse/reflected
    /// radiation, and horizon shadow checks per pixel.
    pub fn compute_day(&self, params: &SolarParams) -> Result<DayResult, String> {
        // A step <= 0 never ends the kernel's time loop; reject what rsun-core rejects.
        params.validate()?;
        let stream = self.ctx.default_stream();

        // Allocate output buffers (fresh each day since kernel overwrites)
        let mut d_glob_rad: CudaSlice<f32> = stream
            .alloc_zeros(self.n_pixels)
            .map_err(|e| format!("Failed to allocate glob_rad: {e}"))?;
        let mut d_insol: CudaSlice<f32> = stream
            .alloc_zeros(self.n_pixels)
            .map_err(|e| format!("Failed to allocate insol_time: {e}"))?;

        // Pre-compute day-level constants on CPU (cheap)
        let decl = rsun_core::solar::declination(params.day) as f32;
        let g_norm_extra =
            rsun_core::solar::corrected_solar_constant(params.day, params.solar_constant) as f32;

        // The kernel's pixel index is an int; its horizon-table index is 64-bit.
        let n_pixels_i32 = kernel_int(self.n_pixels, "pixels")?;
        let step_f32 = params.step as f32;
        let linke_f32 = params.linke as f32;
        let albedo_f32 = params.albedo as f32;
        let n_dirs = self.n_directions;

        let cfg = launch_config(self.n_pixels)?;

        unsafe {
            stream
                .launch_builder(&self.func)
                .arg(&self.d_dem)
                .arg(&self.d_slope)
                .arg(&self.d_aspect)
                .arg(&self.d_lat)
                .arg(&self.d_validity)
                .arg(&self.d_horizons)
                .arg(&mut d_glob_rad)
                .arg(&mut d_insol)
                .arg(&n_pixels_i32)
                .arg(&step_f32)
                .arg(&linke_f32)
                .arg(&albedo_f32)
                .arg(&n_dirs)
                .arg(&decl)
                .arg(&g_norm_extra)
                .launch(cfg)
        }
        .map_err(|e| format!("Radiation kernel failed: {e}"))?;

        self.ctx
            .synchronize()
            .map_err(|e| format!("Radiation sync failed: {e}"))?;

        // Read back results
        let glob_data: Vec<f32> = stream
            .memcpy_dtov(&d_glob_rad)
            .map_err(|e| format!("Failed to read glob_rad: {e}"))?;
        let insol_data: Vec<f32> = stream
            .memcpy_dtov(&d_insol)
            .map_err(|e| format!("Failed to read insol_time: {e}"))?;

        let mut glob_grid = Grid::new(self.rows, self.cols, f32::NAN);
        glob_grid.data = glob_data;
        let mut insol_grid = Grid::new(self.rows, self.cols, f32::NAN);
        insol_grid.data = insol_data;

        Ok(DayResult {
            day: params.day,
            glob_rad: glob_grid,
            insol_time: insol_grid,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// F-C-560: the argument check of compute_horizons runs without a GPU.
    #[test]
    fn horizon_inputs_are_checked() {
        let dem = Grid::new(3, 4, 1000.0);
        assert_eq!(check_horizon_inputs(&dem, 10.0, 10.0, 8), Ok(()));
        for (ew, ns) in [
            (f64::NAN, 10.0),
            (10.0, f64::NAN),
            (0.0, 10.0),
            (10.0, -1.0),
            (f64::INFINITY, 10.0),
            (1e300, 10.0),
            (1e-300, 10.0),
        ] {
            let e = check_horizon_inputs(&dem, ew, ns, 8).unwrap_err();
            assert!(e.contains("cell size"), "{ew} x {ns}: {e}");
        }
        assert!(check_horizon_inputs(&dem, 10.0, 10.0, 0)
            .unwrap_err()
            .contains("directions"));
        let short = Grid {
            data: vec![0.0; 11],
            rows: 3,
            cols: 4,
            nodata: f32::NAN,
        };
        assert!(check_horizon_inputs(&short, 10.0, 10.0, 8).is_err());
    }
}
