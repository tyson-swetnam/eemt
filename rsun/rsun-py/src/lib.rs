// SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
//
// SPDX-License-Identifier: GPL-2.0-or-later

//! Python bindings for rsun solar radiation library.
//!
//! Provides:
//! - rsun.compute_day() — single-day radiation from 2-D elevation/latitude/longitude arrays
//! - rsun.compute_day_from_file() — single-day radiation from a GeoTIFF DEM
//! - rsun.compute_terrain() — slope/aspect from DEM
//! - rsun.gpu_info() — list available GPU adapters

use numpy::{PyArray1, PyArray2, PyArrayMethods, PyReadonlyArray2, PyUntypedArrayMethods};
use pyo3::exceptions::PyValueError;
use pyo3::prelude::*;
use rsun_core::types::{Grid, SolarParams};
use std::sync::{Mutex, OnceLock};

/// Convert a 2-D array-like to an rsun Grid (row-major float32, NaN = nodata).
///
/// rsun-core reads a flat row-major buffer, so the input is first passed through
/// `numpy.require(obj, float32, ["C_CONTIGUOUS", "ALIGNED"])`: Fortran-ordered arrays,
/// strided views and unaligned buffers are copied into a C-ordered aligned array (they used to
/// be read in memory order, panic in `as_slice().unwrap()`, or both), and float64 input is
/// converted.
fn numpy_to_grid(py: Python<'_>, obj: &Bound<'_, PyAny>, name: &str) -> PyResult<Grid> {
    let numpy = py.import("numpy")?;
    let arr = numpy.call_method1("require", (obj, "float32", vec!["C_CONTIGUOUS", "ALIGNED"]))?;
    let arr: PyReadonlyArray2<'_, f32> = arr
        .extract()
        .map_err(|_| PyValueError::new_err(format!("{name} must be a 2-D array of numbers")))?;
    let shape = arr.shape();
    let (rows, cols) = (shape[0], shape[1]);
    let data: Vec<f32> = arr
        .as_slice()
        .map_err(|e| PyValueError::new_err(format!("{name}: {e}")))?
        .to_vec();
    Ok(Grid {
        data,
        rows,
        cols,
        nodata: f32::NAN,
    })
}

/// Move an rsun Grid into a numpy 2-D array (the data is not copied).
fn grid_to_numpy(py: Python<'_>, grid: Grid) -> PyResult<Bound<'_, PyArray2<f32>>> {
    let (rows, cols) = (grid.rows, grid.cols);
    PyArray1::from_vec(py, grid.data).reshape([rows, cols])
}

/// Result of a single-day computation, returned to Python.
///
/// `glob_rad` and `insol_time` are numpy arrays made once, when the result is created:
/// every access returns the same array, without a copy.
#[pyclass]
struct DayResult {
    #[pyo3(get)]
    day: u16,
    /// The backend that computed the result: "cpu" or "wgpu (<adapter>)". The backends
    /// differ in precision (CPU f64, GPU f32).
    #[pyo3(get)]
    backend: String,
    /// Global radiation [Wh/m²]
    #[pyo3(get)]
    glob_rad: Py<PyArray2<f32>>,
    /// Insolation time [hours]
    #[pyo3(get)]
    insol_time: Py<PyArray2<f32>>,
}

/// A day computed without the GIL, before its grids become numpy arrays.
struct Day {
    day: u16,
    backend: String,
    glob_rad: Grid,
    insol_time: Grid,
}

impl Day {
    fn into_py(self, py: Python<'_>) -> PyResult<DayResult> {
        Ok(DayResult {
            day: self.day,
            backend: self.backend,
            glob_rad: grid_to_numpy(py, self.glob_rad)?.unbind(),
            insol_time: grid_to_numpy(py, self.insol_time)?.unbind(),
        })
    }
}

/// The wgpu device and radiation pipeline, made on first use and kept for the process
/// (every call used to build both, which took longer than a small day's computation).
///
/// It sits behind a mutex, so one GPU computation runs at a time, as when the calls held
/// the GIL. The calls now release the GIL, and wgpu 24 keeps error scopes per device, not
/// per thread (one stack in `ErrorSinkRaw`): two threads using the device at once could pop
/// each other's scopes, so one call would be blamed for the other's out-of-memory or
/// validation error and fall back to the CPU while the failing call went on.
struct Gpu {
    ctx: rsun_gpu::context::GpuContext,
    pipeline: rsun_gpu::pipeline::RadiationPipeline,
}

/// The process's [`Gpu`], or `None` when there is no usable wgpu adapter (decided once).
fn gpu() -> Option<&'static Mutex<Gpu>> {
    static GPU: OnceLock<Option<Mutex<Gpu>>> = OnceLock::new();
    GPU.get_or_init(|| {
        let ctx = rsun_gpu::context::GpuContext::new()?;
        let pipeline = rsun_gpu::pipeline::RadiationPipeline::new(&ctx);
        Some(Mutex::new(Gpu { ctx, pipeline }))
    })
    .as_ref()
}

/// Run one day on the wgpu GPU when `use_gpu` is true and an adapter exists, else on the
/// CPU. Inputs are checked first (parameters and shapes); `Err` is the message of a
/// ValueError. A GPU that cannot take the grid (e.g. above its binding limit) falls back to
/// the CPU, as a missing adapter does; `Day::backend` records which one computed the
/// result. Called without the GIL.
fn run_day(
    dem: &Grid,
    slope: &Grid,
    aspect: &Grid,
    lat: &Grid,
    lon: &Grid,
    params: &SolarParams,
    use_gpu: bool,
) -> Result<Day, String> {
    rsun_core::check_inputs(dem, slope, aspect, lat, lon, None, params)?;
    if use_gpu {
        // A poisoned lock (a panic during an earlier GPU call) means the CPU from then on.
        if let Some(Ok(g)) = gpu().map(Mutex::lock) {
            let gpu_day = rsun_gpu::buffers::GpuBuffers::new(&g.ctx, dem, slope, aspect, lat)
                .and_then(|buffers| g.pipeline.compute_day(&g.ctx, &buffers, params));
            if let Ok(result) = gpu_day {
                return Ok(Day {
                    day: params.day,
                    backend: format!("wgpu ({})", g.ctx.adapter_name),
                    glob_rad: result.glob_rad,
                    insol_time: result.insol_time,
                });
            }
        }
    }
    let result = rsun_core::compute_day(dem, slope, aspect, lat, lon, None, params);
    Ok(Day {
        day: params.day,
        backend: "cpu".to_string(),
        glob_rad: result.glob_rad,
        insol_time: result.insol_time,
    })
}

/// `ValueError` unless both cell sizes are positive and finite. Horn's gradient divides by
/// 8 ew_res and 8 ns_res, so the cell size has no default anywhere in the bindings (SDR-034).
fn check_cell_size(ew_res: f64, ns_res: f64) -> PyResult<()> {
    for (name, v) in [("ew_res", ew_res), ("ns_res", ns_res)] {
        if !(v.is_finite() && v > 0.0) {
            return Err(PyValueError::new_err(format!(
                "{name} must be a positive cell size in metres, got {v}"
            )));
        }
    }
    Ok(())
}

/// Compute solar radiation for a single day.
///
/// Args:
///     dem: 2D numpy array of elevation [meters] (row 0 = north edge)
///     lat: 2D numpy array of latitude [radians], in [-pi/2, pi/2] (NaN = nodata; other
///         values, e.g. degrees, raise ValueError)
///     lon: 2D numpy array of longitude [radians]
///     day: Day of year (1-366)
///     ew_res: East-west cell size [meters], keyword-only and required (SDR-034)
///     ns_res: North-south cell size [meters], keyword-only and required (SDR-034)
///     step: Time step in decimal hours (default 0.5)
///     linke: Linke turbidity factor in [1, 8] (default 1.9, SDR-069)
///     albedo: Surface albedo (default 0.2)
///     gpu: Use GPU if available (default True)
///
/// Returns:
///     DayResult with .glob_rad and .insol_time numpy arrays and .backend
#[pyfunction]
#[pyo3(signature = (dem, lat, lon, day, *, ew_res, ns_res, step=0.5, linke=1.9, albedo=0.2, gpu=true))]
#[allow(clippy::too_many_arguments)]
fn compute_day(
    py: Python<'_>,
    dem: &Bound<'_, PyAny>,
    lat: &Bound<'_, PyAny>,
    lon: &Bound<'_, PyAny>,
    day: u16,
    ew_res: f64,
    ns_res: f64,
    step: f64,
    linke: f64,
    albedo: f64,
    gpu: bool,
) -> PyResult<DayResult> {
    // Horn's gradient divides by 8 ew_res and 8 ns_res (Horn 1981 p. 18; GRASS r.slope.aspect
    // main.c:811-812): a cell size of 1 m on a 10 m DEM turned a 2-degree slope into 19.25
    // degrees, so there is no default.
    check_cell_size(ew_res, ns_res)?;
    let dem_grid = numpy_to_grid(py, dem, "dem")?;
    let lat_grid = numpy_to_grid(py, lat, "lat")?;
    let lon_grid = numpy_to_grid(py, lon, "lon")?;

    let params = SolarParams {
        day,
        step,
        linke,
        albedo,
        solar_constant: 1367.0,
    };
    // Terrain and radiation run without the GIL, so other Python threads keep running.
    let day = py.detach(|| {
        let (slope_grid, aspect_grid) = rsun_core::terrain::slope_aspect(&dem_grid, ew_res, ns_res);
        run_day(
            &dem_grid,
            &slope_grid,
            &aspect_grid,
            &lat_grid,
            &lon_grid,
            &params,
            gpu,
        )
    });
    day.map_err(PyValueError::new_err)?.into_py(py)
}

/// Compute solar radiation from a GeoTIFF DEM file.
///
/// Reads the DEM, computes lat/lon from its CRS, slope/aspect, and runs radiation for the
/// specified day. The DEM must be north-up in a projected CRS in metres (a geographic or
/// non-metre CRS raises ValueError: reproject it first).
///
/// Args:
///     dem_path: Path to GeoTIFF DEM file
///     day: Day of year (1-366)
///     step: Time step in decimal hours (default 0.5)
///     linke: Linke turbidity factor in [1, 8] (default 1.9, SDR-069)
///     albedo: Surface albedo (default 0.2)
///     gpu: Use GPU if available (default True)
///
/// Returns:
///     DayResult with .glob_rad and .insol_time numpy arrays
#[pyfunction]
#[pyo3(signature = (dem_path, day, step=0.5, linke=1.9, albedo=0.2, gpu=true))]
fn compute_day_from_file(
    py: Python<'_>,
    dem_path: &str,
    day: u16,
    step: f64,
    linke: f64,
    albedo: f64,
    gpu: bool,
) -> PyResult<DayResult> {
    let params = SolarParams {
        day,
        step,
        linke,
        albedo,
        solar_constant: 1367.0,
    };
    // Reading, terrain and radiation run without the GIL.
    let day = py.detach(|| {
        let (dem_grid, geo) =
            rsun_core::io::read_geotiff(dem_path).map_err(pyo3::exceptions::PyIOError::new_err)?;
        // Elevations and the cell size in metres (a geographic or non-metre CRS, or
        // elevations in feet, is a ValueError).
        rsun_core::io::check_elevation_unit(dem_path).map_err(PyValueError::new_err)?;
        let (ew_res, ns_res) = rsun_core::io::cell_size_metres(&geo, dem_grid.rows, dem_grid.cols)
            .map_err(PyValueError::new_err)?;
        let (lat_grid, lon_grid) =
            rsun_core::io::compute_latlon_grid(dem_grid.rows, dem_grid.cols, &geo)
                .map_err(PyValueError::new_err)?;
        let (slope_grid, aspect_grid) = rsun_core::terrain::slope_aspect(&dem_grid, ew_res, ns_res);
        run_day(
            &dem_grid,
            &slope_grid,
            &aspect_grid,
            &lat_grid,
            &lon_grid,
            &params,
            gpu,
        )
        .map_err(PyValueError::new_err)
    });
    day?.into_py(py)
}

/// List available GPU adapters.
///
/// Returns:
///     List of dicts with 'name', 'backend', 'device_type' and 'max_buffer_bytes' (strings).
///     'max_buffer_bytes' is the adapter's wgpu max_buffer_size limit in bytes, the largest
///     buffer it can create; wgpu reports no memory size (a Tesla T4 on Vulkan reports
///     18446744073709551615), so it is not the GPU's memory.
#[pyfunction]
fn gpu_info() -> Vec<std::collections::HashMap<String, String>> {
    rsun_gpu::context::GpuContext::list_adapters()
        .into_iter()
        .map(|a| {
            let mut m = std::collections::HashMap::new();
            m.insert("name".to_string(), a.name);
            m.insert("backend".to_string(), a.backend);
            m.insert("device_type".to_string(), a.device_type);
            m.insert(
                "max_buffer_bytes".to_string(),
                a.max_buffer_bytes.to_string(),
            );
            m
        })
        .collect()
}

/// A pair of 2-D float32 arrays returned to Python.
type ArrayPair<'py> = (Bound<'py, PyArray2<f32>>, Bound<'py, PyArray2<f32>>);

/// Compute slope and aspect from a 2D elevation array.
///
/// Args:
///     dem: 2D numpy array of elevation [meters] (row 0 = north edge)
///     ew_res: East-west cell size [meters], required (SDR-034)
///     ns_res: North-south cell size [meters], required (SDR-034)
///
/// Returns:
///     Tuple of (slope, aspect) numpy arrays.
///     slope in radians, aspect in degrees (clockwise from north).
#[pyfunction]
#[pyo3(signature = (dem, ew_res, ns_res))]
fn compute_terrain<'py>(
    py: Python<'py>,
    dem: &Bound<'_, PyAny>,
    ew_res: f64,
    ns_res: f64,
) -> PyResult<ArrayPair<'py>> {
    // A default of 1.0 turned a 2-degree slope on a 10 m DEM into 19.25 degrees.
    check_cell_size(ew_res, ns_res)?;
    let dem_grid = numpy_to_grid(py, dem, "dem")?;
    let (slope, aspect) = py.detach(|| rsun_core::terrain::slope_aspect(&dem_grid, ew_res, ns_res));
    Ok((grid_to_numpy(py, slope)?, grid_to_numpy(py, aspect)?))
}

/// rsun Python module
// `gil_used = true` keeps the PyO3 0.23 declaration: since PyO3 0.28 modules
// default to `gil_used = false`, which on free-threaded CPython would stop the
// interpreter from re-enabling the GIL on import. Free-threaded support is a
// separate decision, not part of the dependency upgrade. (Plain `//` comment on
// purpose: `///` lines here become the module's Python `__doc__`.)
#[pymodule(gil_used = true)]
fn rsun(m: &Bound<'_, PyModule>) -> PyResult<()> {
    m.add_function(wrap_pyfunction!(compute_day, m)?)?;
    m.add_function(wrap_pyfunction!(compute_day_from_file, m)?)?;
    m.add_function(wrap_pyfunction!(gpu_info, m)?)?;
    m.add_function(wrap_pyfunction!(compute_terrain, m)?)?;
    m.add_class::<DayResult>()?;
    Ok(())
}
