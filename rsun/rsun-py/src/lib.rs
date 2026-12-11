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

use numpy::{PyArray2, PyReadonlyArray2, PyUntypedArrayMethods};
use pyo3::exceptions::PyValueError;
use pyo3::prelude::*;
use rsun_core::types::{Grid, SolarParams};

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

/// Convert an rsun Grid to a numpy 2D array.
fn grid_to_numpy<'py>(py: Python<'py>, grid: &Grid) -> Bound<'py, PyArray2<f32>> {
    PyArray2::from_vec2(py, &grid_to_vec2(grid)).unwrap()
}

fn grid_to_vec2(grid: &Grid) -> Vec<Vec<f32>> {
    (0..grid.rows)
        .map(|r| (0..grid.cols).map(|c| grid.get(r, c)).collect())
        .collect()
}

/// Result of a single-day computation, returned to Python.
#[pyclass]
struct DayResult {
    #[pyo3(get)]
    day: u16,
    /// The backend that computed the result: "cpu" or "wgpu (<adapter>)". The backends
    /// differ in precision (CPU f64, GPU f32).
    #[pyo3(get)]
    backend: String,
    glob_rad_grid: Grid,
    insol_time_grid: Grid,
}

#[pymethods]
impl DayResult {
    /// Global radiation as numpy array [Wh/m²]
    #[getter]
    fn glob_rad<'py>(&self, py: Python<'py>) -> Bound<'py, PyArray2<f32>> {
        grid_to_numpy(py, &self.glob_rad_grid)
    }

    /// Insolation time as numpy array [hours]
    #[getter]
    fn insol_time<'py>(&self, py: Python<'py>) -> Bound<'py, PyArray2<f32>> {
        grid_to_numpy(py, &self.insol_time_grid)
    }
}

/// Run one day on the wgpu GPU when `gpu` is true and an adapter exists, else on the CPU.
/// Inputs are checked first (parameters and shapes) and reported as ValueError. A GPU that
/// cannot take the grid (e.g. above its binding limit) falls back to the CPU, as a missing
/// adapter does; `DayResult.backend` records which one computed the result.
fn run_day(
    dem: &Grid,
    slope: &Grid,
    aspect: &Grid,
    lat: &Grid,
    lon: &Grid,
    params: &SolarParams,
    gpu: bool,
) -> PyResult<DayResult> {
    rsun_core::check_inputs(dem, slope, aspect, lat, lon, None, params)
        .map_err(PyValueError::new_err)?;
    if gpu {
        if let Some(ctx) = rsun_gpu::context::GpuContext::new() {
            let gpu_day = rsun_gpu::buffers::GpuBuffers::new(&ctx, dem, slope, aspect, lat, lon)
                .and_then(|buffers| {
                    rsun_gpu::pipeline::RadiationPipeline::new(&ctx)
                        .compute_day(&ctx, &buffers, params)
                });
            if let Ok(result) = gpu_day {
                return Ok(DayResult {
                    day: params.day,
                    backend: format!("wgpu ({})", ctx.adapter_name),
                    glob_rad_grid: result.glob_rad,
                    insol_time_grid: result.insol_time,
                });
            }
        }
    }
    let result = rsun_core::compute_day(dem, slope, aspect, lat, lon, None, params);
    Ok(DayResult {
        day: params.day,
        backend: "cpu".to_string(),
        glob_rad_grid: result.glob_rad,
        insol_time_grid: result.insol_time,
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
///     lat: 2D numpy array of latitude [radians]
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

    let (slope_grid, aspect_grid) = rsun_core::terrain::slope_aspect(&dem_grid, ew_res, ns_res);

    let params = SolarParams {
        day,
        step,
        linke,
        albedo,
        solar_constant: 1367.0,
    };
    run_day(
        &dem_grid,
        &slope_grid,
        &aspect_grid,
        &lat_grid,
        &lon_grid,
        &params,
        gpu,
    )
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
    dem_path: &str,
    day: u16,
    step: f64,
    linke: f64,
    albedo: f64,
    gpu: bool,
) -> PyResult<DayResult> {
    let (dem_grid, geo) =
        rsun_core::io::read_geotiff(dem_path).map_err(pyo3::exceptions::PyIOError::new_err)?;
    // The cell size in metres (a geographic or non-metre CRS is a ValueError).
    let (ew_res, ns_res) = rsun_core::io::cell_size_metres(&geo).map_err(PyValueError::new_err)?;

    let (lat_grid, lon_grid) =
        rsun_core::io::compute_latlon_grid(dem_grid.rows, dem_grid.cols, &geo)
            .map_err(PyValueError::new_err)?;

    let (slope_grid, aspect_grid) = rsun_core::terrain::slope_aspect(&dem_grid, ew_res, ns_res);

    let params = SolarParams {
        day,
        step,
        linke,
        albedo,
        solar_constant: 1367.0,
    };
    run_day(
        &dem_grid,
        &slope_grid,
        &aspect_grid,
        &lat_grid,
        &lon_grid,
        &params,
        gpu,
    )
}

/// List available GPU adapters.
///
/// Returns:
///     List of dicts with 'name', 'backend', 'device_type', 'vram_bytes'
#[pyfunction]
fn gpu_info() -> Vec<std::collections::HashMap<String, String>> {
    rsun_gpu::context::GpuContext::list_adapters()
        .into_iter()
        .map(|a| {
            let mut m = std::collections::HashMap::new();
            m.insert("name".to_string(), a.name);
            m.insert("backend".to_string(), a.backend);
            m.insert("device_type".to_string(), a.device_type);
            m.insert("vram_bytes".to_string(), a.vram_bytes.to_string());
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
    let (slope, aspect) = rsun_core::terrain::slope_aspect(&dem_grid, ew_res, ns_res);
    Ok((grid_to_numpy(py, &slope), grid_to_numpy(py, &aspect)))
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
