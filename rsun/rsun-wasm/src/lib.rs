// SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
//
// SPDX-License-Identifier: GPL-2.0-or-later

//! WebAssembly bindings for rsun solar radiation.
//!
//! Provides CPU-only computation for browser demos with small DEMs (<1M pixels).
//! Uses rsun-core directly (no GPU — WebGPU compute would require async JS interop).
//!
//! Build: wasm-pack build --target web rsun-wasm

use rsun_core::types::{Grid, SolarParams};
use serde::{Deserialize, Serialize};
use wasm_bindgen::prelude::*;

/// Result returned to JavaScript.
#[derive(Serialize, Deserialize)]
pub struct WasmDayResult {
    pub day: u16,
    pub rows: usize,
    pub cols: usize,
    /// Flattened glob_rad array [Wh/m²], row-major
    pub glob_rad: Vec<f32>,
    /// Flattened insol_time array [hours], row-major
    pub insol_time: Vec<f32>,
}

/// Largest DEM the browser binding accepts [cells].
pub const MAX_CELLS: usize = 1_000_000;

/// Compute solar radiation for a single day on a DEM held in a flat row-major array.
///
/// All arrays are flattened row-major f32, row 0 = north edge. Latitude/longitude in
/// radians.
///
/// # Arguments (from JavaScript)
/// * `dem_data` - elevation values [meters], length = rows * cols
/// * `rows` - number of rows
/// * `cols` - number of columns
/// * `latitude` - latitude in radians, in [-pi/2, pi/2] (single value, applied to all
///   pixels; anything else, including NaN, is an error)
/// * `longitude` - longitude in radians (single value)
/// * `day` - day of year (1-366)
/// * `step` - time step in decimal hours (e.g., 0.5)
/// * `ew_res`, `ns_res` - cell sizes in metres (required: Horn's slope divides by them,
///   SDR-034)
///
/// Invalid input throws a JavaScript `Error` with the reason (it used to be returned as a
/// string, or `null`, through the success path).
#[wasm_bindgen]
#[allow(clippy::too_many_arguments)]
pub fn compute_day(
    dem_data: &[f32],
    rows: usize,
    cols: usize,
    latitude: f32,
    longitude: f32,
    day: u16,
    step: f64,
    ew_res: f64,
    ns_res: f64,
) -> Result<JsValue, JsError> {
    let r = compute_day_grid(
        dem_data, rows, cols, latitude, longitude, day, step, ew_res, ns_res,
    )
    .map_err(|e| JsError::new(&e))?;
    serde_wasm_bindgen::to_value(&r).map_err(|e| JsError::new(&e.to_string()))
}

/// The computation behind [`compute_day`], callable (and tested) outside a JavaScript host.
#[allow(clippy::too_many_arguments)]
pub fn compute_day_grid(
    dem_data: &[f32],
    rows: usize,
    cols: usize,
    latitude: f32,
    longitude: f32,
    day: u16,
    step: f64,
    ew_res: f64,
    ns_res: f64,
) -> Result<WasmDayResult, String> {
    let n = rows
        .checked_mul(cols)
        .ok_or("rows * cols overflows".to_string())?;
    if dem_data.len() != n {
        return Err(format!(
            "DEM data length {} does not match rows * cols = {n}",
            dem_data.len()
        ));
    }
    // Limit to ~1M pixels for browser performance
    if n > MAX_CELLS {
        return Err(format!("DEM too large for WASM ({n} > {MAX_CELLS} cells)"));
    }
    for (name, v) in [("ew_res", ew_res), ("ns_res", ns_res)] {
        if !(v.is_finite() && v > 0.0) {
            return Err(format!(
                "{name} must be a positive cell size in metres, got {v}"
            ));
        }
    }
    // One latitude for every cell, so NaN is not nodata here but no latitude at all
    // (F-C-562); rsun_core::check_inputs checks the range again on the grid.
    if !(-std::f32::consts::FRAC_PI_2..=std::f32::consts::FRAC_PI_2).contains(&latitude) {
        return Err(format!(
            "latitude {latitude} is outside [-pi/2, pi/2]: the latitude is in radians"
        ));
    }

    let dem = Grid {
        data: dem_data.to_vec(),
        rows,
        cols,
        nodata: f32::NAN,
    };

    // Compute slope/aspect with the real cell size (Horn 1981 p. 18; SDR-034 A)
    let (slope, aspect) = rsun_core::terrain::slope_aspect(&dem, ew_res, ns_res);

    // Create uniform lat/lon grids
    let mut lat_grid = Grid::new(rows, cols, f32::NAN);
    let mut lon_grid = Grid::new(rows, cols, f32::NAN);
    for r in 0..rows {
        for c in 0..cols {
            if !dem.is_nodata(r, c) {
                lat_grid.set(r, c, latitude);
                lon_grid.set(r, c, longitude);
            }
        }
    }

    let params = SolarParams {
        day,
        step,
        linke: SolarParams::DEFAULT_LINKE, // 1.9, SDR-069
        albedo: 0.2,
        solar_constant: 1367.0,
    };
    rsun_core::check_inputs(&dem, &slope, &aspect, &lat_grid, &lon_grid, None, &params)?;

    let result = rsun_core::compute_day(&dem, &slope, &aspect, &lat_grid, &lon_grid, None, &params);

    Ok(WasmDayResult {
        day,
        rows,
        cols,
        glob_rad: result.glob_rad.data,
        insol_time: result.insol_time.data,
    })
}

/// Get solar declination for a day of year (returns radians).
#[wasm_bindgen]
pub fn declination(day: u16) -> f64 {
    rsun_core::solar::declination(day)
}

/// Get sunrise and sunset times for a latitude and day.
/// Returns [sunrise_hour, sunset_hour].
#[wasm_bindgen]
pub fn sunrise_sunset(latitude_rad: f64, day: u16) -> Vec<f64> {
    let decl = rsun_core::solar::declination(day);
    let (rise, set) = rsun_core::solar::sunrise_sunset(latitude_rad, decl);
    vec![rise, set]
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A 21 x 21 plane of 10 m cells sloping 30 degrees to the south (row 0 = north).
    fn south_plane() -> Vec<f32> {
        let t = 30f64.to_radians().tan();
        (0..21)
            .flat_map(|r| (0..21).map(move |_| (1500.0 + t * 10.0 * (10.0 - r as f64)) as f32))
            .collect()
    }

    /// SDR-034 A: the slope uses the real cell size. The centre of the plane must receive what
    /// rsun-core gives a 30-degree south-facing cell; with the former fixed 1 m cell the Horn
    /// slope was arctan(10 tan 30) = 80.2 degrees.
    #[test]
    fn plane_uses_the_cell_size() {
        let lat = 32.510246936326084f64.to_radians();
        let r = compute_day_grid(
            &south_plane(),
            21,
            21,
            lat as f32,
            0.0,
            355,
            0.5,
            10.0,
            10.0,
        )
        .unwrap();
        let cell = rsun_core::Cell {
            elevation: 1500.0,
            slope: 30f64.to_radians(),
            aspect_deg: 180.0,
            latitude: lat as f32 as f64,
        };
        let p = SolarParams {
            day: 355,
            step: 0.5,
            linke: SolarParams::DEFAULT_LINKE,
            albedo: 0.2,
            solar_constant: 1367.0,
        };
        let (want, _) = rsun_core::cell_day(
            &cell,
            rsun_core::solar::declination(355),
            rsun_core::solar::corrected_solar_constant(355, 1367.0),
            None,
            &p,
        );
        let got = r.glob_rad[10 * 21 + 10] as f64;
        assert!(
            (got - want).abs() < 0.05 * 1e-3 * want,
            "centre {got} Wh m-2, 30-degree south-facing cell {want}"
        );
    }

    #[test]
    fn invalid_input_is_an_error() {
        let dem = south_plane();
        assert!(compute_day_grid(&dem, 20, 21, 0.5, 0.0, 355, 0.5, 10.0, 10.0).is_err());
        assert!(compute_day_grid(&dem, 21, 21, 0.5, 0.0, 355, 0.5, 0.0, 10.0).is_err());
        assert!(compute_day_grid(&dem, 21, 21, 0.5, 0.0, 355, 0.0, 10.0, 10.0).is_err());
        assert!(compute_day_grid(&[], 0, 0, 0.5, 0.0, 355, 0.5, 10.0, 10.0).is_ok());
    }

    /// F-C-562: the latitude is in radians. 35.8 (degrees passed as radians) gave zero
    /// radiation and -100 a plausible-looking day, with no error.
    #[test]
    fn latitude_outside_plus_minus_pi_over_2_is_an_error() {
        let dem = south_plane();
        for lat in [35.8f32, -100.0, f32::INFINITY, f32::NAN] {
            let e = compute_day_grid(&dem, 21, 21, lat, 0.0, 172, 0.5, 10.0, 10.0)
                .err()
                .unwrap_or_else(|| panic!("latitude {lat} accepted"));
            assert!(
                e.contains("latitude") && e.contains("radians"),
                "{lat}: {e}"
            );
        }
        let pole = std::f32::consts::FRAC_PI_2;
        assert!(compute_day_grid(&dem, 21, 21, pole, 0.0, 172, 0.5, 10.0, 10.0).is_ok());
        assert!(compute_day_grid(&dem, 21, 21, -pole, 0.0, 172, 0.5, 10.0, 10.0).is_ok());
    }
}
