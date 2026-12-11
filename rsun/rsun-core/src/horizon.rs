// SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
//
// SPDX-License-Identifier: GPL-2.0-or-later

// Horizon angle calculations using ray-marching.
//
// For each pixel and each azimuth direction, we march outward along the DEM
// and track the maximum elevation angle seen. This gives the horizon angle:
// the angular height of the terrain above the horizontal in each direction.

use crate::types::Grid;
use rayon::prelude::*;

/// Stores pre-computed horizon angles for every pixel in a DEM grid.
///
/// Layout: `angles[row * cols * n_directions + col * n_directions + dir_idx]`
pub struct HorizonGrid {
    pub angles: Vec<f32>,
    pub rows: usize,
    pub cols: usize,
    pub n_directions: usize,
    /// Direction azimuths in radians, evenly spaced over [0, 2π).
    pub azimuths: Vec<f64>,
}

impl HorizonGrid {
    /// Return the slice of horizon angles for pixel (row, col).
    /// Length is `n_directions`.
    pub fn get_angles(&self, row: usize, col: usize) -> &[f32] {
        let base = (row * self.cols + col) * self.n_directions;
        &self.angles[base..base + self.n_directions]
    }

    /// Linearly interpolate horizon angle for an arbitrary azimuth (radians).
    ///
    /// Wraps at 2π so that azimuths outside [0, 2π) are handled correctly.
    pub fn interpolate(&self, row: usize, col: usize, azimuth: f64) -> f64 {
        interpolate_angles(self.get_angles(row, col), azimuth)
    }
}

/// Whether a sun at altitude `solar_alt` is behind a horizon of altitude `horizon_alt`
/// (radians, same azimuth): strictly lower than the horizon, as GRASS r.sun decides
/// (`horizonHeight > solarAltitude`, rsunlib.c:361; registry row `horizon.shadow_test`,
/// SDR-021 A). A sun exactly on the horizon line is not shadowed.
pub fn is_shadowed(horizon_alt: f64, solar_alt: f64) -> bool {
    horizon_alt > solar_alt
}

/// Linearly interpolate one pixel's horizon angles (`angles[d]` at azimuth `2π d / N`) at
/// `azimuth` (radians, same frame as the grid). Wraps at 2π.
pub fn interpolate_angles(angles: &[f32], azimuth: f64) -> f64 {
    use std::f64::consts::PI;
    let two_pi = 2.0 * PI;
    let n_directions = angles.len();

    // Normalise azimuth to [0, 2π)
    let az = ((azimuth % two_pi) + two_pi) % two_pi;

    let step = two_pi / n_directions as f64;
    let idx_f = az / step;
    let i0 = idx_f.floor() as usize % n_directions;
    let i1 = (i0 + 1) % n_directions;
    let t = idx_f - idx_f.floor();

    let a0 = angles[i0] as f64;
    let a1 = angles[i1] as f64;
    a0 + t * (a1 - a0)
}

/// Compute horizon angles for every pixel in `dem` using ray-marching.
///
/// # Arguments
/// * `dem` - Elevation grid (metres).  `nodata` cells are treated as 0.
/// * `ew_res` - East–west pixel size in metres (> 0).
/// * `ns_res` - North–south pixel size in metres (> 0).
/// * `n_directions` - Number of azimuth directions.  Common values: 8, 16, 36.
///
/// Directions are evenly spaced starting at azimuth 0 (North / +Y direction).
/// Azimuth increases clockwise, consistent with the GRASS r.sun convention.
///
/// Returns a `HorizonGrid` where every angle is in **radians** in [0, π/2].
pub fn compute_horizons(dem: &Grid, ew_res: f64, ns_res: f64, n_directions: usize) -> HorizonGrid {
    use std::f64::consts::PI;

    assert!(n_directions > 0, "n_directions must be > 0");
    assert!(ew_res > 0.0 && ns_res > 0.0, "resolutions must be positive");

    let rows = dem.rows;
    let cols = dem.cols;

    // Direction d has compass azimuth 2π d / N (0 = North, clockwise); see pixel_horizons for
    // the march.
    let azimuths: Vec<f64> = (0..n_directions)
        .map(|d| 2.0 * PI * d as f64 / n_directions as f64)
        .collect();

    let n_pixels = rows * cols;

    // Compute horizon angles in parallel over pixels.
    let angles_flat: Vec<f32> = (0..n_pixels)
        .into_par_iter()
        .flat_map(|pixel_idx| {
            pixel_horizons(
                dem,
                pixel_idx / cols,
                pixel_idx % cols,
                ew_res,
                ns_res,
                &azimuths,
            )
        })
        .collect();

    HorizonGrid {
        angles: angles_flat,
        rows,
        cols,
        n_directions,
        azimuths,
    }
}

/// Horizon angles of one pixel (`row`, `col`) in the directions `azimuths` (radians, 0 = North,
/// clockwise), by the same ray march as [`compute_horizons`]. Radians in [0, π/2].
pub fn pixel_horizons(
    dem: &Grid,
    row: usize,
    col: usize,
    ew_res: f64,
    ns_res: f64,
    azimuths: &[f64],
) -> Vec<f32> {
    let rows = dem.rows;
    let cols = dem.cols;
    let step_dist = 0.5 * (ew_res + ns_res);

    let z_local = if dem.is_nodata(row, col) {
        0.0_f64
    } else {
        dem.get(row, col) as f64
    };

    let mut pixel_angles = vec![0.0_f32; azimuths.len()];

    for (dir_idx, &az) in azimuths.iter().enumerate() {
        // Step vector in pixel coordinates.
        // dx_pix: fractional column step per step_dist
        // dy_pix: fractional row step per step_dist  (north = negative row)
        let dx_m = az.sin(); // eastward component
        let dy_m = az.cos(); // northward component

        let dx_pix = dx_m * step_dist / ew_res;
        let dy_pix = -dy_m * step_dist / ns_res; // negative because row 0 = top

        let mut max_angle: f64 = 0.0;
        let mut cur_col = col as f64 + dx_pix;
        let mut cur_row = row as f64 + dy_pix;
        let mut distance = step_dist;

        loop {
            let r = cur_row.round() as i64;
            let c = cur_col.round() as i64;

            // Stop when out of bounds
            if r < 0 || r >= rows as i64 || c < 0 || c >= cols as i64 {
                break;
            }

            let r = r as usize;
            let c = c as usize;

            let z_remote = if dem.is_nodata(r, c) {
                0.0_f64
            } else {
                dem.get(r, c) as f64
            };

            let angle = (z_remote - z_local).atan2(distance);
            if angle > max_angle {
                max_angle = angle;
            }

            cur_col += dx_pix;
            cur_row += dy_pix;
            distance += step_dist;
        }

        pixel_angles[dir_idx] = max_angle.max(0.0) as f32;
    }

    pixel_angles
}
