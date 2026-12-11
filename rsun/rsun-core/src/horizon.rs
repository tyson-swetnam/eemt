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

/// Earth radius used for the curvature drop [m] (r.horizon, SDR-037 A).
pub const EARTH_RADIUS_M: f64 = 6_371_000.0;

/// Earth-curvature drop of a point at horizontal distance `l` [m]: `L² / (2R)`
/// (registry `horizon.curvature_drop`, the approximate form r.horizon uses).
pub fn curvature_drop(l: f64) -> f64 {
    l * l / (2.0 * EARTH_RADIUS_M)
}

/// Tangent of the horizon angle seen from elevation `z0` over samples `(L_k, z_k)`
/// (distance [m], elevation [m]): `max(0, max_k (z_k - z0 - L_k²/(2R)) / L_k)` (registry
/// `horizon.height`, SDR-037 A; r.horizon main.c:1063-1119), folded left from 0 as r.horizon
/// does. Undefined samples are left out by the caller (they never obstruct).
pub fn horizon_tan(z0: f64, samples: impl IntoIterator<Item = (f64, f64)>) -> f64 {
    samples.into_iter().fold(0.0, |t, (l, z)| {
        let r = (z - z0 - curvature_drop(l)) / l;
        if t < r {
            r
        } else {
            t
        }
    })
}

/// Raster step `(dcol, drow)` of one march step for each direction: the step length is
/// `s = (ew_res + ns_res) / 2` (r.horizon's `dist = 1`), the compass direction `az` moves
/// `+s sin(az) / ew_res` columns and `-s cos(az) / ns_res` rows (row 0 is the north edge;
/// registry `horizon.direction_vector`). Rounded to f32 so that rsun-core, CUDA and WGSL
/// march along exactly the same positions (the GPU kernels receive these values).
pub fn march_steps(ew_res: f64, ns_res: f64, azimuths: &[f64]) -> Vec<(f32, f32)> {
    let s = 0.5 * (ew_res + ns_res);
    azimuths
        .iter()
        .map(|az| {
            (
                (az.sin() * s / ew_res) as f32,
                (-az.cos() * s / ns_res) as f32,
            )
        })
        .collect()
}

/// Whole-cell offset of a march position `x` cells from the pixel along one axis: the
/// nearest integer; a position exactly half-way between two cells goes away from the pixel
/// when `away` is true and towards it otherwise.
///
/// The march uses `away = true` for columns (east-west) and `false` for rows (north-south),
/// as GRASS r.horizon resolves these positions in effect. r.horizon derives each direction
/// from a 1e-4 rad step in latitude and longitude projected back to the grid (main.c:
/// 1170-1206), scaling the east component by the prime-vertical radius N and the north
/// component by the meridional radius M < N; every direction is turned slightly towards the
/// east-west axis, so its exact half-cell positions fall just beyond the half east-west and
/// just short of it north-south. With this rule rsun reproduces r.horizon in the
/// 30-degree directions where the march lands on half-cell positions (on `mcn_10m`
/// relabelled to a CRS without meridian convergence: cells off by more than 1/300 rad
/// 0.62-0.64 -> 0.003-0.013 in compass 120, 210, 240, 330); round-half-up
/// (`floor(x + 0.5)`, rsun before) differed there on about two thirds of the cells
/// (rsun/scripts/compare_horizons_grass.sh, SDR-037 A). The rule is symmetric under
/// east-west and north-south mirroring; rsun keeps grid directions otherwise.
pub fn cell_offset(x: f64, away: bool) -> f64 {
    let fl = x.floor();
    let fr = x - fl;
    if fr > 0.5 || (fr == 0.5 && (x > 0.0) == away) {
        fl + 1.0
    } else {
        fl
    }
}

/// Compute horizon angles for every pixel in `dem` using ray-marching.
///
/// # Arguments
/// * `dem` - Elevation grid (metres). Nodata cells never obstruct; a nodata pixel gets
///   horizon 0 in every direction (as r.horizon writes; compute_day skips such pixels).
/// * `ew_res` - East–west pixel size in metres (> 0).
/// * `ns_res` - North–south pixel size in metres (> 0).
/// * `n_directions` - Number of azimuth directions.  Common values: 8, 16, 36.
///
/// Directions are evenly spaced starting at azimuth 0 (North), clockwise; see
/// [`pixel_horizons`] for the march (r.horizon semantics, SDR-037 A).
///
/// Returns a `HorizonGrid` where every angle is in **radians** in [0, π/2].
pub fn compute_horizons(dem: &Grid, ew_res: f64, ns_res: f64, n_directions: usize) -> HorizonGrid {
    use std::f64::consts::PI;

    assert!(n_directions > 0, "n_directions must be > 0");
    assert!(ew_res > 0.0 && ns_res > 0.0, "resolutions must be positive");

    let rows = dem.rows;
    let cols = dem.cols;

    // Direction d has compass azimuth 2π d / N (0 = North, clockwise).
    let azimuths: Vec<f64> = (0..n_directions)
        .map(|d| 2.0 * PI * d as f64 / n_directions as f64)
        .collect();
    let steps = march_steps(ew_res, ns_res, &azimuths);

    let n_pixels = rows * cols;

    // Compute horizon angles in parallel over pixels.
    let angles_flat: Vec<f32> = (0..n_pixels)
        .into_par_iter()
        .flat_map(|pixel_idx| {
            march_pixel(
                dem,
                pixel_idx / cols,
                pixel_idx % cols,
                ew_res,
                ns_res,
                &steps,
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
    march_pixel(
        dem,
        row,
        col,
        ew_res,
        ns_res,
        &march_steps(ew_res, ns_res, azimuths),
    )
}

/// The ray march of one pixel (r.horizon semantics, SDR-037 A). Step k of direction d is at
/// raster position `(col + k dcol, row + k drow)`, computed by multiplication (no accumulated
/// rounding) and rounded to the nearest cell by [`cell_offset`] (the same rule in all three
/// back ends). A sampled cell contributes at the distance between its centre and the pixel's
/// centre, `L = hypot(Δcol ew_res, Δrow ns_res)` (not the nominal march length, which
/// overstates the horizon off the cardinal directions), with the Earth-curvature drop; nodata
/// cells never obstruct; the march ends at the grid edge. The maximum is [`horizon_tan`]
/// (registry `horizon.height`) over [`march_samples`].
fn march_pixel(
    dem: &Grid,
    row: usize,
    col: usize,
    ew_res: f64,
    ns_res: f64,
    steps: &[(f32, f32)],
) -> Vec<f32> {
    let mut out = vec![0.0_f32; steps.len()];
    if dem.is_nodata(row, col) {
        return out;
    }
    let z0 = dem.get(row, col) as f64;
    for (d, &step) in steps.iter().enumerate() {
        let samples = march_samples(dem, row, col, ew_res, ns_res, step);
        out[d] = horizon_tan(z0, samples).atan() as f32;
    }
    out
}

/// The samples `(L_k, z_k)` of one ray of [`march_pixel`]: the cells the ray passes, in
/// order, with the distance between their centre and the pixel's centre, skipping the pixel
/// itself and nodata cells, up to the grid edge.
fn march_samples(
    dem: &Grid,
    row: usize,
    col: usize,
    ew_res: f64,
    ns_res: f64,
    (dcol, drow): (f32, f32),
) -> impl Iterator<Item = (f64, f64)> + '_ {
    let (dcol, drow) = (dcol as f64, drow as f64);
    let (rows, cols) = (dem.rows as f64, dem.cols as f64);
    (1..)
        .map(move |k| {
            // k * d is exact in f64 (d is an f32 value), so ties are seen exactly.
            let kf = k as f64;
            (
                row as f64 + cell_offset(kf * drow, false),
                col as f64 + cell_offset(kf * dcol, true),
            )
        })
        .take_while(move |&(r, c)| r >= 0.0 && r < rows && c >= 0.0 && c < cols)
        .filter_map(move |(r, c)| {
            let (ri, ci) = (r as usize, c as usize);
            if (ri == row && ci == col) || dem.is_nodata(ri, ci) {
                return None;
            }
            let l = ((c - col as f64) * ew_res).hypot((r - row as f64) * ns_res);
            Some((l, dem.get(ri, ci) as f64))
        })
}
