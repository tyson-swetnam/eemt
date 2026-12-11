// SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
//
// SPDX-License-Identifier: GPL-2.0-or-later

//! Terrain derivatives: slope and aspect from DEM.
//! Uses 3x3 finite difference method (Horn 1981; SDR-035 A), the gradient GRASS GIS
//! r.slope.aspect uses (r.slope.aspect main.c:811-812).

use crate::types::Grid;

/// Compute slope and aspect from a DEM using Horn's method.
/// Returns (slope_grid, aspect_grid) where:
/// - slope is in radians (0 = flat, pi/2 = vertical)
/// - aspect is the compass azimuth of the downslope direction (the direction the surface
///   faces), degrees clockwise from north in [0, 360): 0 = north, 90 = east, 180 = south,
///   270 = west (registry row `terrain.aspect_compass`, SDR-021 A: `c = atan2(-p, -q) mod 2π`
///   with `p = dz/dx` positive towards east and `q = dz/dy` positive towards north). A cell
///   with zero gradient gets aspect 0; it is flagged as flat by its slope (0), not by the
///   aspect, so a due-north slope (also 0) is not mistaken for flat.
///
/// `ew_res` and `ns_res` are the cell sizes in the same unit as the elevations (metres).
/// Edge pixels are set to nodata.
///
/// ```
/// use rsun_core::{terrain::slope_aspect, types::Grid};
/// // A plane falling 10 m per 10 m cell towards the east (elevation decreases with the column).
/// let mut dem = Grid::new(3, 3, f32::NAN);
/// for r in 0..3 {
///     for c in 0..3 {
///         dem.set(r, c, 100.0 - 10.0 * c as f32);
///     }
/// }
/// let (slope, aspect) = slope_aspect(&dem, 10.0, 10.0);
/// assert!((slope.get(1, 1).to_degrees() - 45.0).abs() < 1e-4);
/// assert!((aspect.get(1, 1) - 90.0).abs() < 1e-4); // faces east: 90, compass frame
/// ```
pub fn slope_aspect(dem: &Grid, ew_res: f64, ns_res: f64) -> (Grid, Grid) {
    let nodata = f32::NAN;
    let mut slope = Grid::new(dem.rows, dem.cols, nodata);
    let mut aspect = Grid::new(dem.rows, dem.cols, nodata);

    // saturating_sub: grids with fewer than 3 rows or columns have no interior cell (and an
    // empty grid must not underflow).
    for r in 1..dem.rows.saturating_sub(1) {
        for c in 1..dem.cols.saturating_sub(1) {
            // Check for nodata in 3x3 neighborhood
            let mut has_nodata = false;
            for dr in 0..3 {
                for dc in 0..3 {
                    if dem.is_nodata(r + dr - 1, c + dc - 1) {
                        has_nodata = true;
                    }
                }
            }
            if has_nodata {
                continue;
            }

            let z = |dr: i32, dc: i32| -> f64 {
                dem.get((r as i32 + dr) as usize, (c as i32 + dc) as usize) as f64
            };

            // Horn's method (3x3 weighted differences); row r-1 is north of row r.
            // p = dz/dx, positive when the surface rises towards east
            let dz_dx = horn_dzdx(
                z(-1, -1),
                z(0, -1),
                z(1, -1),
                z(-1, 1),
                z(0, 1),
                z(1, 1),
                ew_res,
            );
            // q = dz/dy, positive when the surface rises towards north
            let dz_dy = horn_dzdy(
                z(-1, -1),
                z(-1, 0),
                z(-1, 1),
                z(1, -1),
                z(1, 0),
                z(1, 1),
                ns_res,
            );

            let slope_rad = (dz_dx * dz_dx + dz_dy * dz_dy).sqrt().atan();
            slope.set(r, c, slope_rad as f32);

            aspect.set(r, c, aspect_compass_deg(dz_dx, dz_dy) as f32);
        }
    }

    (slope, aspect)
}

/// Compass aspect in degrees [0, 360) of a surface with gradient `p = dz/dx` (towards east)
/// and `q = dz/dy` (towards north): the azimuth of the downslope direction `(-p, -q)`,
/// `atan2(-p, -q)` measured clockwise from north (registry row `terrain.aspect_compass`;
/// GRASS 8.5.0 r.slope.aspect main.c:887-889 in compass form). 0 for a zero gradient.
pub fn aspect_compass_deg(p: f64, q: f64) -> f64 {
    if p == 0.0 && q == 0.0 {
        return 0.0;
    }
    let a = (-p).atan2(-q).to_degrees();
    if a < 0.0 {
        // a + 360 can round to 360 for a tiny negative a; keep the range [0, 360)
        let w = a + 360.0;
        if w < 360.0 {
            w
        } else {
            0.0
        }
    } else {
        // + 0.0 turns atan2's -0.0 (due north, p = -0.0) into 0.0
        a + 0.0
    }
}

/// Horn's east-west gradient `p = [(z_NE + 2 z_E + z_SE) - (z_NW + 2 z_W + z_SW)] / (8 dx)`
/// (Horn 1981 p. 18; SDR-035 A; registry `terrain.horn_dzdx`), positive when the surface rises
/// towards east. `dx` is the east-west cell size.
pub fn horn_dzdx(z_nw: f64, z_w: f64, z_sw: f64, z_ne: f64, z_e: f64, z_se: f64, dx: f64) -> f64 {
    ((z_se + 2.0 * z_e + z_ne) - (z_sw + 2.0 * z_w + z_nw)) / (8.0 * dx)
}

/// Horn's north-south gradient `q = [(z_NW + 2 z_N + z_NE) - (z_SW + 2 z_S + z_SE)] / (8 dy)`
/// (Horn 1981 p. 18; SDR-035 A; registry `terrain.horn_dzdy`), positive when the surface rises
/// towards north. `dy` is the north-south cell size.
pub fn horn_dzdy(z_nw: f64, z_n: f64, z_ne: f64, z_sw: f64, z_s: f64, z_se: f64, dy: f64) -> f64 {
    ((z_nw + 2.0 * z_n + z_ne) - (z_sw + 2.0 * z_s + z_se)) / (8.0 * dy)
}
