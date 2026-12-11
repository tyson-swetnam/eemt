// SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
//
// SPDX-License-Identifier: GPL-2.0-or-later

pub mod horizon;
pub mod radiation;
pub mod solar;
pub mod terrain;
pub mod types;

#[cfg(feature = "io")]
pub mod io;

use rayon::prelude::*;

use crate::horizon::{interpolate_angles, is_shadowed, HorizonGrid};
use crate::radiation::{brad, cos_incidence, drad};
use crate::solar::{
    corrected_solar_constant, declination, hour_to_time_angle, solar_position, sunrise_sunset,
};
use crate::types::{DayResult, Grid, SolarParams};

/// The inputs of one cell for [`irradiance_at`].
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Cell {
    /// Elevation [m].
    pub elevation: f64,
    /// Slope [rad].
    pub slope: f64,
    /// Aspect as stored in the aspect grid [degrees, clockwise from North].
    pub aspect_deg: f64,
    /// Latitude [rad].
    pub latitude: f64,
}

/// Irradiance on one cell at one instant, with the geometry it was computed from.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Instant {
    /// Solar altitude [rad].
    pub altitude: f64,
    /// Solar compass azimuth [rad] (0 = North, clockwise), the frame of the aspect grid and
    /// of the horizon grid.
    pub azimuth: f64,
    /// Cosine of the angle of incidence on the surface (the r.sun `s0`).
    pub cos_incidence: f64,
    /// Whether the horizon lookup put the cell in a cast shadow.
    pub shadowed: bool,
    /// Beam irradiance on the surface [W m-2].
    pub beam: f64,
    /// Diffuse irradiance on the surface [W m-2].
    pub diffuse: f64,
    /// Ground-reflected irradiance on the surface [W m-2].
    pub reflected: f64,
}

impl Instant {
    /// Global irradiance (beam + diffuse + reflected) [W m-2].
    pub fn global(&self) -> f64 {
        self.beam + self.diffuse + self.reflected
    }

    /// Whether the beam reaches the surface (sun up, not in cast shadow, surface facing it):
    /// the condition under which r.sun counts a sample towards the insolation time.
    pub fn sunlit(&self) -> bool {
        self.altitude > 0.0 && !self.shadowed && self.cos_incidence > 0.0
    }
}

/// Irradiance on one cell at hour angle `time_angle` (radians, 0 = solar noon): the body of
/// r.sun's per-sample computation. `horizon` is the cell's horizon angles (`angles[d]` at
/// azimuth `2π d / N`, see [`horizon::pixel_horizons`]); `None` disables cast shadows.
/// `declination` and `g_norm_extra` are the day constants of `solar::declination` and
/// `solar::corrected_solar_constant`. With the sun at or below the horizon every component is 0.
pub fn irradiance_at(
    cell: &Cell,
    declination: f64,
    g_norm_extra: f64,
    time_angle: f64,
    horizon: Option<&[f32]>,
    params: &SolarParams,
) -> Instant {
    let lat = cell.latitude;
    let slope_rad = cell.slope;
    // One frame for every direction (SDR-021 A): compass aspect, compass solar azimuth,
    // horizon grid indexed 0 = North clockwise.
    let aspect_rad = cell.aspect_deg.to_radians();
    let (solar_alt, solar_az) = solar_position(lat, declination, time_angle);

    let mut out = Instant {
        altitude: solar_alt,
        azimuth: solar_az,
        cos_incidence: 0.0,
        shadowed: false,
        beam: 0.0,
        diffuse: 0.0,
        reflected: 0.0,
    };
    if solar_alt <= 0.0 {
        return out;
    }

    // --- Shadow check via horizon interpolation ---
    out.shadowed = match horizon {
        Some(angles) => is_shadowed(interpolate_angles(angles, solar_az), solar_alt),
        None => false,
    };

    // Cosine of incidence on the tilted surface
    let s0 = cos_incidence(slope_rad, aspect_rad, lat, declination, time_angle);
    out.cos_incidence = s0;

    if !out.shadowed && s0 > 0.0 {
        // Beam radiation (only when not shadowed and s0 > 0)
        let (beam_t, beam_h) = brad(
            s0,
            solar_alt,
            cell.elevation,
            params.linke,
            1.0,
            g_norm_extra,
        );
        let (diff_t, refl_t) = drad(
            s0,
            beam_h,
            solar_alt,
            solar_az,
            slope_rad,
            aspect_rad,
            params.linke,
            params.albedo,
            1.0,
            g_norm_extra,
        );
        out.beam = beam_t;
        out.diffuse = diff_t;
        out.reflected = refl_t;
    } else {
        // Diffuse + reflected even when shadowed (sky is still visible). The ground-reflected
        // term then uses the horizontal global irradiance without its beam part (b_h = 0),
        // as GRASS does (main.c:1413-1421, rsunlib.c:545, 573; SDR-031 A).
        let (diff_t, refl_t) = drad(
            0.0,
            0.0,
            solar_alt,
            solar_az,
            slope_rad,
            aspect_rad,
            params.linke,
            params.albedo,
            1.0,
            g_norm_extra,
        );
        out.diffuse = diff_t;
        out.reflected = refl_t;
    }
    out
}

/// First sample time of a day [solar hours] for a step of `step_h` hours and sunrise at
/// `sunrise_h` (SDR-030 A; registry `radiation.daily_sample_times`; GRASS 8.5.0
/// r.sun main.c:1385-1392): with `n = floor(t_sr / Δt)`, the centre of the step interval that
/// contains sunrise, `(n + 1/2) Δt`, unless sunrise lies in that interval's second half, in
/// which case the next centre, `(n + 3/2) Δt`. Each sample stands for the interval of length
/// `Δt` around it.
pub fn first_sample_time(step_h: f64, sunrise_h: f64) -> f64 {
    let n = (sunrise_h / step_h).floor();
    if 0.5 * step_h < sunrise_h - n * step_h {
        (n + 1.5) * step_h
    } else {
        (n + 0.5) * step_h
    }
}

/// The sample times [solar hours] of one day: from [`first_sample_time`] in steps of
/// `step_h`, stopping after the first sample `t` with `t + Δt > t_ss` (r.sun's do-while,
/// main.c:1405-1442), so at least one sample is always taken (it contributes nothing when
/// the sun is below the horizon).
pub fn sample_times(step_h: f64, sunrise_h: f64, sunset_h: f64) -> Vec<f64> {
    let mut out = Vec::new();
    let mut t = first_sample_time(step_h, sunrise_h);
    loop {
        out.push(t);
        if sunset_h < t + step_h {
            return out;
        }
        t += step_h;
    }
}

/// Daily global irradiation [Wh m-2] and insolation time [h] of one cell: the sum over
/// [`sample_times`] of [`irradiance_at`] times the step.
pub fn cell_day(
    cell: &Cell,
    declination: f64,
    g_norm_extra: f64,
    horizon: Option<&[f32]>,
    params: &SolarParams,
) -> (f64, f64) {
    let step_h = params.step;
    let (sunrise_h, sunset_h) = sunrise_sunset(cell.latitude, declination);
    let mut glob_acc: f64 = 0.0;
    let mut insol_acc: f64 = 0.0;
    for t in sample_times(step_h, sunrise_h, sunset_h) {
        let time_angle = hour_to_time_angle(t);
        let inst = irradiance_at(cell, declination, g_norm_extra, time_angle, horizon, params);
        if inst.altitude > 0.0 {
            glob_acc += inst.global() * step_h;
            // Insol time: increment by step if beam reaches the surface
            if inst.sunlit() {
                insol_acc += step_h;
            }
        }
    }
    (glob_acc, insol_acc)
}

/// `Err` unless every latitude that is not nodata is in [-pi/2, pi/2] radians (the bound
/// rounded to f32, which `90f32.to_radians()` gives).
///
/// Latitudes are radians everywhere in rsun. A latitude given in degrees (35.8 for 35.8 N)
/// is outside this range except within 1.57 degrees of the equator; unchecked, it made
/// sunrise and sunset meaningless and gave zero radiation, or a plausible-looking day for
/// values such as -100 (F-C-562). NaN (and the grid's nodata value) stays nodata.
pub fn check_latitudes(lat_grid: &Grid) -> Result<(), String> {
    let bound = std::f32::consts::FRAC_PI_2;
    for (i, &v) in lat_grid.data.iter().enumerate() {
        if v.is_nan() || v == lat_grid.nodata || (-bound..=bound).contains(&v) {
            continue;
        }
        let cols = lat_grid.cols.max(1);
        return Err(format!(
            "latitude {v} at row {}, column {} is outside [-pi/2, pi/2]: latitudes are in \
             radians (35.8 degrees is {:.4} rad)",
            i / cols,
            i % cols,
            35.8f64.to_radians()
        ));
    }
    Ok(())
}

/// Check the inputs of [`compute_day`]: `params` must pass [`SolarParams::validate`],
/// slope, aspect, latitude and longitude grids (and the horizon grid, if any) must have the
/// DEM's shape, and latitudes must be radians in [-pi/2, pi/2] ([`check_latitudes`]).
pub fn check_inputs(
    dem: &Grid,
    slope: &Grid,
    aspect: &Grid,
    lat_grid: &Grid,
    lon_grid: &Grid,
    horizons: Option<&HorizonGrid>,
    params: &SolarParams,
) -> Result<(), String> {
    params.validate()?;
    if dem.data.len() != dem.rows * dem.cols {
        return Err(format!(
            "DEM holds {} values for {} x {} cells",
            dem.data.len(),
            dem.rows,
            dem.cols
        ));
    }
    for (name, g) in [
        ("slope", slope),
        ("aspect", aspect),
        ("latitude", lat_grid),
        ("longitude", lon_grid),
    ] {
        if !dem.same_shape(g) {
            return Err(format!(
                "{name} grid is {} x {} ({} values), DEM is {} x {}",
                g.rows,
                g.cols,
                g.data.len(),
                dem.rows,
                dem.cols
            ));
        }
    }
    check_latitudes(lat_grid)?;
    if let Some(h) = horizons {
        if h.rows != dem.rows
            || h.cols != dem.cols
            || h.n_directions == 0
            || h.angles.len() != dem.rows * dem.cols * h.n_directions
        {
            return Err(format!(
                "horizon grid is {} x {} x {} directions ({} values), DEM is {} x {}",
                h.rows,
                h.cols,
                h.n_directions,
                h.angles.len(),
                dem.rows,
                dem.cols
            ));
        }
    }
    Ok(())
}

/// Compute a full day of solar radiation for every pixel in the DEM.
///
/// The daily integration of GRASS r.sun (`joules2()` in raster/r.sun/main.c: r.sun's sample
/// times, SDR-030 A), evaluated in rsun's conventions (compass frame and geographic latitude,
/// SDR-021 A; horizons from [`horizon::compute_horizons`], SDR-037 A). It is not a line-by-line
/// port: the README's Validation section states where and how closely it matches GRASS.
///
/// # Arguments
/// * `dem`       - Elevation grid [metres]
/// * `slope`     - Slope grid [radians]
/// * `aspect`    - Aspect grid [degrees, compass: 0 = North, clockwise], as
///   [`terrain::slope_aspect`] writes it (GRASS r.slope.aspect writes this frame only with
///   `-n`; its default is counter-clockwise from East)
/// * `lat_grid`  - Latitude grid [radians]
/// * `lon_grid`  - Longitude grid [radians] (reserved for future use)
/// * `horizons`  - Optional pre-computed horizon angles; if `None` shadows are not checked
/// * `params`    - Day-constant parameters (day, step, linke, albedo, solar_constant)
///
/// Returns a [`DayResult`] containing:
/// * `glob_rad`  - Global radiation [Wh/m²]
/// * `insol_time`- Sunshine duration [hours]
///
/// # Panics
/// If `params` fails [`SolarParams::validate`] or a grid (or the horizon grid) does not have
/// the DEM's shape. Front ends call [`check_inputs`] first and report the error instead.
pub fn compute_day(
    dem: &Grid,
    slope: &Grid,
    aspect: &Grid,
    lat_grid: &Grid,
    _lon_grid: &Grid,
    horizons: Option<&HorizonGrid>,
    params: &SolarParams,
) -> DayResult {
    if let Err(e) = check_inputs(dem, slope, aspect, lat_grid, _lon_grid, horizons, params) {
        panic!("compute_day: {e}");
    }
    let rows = dem.rows;
    let cols = dem.cols;

    // Day-level constants
    let decl = declination(params.day);
    let g_norm_extra = corrected_solar_constant(params.day, params.solar_constant);

    // Output buffers; the cells that are not valid are set to NaN below.
    let n = rows * cols;
    let mut glob_flat = vec![0.0_f32; n];
    let mut insol_flat = vec![0.0_f32; n];

    // Mark pixels that are nodata in the dem so we can skip them
    let valid: Vec<bool> = (0..n)
        .map(|i| {
            let r = i / cols;
            let c = i % cols;
            !dem.is_nodata(r, c) && !lat_grid.is_nodata(r, c)
        })
        .collect();

    // --- Parallel computation over pixels ---
    let results: Vec<(usize, f32, f32)> = (0..n)
        .into_par_iter()
        .filter(|&i| valid[i])
        .map(|i| {
            let row = i / cols;
            let col = i % cols;
            let cell = Cell {
                elevation: dem.get(row, col) as f64,
                slope: slope.get(row, col) as f64,
                aspect_deg: aspect.get(row, col) as f64,
                latitude: lat_grid.get(row, col) as f64,
            };
            let horizon = horizons.map(|h| h.get_angles(row, col));
            let (glob, insol) = cell_day(&cell, decl, g_norm_extra, horizon, params);
            (i, glob as f32, insol as f32)
        })
        .collect();

    for (i, grad, insol) in results {
        glob_flat[i] = grad;
        insol_flat[i] = insol;
    }

    // Mark nodata pixels as NaN in the output
    for i in 0..n {
        if !valid[i] {
            glob_flat[i] = f32::NAN;
            insol_flat[i] = f32::NAN;
        }
    }

    let mut glob_grid = Grid::new(rows, cols, f32::NAN);
    glob_grid.data = glob_flat;

    let mut insol_grid = Grid::new(rows, cols, f32::NAN);
    insol_grid.data = insol_flat;

    DayResult {
        day: params.day,
        glob_rad: glob_grid,
        insol_time: insol_grid,
    }
}
