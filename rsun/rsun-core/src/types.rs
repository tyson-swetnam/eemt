// SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
//
// SPDX-License-Identifier: GPL-2.0-or-later

/// Parameters that are constant for a given day
#[derive(Debug, Clone, Copy)]
pub struct SolarParams {
    pub day: u16,
    pub step: f64,
    pub linke: f64,
    pub albedo: f64,
    pub solar_constant: f64,
}

impl SolarParams {
    /// Largest time step r.sun accepts [h] (GRASS 8.5.0 raster/r.sun/main.c:639-642 rejects
    /// steps outside (0, 24]).
    pub const MAX_STEP_H: f64 = 24.0;
    /// Range accepted for the Linke turbidity factor (the documented parameter range; below
    /// about 0.52 the diffuse transmission of `radiation::drad` turns negative).
    pub const LINKE_RANGE: (f64, f64) = (1.0, 8.0);

    /// Check that every parameter is finite and inside the range the model is defined for:
    /// day of year 1..=366, step in (0, 24] hours, Linke turbidity in [1, 8], albedo in
    /// [0, 1], solar constant > 0. Returns a message naming the first offending parameter.
    pub fn validate(&self) -> Result<(), String> {
        if !(1..=366).contains(&self.day) {
            return Err(format!("day {} is outside 1..=366", self.day));
        }
        if !(self.step.is_finite() && self.step > 0.0 && self.step <= Self::MAX_STEP_H) {
            return Err(format!(
                "step {} h is outside (0, {}] hours (the step is in decimal hours: 15 minutes \
                 is 0.25)",
                self.step,
                Self::MAX_STEP_H
            ));
        }
        let (lo, hi) = Self::LINKE_RANGE;
        if !(self.linke.is_finite() && self.linke >= lo && self.linke <= hi) {
            return Err(format!(
                "Linke turbidity {} is outside [{lo}, {hi}]",
                self.linke
            ));
        }
        if !(self.albedo.is_finite() && (0.0..=1.0).contains(&self.albedo)) {
            return Err(format!("albedo {} is outside [0, 1]", self.albedo));
        }
        if !(self.solar_constant.is_finite() && self.solar_constant > 0.0) {
            return Err(format!(
                "solar constant {} W m-2 is not positive",
                self.solar_constant
            ));
        }
        Ok(())
    }
}

impl SolarParams {
    /// Default Linke turbidity factor (SDR-069 A, owner decision 2026-11-15: 1.9 in every
    /// pipeline, CLI and binding, replacing 3.0); overridable per run within
    /// [`SolarParams::LINKE_RANGE`].
    pub const DEFAULT_LINKE: f64 = 1.9;
}

impl Default for SolarParams {
    fn default() -> Self {
        Self {
            day: 1,
            step: 0.5,
            linke: Self::DEFAULT_LINKE,
            albedo: 0.2,
            solar_constant: 1367.0,
        }
    }
}

/// A row-major 2-D grid of f32 values and its nodata value (the georeferencing is in
/// [`GeoTransform`]).
#[derive(Debug, Clone)]
pub struct Grid {
    pub data: Vec<f32>,
    pub rows: usize,
    pub cols: usize,
    pub nodata: f32,
}

impl Grid {
    pub fn new(rows: usize, cols: usize, nodata: f32) -> Self {
        Self {
            data: vec![nodata; rows * cols],
            rows,
            cols,
            nodata,
        }
    }

    pub fn get(&self, row: usize, col: usize) -> f32 {
        self.data[row * self.cols + col]
    }

    pub fn set(&mut self, row: usize, col: usize, value: f32) {
        self.data[row * self.cols + col] = value;
    }

    /// Whether `other` has this grid's rows and columns (and a matching data length).
    pub fn same_shape(&self, other: &Grid) -> bool {
        self.rows == other.rows
            && self.cols == other.cols
            && self.data.len() == self.rows * self.cols
            && other.data.len() == other.rows * other.cols
    }

    pub fn is_nodata(&self, row: usize, col: usize) -> bool {
        let v = self.get(row, col);
        v.is_nan() || v == self.nodata
    }
}

/// Georeferencing of a north-up grid (row 0 is the northern edge, column 0 the western).
#[derive(Debug, Clone)]
pub struct GeoTransform {
    /// x coordinate of the grid's top-left corner [CRS units].
    pub x_origin: f64,
    /// y coordinate of the grid's top-left corner [CRS units].
    pub y_origin: f64,
    /// Cell width, positive [CRS units].
    pub x_res: f64,
    /// Cell height, positive; y decreases by `y_res` per row [CRS units].
    pub y_res: f64,
    /// The CRS as WKT (empty when the raster has none).
    pub crs_wkt: String,
}

/// Result of a single-day radiation computation
#[derive(Debug, Clone)]
pub struct DayResult {
    pub day: u16,
    pub glob_rad: Grid,
    pub insol_time: Grid,
}

/// Months and their day ranges (1-indexed, non-leap year)
pub const MONTHS: [&str; 12] = [
    "jan", "feb", "mar", "apr", "may", "jun", "jul", "aug", "sep", "oct", "nov", "dec",
];

/// Day ranges for each month (1-indexed, inclusive, non-leap year)
pub const MONTH_DAYS: [(u16, u16); 12] = [
    (1, 31),
    (32, 59),
    (60, 90),
    (91, 120),
    (121, 151),
    (152, 181),
    (182, 212),
    (213, 243),
    (244, 273),
    (274, 304),
    (305, 334),
    (335, 365),
];

/// Day ranges for leap year
pub const MONTH_DAYS_LEAP: [(u16, u16); 12] = [
    (1, 31),
    (32, 60),
    (61, 91),
    (92, 121),
    (122, 152),
    (153, 182),
    (183, 213),
    (214, 244),
    (245, 274),
    (275, 305),
    (306, 335),
    (336, 366),
];
