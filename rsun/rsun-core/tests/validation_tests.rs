// SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
//
// SPDX-License-Identifier: GPL-2.0-or-later

//! Input validation of rsun-core (findings F-C-421, F-C-422, F-C-429): parameters outside the
//! model's domain and grids of the wrong shape are rejected instead of producing all-zero
//! rasters, hanging (negative step), negative diffuse irradiance (Linke < 0.52) or reading the
//! wrong cells.

use rsun_core::horizon::HorizonGrid;
use rsun_core::types::{Grid, SolarParams};
use rsun_core::{check_inputs, compute_day, terrain};

fn params() -> SolarParams {
    SolarParams {
        day: 172,
        step: 0.5,
        linke: 1.9,
        albedo: 0.2,
        solar_constant: 1367.0,
    }
}

fn grids(rows: usize, cols: usize) -> (Grid, Grid, Grid, Grid, Grid) {
    let mut dem = Grid::new(rows, cols, f32::NAN);
    let mut lat = Grid::new(rows, cols, f32::NAN);
    let mut lon = Grid::new(rows, cols, f32::NAN);
    for r in 0..rows {
        for c in 0..cols {
            dem.set(r, c, 1000.0);
            lat.set(r, c, 40.0_f32.to_radians());
            lon.set(r, c, 0.0);
        }
    }
    let (slope, aspect) = terrain::slope_aspect(&dem, 10.0, 10.0);
    (dem, slope, aspect, lat, lon)
}

#[test]
fn validate_accepts_the_defaults_and_the_range_ends() {
    assert_eq!(params().validate(), Ok(()));
    assert_eq!(SolarParams::default().validate(), Ok(()));
    for p in [
        SolarParams { day: 1, ..params() },
        SolarParams {
            day: 366,
            ..params()
        },
        SolarParams {
            step: 24.0,
            ..params()
        },
        SolarParams {
            step: 1.0 / 60.0,
            ..params()
        },
        SolarParams {
            linke: 1.0,
            ..params()
        },
        SolarParams {
            linke: 8.0,
            ..params()
        },
        SolarParams {
            albedo: 0.0,
            ..params()
        },
        SolarParams {
            albedo: 1.0,
            ..params()
        },
    ] {
        assert_eq!(p.validate(), Ok(()), "{p:?}");
    }
}

#[test]
fn validate_rejects_each_parameter_outside_its_domain() {
    let bad = [
        (SolarParams { day: 0, ..params() }, "day"),
        (
            SolarParams {
                day: 367,
                ..params()
            },
            "day",
        ),
        (
            SolarParams {
                step: 0.0,
                ..params()
            },
            "step",
        ),
        (
            SolarParams {
                step: -0.5,
                ..params()
            },
            "step",
        ),
        (
            SolarParams {
                step: f64::NAN,
                ..params()
            },
            "step",
        ),
        (
            SolarParams {
                step: 25.0,
                ..params()
            },
            "step",
        ),
        (
            SolarParams {
                linke: 0.3,
                ..params()
            },
            "Linke",
        ),
        (
            SolarParams {
                linke: 8.5,
                ..params()
            },
            "Linke",
        ),
        (
            SolarParams {
                albedo: -0.1,
                ..params()
            },
            "albedo",
        ),
        (
            SolarParams {
                albedo: 1.5,
                ..params()
            },
            "albedo",
        ),
        (
            SolarParams {
                solar_constant: 0.0,
                ..params()
            },
            "solar constant",
        ),
    ];
    for (p, word) in bad {
        let e = p.validate().expect_err(&format!("{p:?} accepted"));
        assert!(
            e.contains(word),
            "{p:?}: message {e:?} does not name {word}"
        );
    }
}

#[test]
#[should_panic(expected = "step 0 h is outside")]
fn compute_day_rejects_a_zero_step() {
    let (dem, slope, aspect, lat, lon) = grids(5, 5);
    let p = SolarParams {
        step: 0.0,
        ..params()
    };
    compute_day(&dem, &slope, &aspect, &lat, &lon, None, &p);
}

#[test]
#[should_panic(expected = "latitude grid is 4 x 5")]
fn compute_day_rejects_a_latitude_grid_of_another_shape() {
    let (dem, slope, aspect, _, lon) = grids(5, 5);
    let (_, _, _, lat, _) = grids(4, 5);
    compute_day(&dem, &slope, &aspect, &lat, &lon, None, &params());
}

#[test]
fn check_inputs_rejects_a_horizon_grid_of_another_shape() {
    let (dem, slope, aspect, lat, lon) = grids(5, 5);
    let h = HorizonGrid {
        angles: vec![0.0; 4 * 5 * 8],
        rows: 4,
        cols: 5,
        n_directions: 8,
        azimuths: (0..8)
            .map(|d| d as f64 * std::f64::consts::PI / 4.0)
            .collect(),
    };
    let e = check_inputs(&dem, &slope, &aspect, &lat, &lon, Some(&h), &params())
        .expect_err("mismatched horizon grid accepted");
    assert!(e.contains("horizon grid is 4 x 5 x 8"), "{e}");
    assert_eq!(
        check_inputs(&dem, &slope, &aspect, &lat, &lon, None, &params()),
        Ok(())
    );
}

#[test]
fn slope_aspect_accepts_empty_and_thin_grids() {
    for (rows, cols) in [(0, 0), (0, 4), (1, 1), (2, 7), (7, 2)] {
        let dem = Grid::new(rows, cols, f32::NAN);
        let (s, a) = terrain::slope_aspect(&dem, 1.0, 1.0);
        assert_eq!((s.rows, s.cols, s.data.len()), (rows, cols, rows * cols));
        assert!(a.data.iter().all(|v| v.is_nan()), "no interior cell");
    }
}

/// SDR-069 A: the default Linke turbidity factor is 1.9 (was 3.0).
#[test]
fn default_linke_is_1_9() {
    assert_eq!(SolarParams::DEFAULT_LINKE, 1.9);
    assert_eq!(SolarParams::default().linke, 1.9);
}
