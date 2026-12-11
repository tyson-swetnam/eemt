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

/// F-C-562: latitudes are radians. A latitude grid in degrees (35.8 for 35.8 N) used to be
/// accepted and gave zero radiation everywhere, and -100 gave plausible-looking numbers.
/// Any finite latitude outside [-pi/2, pi/2] is an error; NaN stays nodata.
#[test]
fn check_inputs_rejects_latitudes_outside_plus_minus_pi_over_2() {
    let (dem, slope, aspect, mut lat, lon) = grids(5, 5);
    for bad in [
        35.8f32,
        -100.0,
        // the next f32 above pi/2 and below -pi/2
        f32::from_bits(std::f32::consts::FRAC_PI_2.to_bits() + 1),
        -f32::from_bits(std::f32::consts::FRAC_PI_2.to_bits() + 1),
        f32::INFINITY,
        f32::NEG_INFINITY,
    ] {
        lat.set(2, 3, bad);
        let e = check_inputs(&dem, &slope, &aspect, &lat, &lon, None, &params())
            .expect_err(&format!("latitude {bad} accepted"));
        assert!(
            e.contains("latitude") && e.contains("radians") && e.contains("row 2, column 3"),
            "{bad}: {e}"
        );
    }
    // The poles (pi/2 rounded to f32, as to_radians gives it), the equator and NaN are valid.
    for ok in [
        std::f32::consts::FRAC_PI_2,
        -std::f32::consts::FRAC_PI_2,
        90.0f32.to_radians(),
        -90.0f32.to_radians(),
        0.0,
        f32::NAN,
    ] {
        lat.set(2, 3, ok);
        assert_eq!(
            check_inputs(&dem, &slope, &aspect, &lat, &lon, None, &params()),
            Ok(()),
            "{ok}"
        );
    }
}

#[test]
#[should_panic(expected = "radians")]
fn compute_day_rejects_a_latitude_in_degrees() {
    let (dem, slope, aspect, mut lat, lon) = grids(5, 5);
    lat.data.iter_mut().for_each(|v| *v = 35.8);
    compute_day(&dem, &slope, &aspect, &lat, &lon, None, &params());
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

/// SDR-027 A: outside the normal sunrise branch rsun defines the times GRASS leaves unset.
/// Polar night (70 N, day 355): (12, 12) and nothing is received; polar day (70 N, day 172):
/// (0, 24) and the sun is up in every one of the 48 half-hour samples.
#[test]
fn polar_night_and_polar_day() {
    use rsun_core::{cell_day, solar, Cell};
    let lat = 70f64.to_radians();
    let flat = Cell {
        elevation: 0.0,
        slope: 0.0,
        aspect_deg: 0.0,
        latitude: lat,
    };
    let night = solar::declination(355);
    assert_eq!(solar::sunrise_sunset(lat, night), (12.0, 12.0));
    let p = SolarParams {
        day: 355,
        ..params()
    };
    let g0 = solar::corrected_solar_constant(355, 1367.0);
    assert_eq!(cell_day(&flat, night, g0, None, &p), (0.0, 0.0));

    let day = solar::declination(172);
    assert_eq!(solar::sunrise_sunset(lat, day), (0.0, 24.0));
    let p = SolarParams {
        day: 172,
        ..params()
    };
    let g0 = solar::corrected_solar_constant(172, 1367.0);
    let (glob, insol) = cell_day(&flat, day, g0, None, &p);
    assert!(glob > 0.0);
    assert_eq!(insol, 24.0);
}

/// SDR-031 A: on a self-shaded or cast-shadowed tilted cell the ground-reflected term uses
/// the horizontal diffuse irradiance only (GRASS sets b_h = 0 there), while on a sunlit cell
/// it uses beam + diffuse.
#[test]
fn reflected_term_drops_the_beam_on_shaded_cells() {
    use rsun_core::{irradiance_at, solar, Cell};
    let p = SolarParams {
        day: 355,
        ..params()
    };
    let decl = solar::declination(355);
    let g0 = solar::corrected_solar_constant(355, 1367.0);
    let lat = 32.5f64.to_radians();
    let gamma = 45f64.to_radians();
    let reflected_of = |dh: f64, bh: f64| p.albedo * (bh + dh) * (1.0 - gamma.cos()) / 2.0;
    // horizontal irradiance at noon from a flat cell: global = beam_h + diffuse_h
    let flat = Cell {
        elevation: 1000.0,
        slope: 0.0,
        aspect_deg: 0.0,
        latitude: lat,
    };
    let f = irradiance_at(&flat, decl, g0, 0.0, None, &p);
    let (bh, dh) = (f.beam, f.diffuse);
    assert!(bh > 0.0 && dh > 0.0);
    // 45-degree north-facing slope: the noon sun (34 deg high) is behind it (self-shaded)
    let north = Cell {
        slope: gamma,
        ..flat
    };
    let n = irradiance_at(&north, decl, g0, 0.0, None, &p);
    assert!(n.cos_incidence <= 0.0 && n.beam == 0.0);
    assert!((n.reflected - reflected_of(dh, 0.0)).abs() < 1e-9 * n.reflected);
    // 45-degree south-facing slope in a cast shadow (horizon above the sun everywhere)
    let south = Cell {
        aspect_deg: 180.0,
        ..north
    };
    let s = irradiance_at(&south, decl, g0, 0.0, Some(&[1.5; 8]), &p);
    assert!(s.shadowed && s.beam == 0.0);
    assert!((s.reflected - reflected_of(dh, 0.0)).abs() < 1e-9 * s.reflected);
    // sunlit, the beam is included
    let lit = irradiance_at(&south, decl, g0, 0.0, None, &p);
    assert!((lit.reflected - reflected_of(dh, bh)).abs() < 1e-9 * lit.reflected);
}
