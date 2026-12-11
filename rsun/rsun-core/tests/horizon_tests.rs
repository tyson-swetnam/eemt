// SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
//
// SPDX-License-Identifier: GPL-2.0-or-later

use rsun_core::horizon::compute_horizons;
use rsun_core::types::Grid;

/// Helper: build a flat DEM at a constant elevation.
fn flat_dem(rows: usize, cols: usize, elevation: f32) -> Grid {
    let mut g = Grid::new(rows, cols, f32::NAN);
    for r in 0..rows {
        for c in 0..cols {
            g.set(r, c, elevation);
        }
    }
    g
}

/// On a perfectly flat terrain every horizon angle must be ≈ 0 radians.
#[test]
fn test_flat_terrain_zero_horizon() {
    let dem = flat_dem(20, 20, 100.0);
    let ew_res = 10.0_f64;
    let ns_res = 10.0_f64;
    let n_directions = 8;

    let hg = compute_horizons(&dem, ew_res, ns_res, n_directions);

    for row in 0..20 {
        for col in 0..20 {
            let angles = hg.get_angles(row, col);
            for &a in angles {
                assert!(
                    a.abs() < 1e-5,
                    "Expected ~0 horizon angle at ({row},{col}), got {a}"
                );
            }
        }
    }
}

/// A tall wall on the east side (cols >= 15) should produce a high eastward
/// horizon angle for a pixel well to the west (row=10, col=5).
///
/// With ew_res = ns_res = 10 m and the wall at col 15:
///   horizontal distance ≈ (15 – 5) * 10 = 100 m
///   wall height relative to base = 1000 m
///   expected angle ≈ atan2(1000, 100) ≈ 84.3° ≈ 1.47 rad
///
/// We check that the eastward horizon angle is > 45° (> π/4 rad).
#[test]
fn test_wall_blocks_horizon() {
    let rows = 20;
    let cols = 20;
    let base_elev = 0.0_f32;
    let wall_elev = 1000.0_f32;

    let mut dem = flat_dem(rows, cols, base_elev);
    for r in 0..rows {
        for c in 15..cols {
            dem.set(r, c, wall_elev);
        }
    }

    let ew_res = 10.0_f64;
    let ns_res = 10.0_f64;
    // Use 16 directions so that one direction is exactly East (azimuth π/2).
    let n_directions = 16;

    let hg = compute_horizons(&dem, ew_res, ns_res, n_directions);

    // East azimuth = π/2.  With 16 directions, direction index = 4 (0-indexed).
    // Verify using interpolate() as well so both APIs are exercised.
    use std::f64::consts::PI;
    let east_az = PI / 2.0; // 90°

    let interpolated = hg.interpolate(10, 5, east_az);

    // Threshold: 45° = π/4 ≈ 0.785 rad.
    assert!(
        interpolated > PI / 4.0,
        "Expected high eastward horizon angle (> π/4) at (10,5), got {interpolated:.4} rad ({:.1}°)",
        interpolated.to_degrees()
    );

    // Also check the raw per-direction angle for direction index 4 (East).
    let angles = hg.get_angles(10, 5);
    let east_dir_angle = angles[4] as f64;
    assert!(
        east_dir_angle > PI / 4.0,
        "Raw east direction angle should be > π/4, got {east_dir_angle:.4} rad ({:.1}°)",
        east_dir_angle.to_degrees()
    );
}

/// SDR-037 A: a sampled cell contributes at the distance between the cell centres, not at the
/// nominal march length. On a plane rising northward with slope 30 degrees the horizon in the
/// exact north-east direction is atan(tan 30 cos 45) = 22.21 degrees; with the nominal
/// distance the first diagonal cell (14.14 m away) was counted at 10 m, giving 30 degrees.
#[test]
fn off_axis_horizon_uses_the_cell_centre_distance() {
    let n = 41;
    let t = 30f64.to_radians().tan();
    let mut dem = Grid::new(n, n, f32::NAN);
    for r in 0..n {
        for c in 0..n {
            // row 0 is north: elevation rises towards smaller rows
            dem.set(r, c, (1000.0 + t * 10.0 * (n - 1 - r) as f64) as f32);
        }
    }
    let ne = std::f64::consts::FRAC_PI_4;
    let h = rsun_core::horizon::pixel_horizons(&dem, 20, 20, 10.0, 10.0, &[0.0, ne])[1] as f64;
    let expected = (t * ne.cos()).atan();
    assert!(
        (h - expected).abs() < 1e-4,
        "NE horizon {:.4} deg, expected {:.4} deg",
        h.to_degrees(),
        expected.to_degrees()
    );
}

/// SDR-037 A: nodata cells never obstruct. For terrain below sea level a nodata cell read as
/// 0 m used to raise a false horizon (here atan(100 / 10) = 84 degrees to the east).
#[test]
fn nodata_never_obstructs_even_below_sea_level() {
    let mut dem = flat_dem(9, 9, -100.0);
    dem.set(4, 5, f32::NAN); // the eastern neighbour of the probe (4, 4)
    let east = std::f64::consts::FRAC_PI_2;
    let h = rsun_core::horizon::pixel_horizons(&dem, 4, 4, 10.0, 10.0, &[east])[0];
    assert_eq!(
        h, 0.0,
        "nodata east of the pixel produced a horizon of {h} rad"
    );
    // and a nodata pixel itself gets 0 in every direction (as r.horizon writes)
    let hg = compute_horizons(&dem, 10.0, 10.0, 8);
    assert!(hg.get_angles(4, 5).iter().all(|&a| a == 0.0));
}

/// SDR-037 A: the Earth-curvature drop L^2 / (2R), R = 6371 km. A 200 m obstacle 10 km
/// east of a pixel at 0 m is seen at atan((200 - 7.848) / 10000) = 1.1009 deg, not at the
/// flat-Earth atan(0.02) = 1.1458 deg.
#[test]
fn horizon_includes_the_earth_curvature_drop() {
    let cols = 1002;
    let mut dem = flat_dem(3, cols, 0.0);
    dem.set(1, 1001, 200.0); // 1000 cells of 10 m east of (1, 1)
    let east = std::f64::consts::FRAC_PI_2;
    let h = rsun_core::horizon::pixel_horizons(&dem, 1, 1, 10.0, 10.0, &[east])[0] as f64;
    let l = 10_000.0_f64;
    let expected = ((200.0 - l * l / (2.0 * 6_371_000.0)) / l).atan();
    assert!(
        (h - expected).abs() < 1e-7,
        "{:.6} deg, expected {:.6} deg",
        h.to_degrees(),
        expected.to_degrees()
    );
}

/// Exact half-cell positions go away from the pixel along columns and towards it along rows
/// (r.horizon's resolution of them, SDR-037 A); everything else rounds to the nearest cell.
#[test]
fn cell_offset_resolves_half_cells_as_r_horizon() {
    use rsun_core::horizon::cell_offset;
    for (x, col, row) in [
        (0.5, 1.0, 0.0),
        (-0.5, -1.0, 0.0),
        (1.5, 2.0, 1.0),
        (-1.5, -2.0, -1.0),
        (2.4999999, 2.0, 2.0),
        (2.5000001, 3.0, 3.0),
        (-2.5000001, -3.0, -3.0),
        (0.0, 0.0, 0.0),
        (3.0, 3.0, 3.0),
    ] {
        assert_eq!(cell_offset(x, true), col, "column offset of {x}");
        assert_eq!(cell_offset(x, false), row, "row offset of {x}");
    }
}

/// A DEM and its east-west and north-south mirror images have mirrored horizons in every
/// direction, including the 30-degree directions whose march lands exactly on half-cell
/// positions (round-half-up broke this: compass 30 and 330 sampled different cells).
#[test]
fn horizons_are_mirror_symmetric() {
    let (rows, cols) = (41usize, 37usize);
    // Deterministic rough terrain without symmetry of its own.
    let z = |r: usize, c: usize| -> f32 {
        let (x, y) = (c as f32, r as f32);
        100.0 + 7.0 * (0.37 * x).sin() * (0.23 * y).cos() + 0.9 * ((x * 13.0 + y * 7.0) % 11.0)
    };
    let mut dem = Grid::new(rows, cols, f32::NAN);
    let mut ew = Grid::new(rows, cols, f32::NAN);
    let mut ns = Grid::new(rows, cols, f32::NAN);
    for r in 0..rows {
        for c in 0..cols {
            dem.set(r, c, z(r, c));
            ew.set(r, cols - 1 - c, z(r, c));
            ns.set(rows - 1 - r, c, z(r, c));
        }
    }
    let n = 36;
    let h = compute_horizons(&dem, 10.0, 10.0, n);
    let h_ew = compute_horizons(&ew, 10.0, 10.0, n);
    let h_ns = compute_horizons(&ns, 10.0, 10.0, n);
    let mut mismatches = Vec::new();
    for r in 0..rows {
        for c in 0..cols {
            let a = h.get_angles(r, c);
            let b = h_ew.get_angles(r, cols - 1 - c);
            let d = h_ns.get_angles(rows - 1 - r, c);
            for k in 0..n {
                // compass 10k: E-W mirror 360 - 10k, N-S mirror 180 - 10k
                if a[k] != b[(n - k) % n] {
                    mismatches.push(format!("EW ({r},{c}) dir {}", 10 * k));
                }
                if a[k] != d[(n + n / 2 - k) % n] {
                    mismatches.push(format!("NS ({r},{c}) dir {}", 10 * k));
                }
            }
        }
    }
    assert!(
        mismatches.is_empty(),
        "{} asymmetric angles, e.g. {:?}",
        mismatches.len(),
        &mismatches[..mismatches.len().min(5)]
    );
}
