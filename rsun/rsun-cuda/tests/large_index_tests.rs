// SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
//
// SPDX-License-Identifier: GPL-2.0-or-later

//! F-C-449: the CUDA kernels index the horizon table (`n_pixels * n_directions` values) with
//! 64-bit arithmetic. With 32-bit `int` indices, `pixel * n_directions` overflows once the
//! table passes 2^31 values (36 directions over more than 59,652,323 pixels, a 7724 x 7724
//! DEM), and the last pixels write and read outside the table.
//!
//! The test builds a 7725 x 7725 DEM (59,675,625 pixels, 2,148,322,500 horizon values) that
//! is nodata except for a small terrain patch in its south-east corner, so every kernel
//! thread outside the patch returns at once. Nodata never obstructs and the march stops at
//! the grid edge, which the patch shares with the full grid on the south and east, so the
//! patch's horizons and radiation must equal, bit for bit, those of the same patch computed
//! alone (a grid of 15 x 20 cells, far from any overflow), by the same kernels.
//!
//! It needs about 11 GB of device memory and 20 GB of host memory, so it runs only with
//! `RSUN_GPU_TESTS=1` and `RSUN_CUDA_LARGE_TESTS=1` (prints SKIPPED otherwise); run it with
//! `--release`.

use rsun_core::horizon::HorizonGrid;
use rsun_core::types::{Grid, SolarParams};
use rsun_cuda::{CudaHorizonContext, CudaRadiationContext};

const SIDE: usize = 7725;
const DIRECTIONS: usize = 36;
const PATCH_ROWS: usize = 15;
const PATCH_COLS: usize = 20;
const RES: f64 = 10.0;

fn enabled() -> bool {
    let on = ["RSUN_GPU_TESTS", "RSUN_CUDA_LARGE_TESTS"]
        .iter()
        .all(|v| std::env::var(v).is_ok_and(|x| x == "1"));
    if !on {
        eprintln!(
            "SKIPPED: set RSUN_GPU_TESTS=1 and RSUN_CUDA_LARGE_TESTS=1 on a host with an NVIDIA \
             GPU with at least 12 GB of memory"
        );
    }
    on
}

/// Elevation of patch cell (r, c): a plain at 1000 m sloping gently to the south-east, with
/// a 120 m wall along the patch's eastern two columns and a 60 m block near its north-west.
fn patch_elevation(r: usize, c: usize) -> f32 {
    let base = 1000.0 - 0.5 * r as f32 - 0.25 * c as f32;
    if c >= PATCH_COLS - 2 {
        base + 120.0
    } else if (2..5).contains(&r) && (3..6).contains(&c) {
        base + 60.0
    } else {
        base
    }
}

/// A rows x cols DEM that is NaN except for the patch, whose top-left cell is (r0, c0).
fn dem_with_patch(rows: usize, cols: usize, r0: usize, c0: usize) -> Grid {
    let mut dem = Grid::new(rows, cols, f32::NAN);
    for r in 0..PATCH_ROWS {
        for c in 0..PATCH_COLS {
            dem.set(r0 + r, c0 + c, patch_elevation(r, c));
        }
    }
    dem
}

fn same_bits(a: f32, b: f32) -> bool {
    a.to_bits() == b.to_bits() || (a.is_nan() && b.is_nan())
}

#[test]
fn horizon_table_beyond_2_pow_31_values() {
    if !enabled() {
        return;
    }
    let n_pixels = SIDE * SIDE;
    assert!(
        (n_pixels * DIRECTIONS) as u64 > 1 << 31,
        "the table must pass 2^31 values"
    );
    let (r0, c0) = (SIDE - PATCH_ROWS, SIDE - PATCH_COLS);
    let big = dem_with_patch(SIDE, SIDE, r0, c0);
    let small = dem_with_patch(PATCH_ROWS, PATCH_COLS, 0, 0);

    let hctx = CudaHorizonContext::new(0).expect("CUDA device 0");
    let h_small = hctx
        .compute_horizons(&small, RES, RES, DIRECTIONS)
        .expect("patch horizons");
    let h_big = hctx
        .compute_horizons(&big, RES, RES, DIRECTIONS)
        .expect("horizons on the 7725 x 7725 grid");
    drop(hctx);
    assert_eq!(h_big.angles.len(), n_pixels * DIRECTIONS);

    // The patch: identical to the patch computed alone, and not all zero (the wall shades).
    let mut nonzero = 0;
    for r in 0..PATCH_ROWS {
        for c in 0..PATCH_COLS {
            let a = h_small.get_angles(r, c);
            let b = h_big.get_angles(r0 + r, c0 + c);
            for d in 0..DIRECTIONS {
                assert!(
                    same_bits(a[d], b[d]),
                    "horizon of patch cell ({r}, {c}) direction {d}: alone {}, in the large \
                     grid {}",
                    a[d],
                    b[d]
                );
                nonzero += usize::from(b[d] > 0.0);
            }
        }
    }
    assert!(nonzero > 100, "the patch has {nonzero} positive horizons");
    // Outside the patch every pixel is nodata: horizon 0 everywhere, including the pixels
    // whose 32-bit index pixel * 36 + d would have wrapped (from pixel 59,652,324 on).
    let first_wrapping_pixel = ((1usize << 31) / DIRECTIONS) + 1;
    let in_patch = |p: usize| p / SIDE >= r0 && p % SIDE >= c0;
    let mut checked = 0;
    for p in (0..n_pixels)
        .step_by(9973)
        .chain(first_wrapping_pixel..n_pixels)
        .filter(|&p| !in_patch(p))
    {
        let row = &h_big.angles[p * DIRECTIONS..(p + 1) * DIRECTIONS];
        assert!(row.iter().all(|&v| v == 0.0), "nodata pixel {p}: {row:?}");
        checked += 1;
    }
    assert!(checked > 20_000, "{checked} nodata pixels checked");
    let zero_head = h_big.angles[..1 << 20].iter().all(|&v| v == 0.0);
    assert!(
        zero_head,
        "the start of the table was written by another pixel"
    );

    // Radiation with these horizons: the kernel reads the table at pixel * n_directions.
    let day = |hg: &HorizonGrid, dem: &Grid| {
        let (slope, aspect) = rsun_core::terrain::slope_aspect(dem, RES, RES);
        let lat = Grid {
            data: vec![40.0_f32.to_radians(); dem.rows * dem.cols],
            rows: dem.rows,
            cols: dem.cols,
            nodata: f32::NAN,
        };
        let ctx = CudaRadiationContext::new(0, dem, &slope, &aspect, &lat, Some(hg))
            .expect("radiation context");
        let params = SolarParams {
            day: 355,
            step: 0.25,
            ..SolarParams::default()
        };
        ctx.compute_day(&params).expect("radiation")
    };
    let small_day = day(&h_small, &small);
    drop(small);
    let big_day = day(&h_big, &big);
    drop(h_big);
    let mut valid = 0;
    for r in 0..PATCH_ROWS {
        for c in 0..PATCH_COLS {
            for (name, a, b) in [
                (
                    "glob_rad",
                    small_day.glob_rad.get(r, c),
                    big_day.glob_rad.get(r0 + r, c0 + c),
                ),
                (
                    "insol_time",
                    small_day.insol_time.get(r, c),
                    big_day.insol_time.get(r0 + r, c0 + c),
                ),
            ] {
                assert!(
                    same_bits(a, b),
                    "{name} of patch cell ({r}, {c}): alone {a}, in the large grid {b}"
                );
            }
            valid += usize::from(big_day.glob_rad.get(r0 + r, c0 + c).is_finite());
        }
    }
    assert!(
        valid >= (PATCH_ROWS - 2) * (PATCH_COLS - 2),
        "{valid} valid cells"
    );
    eprintln!(
        "{SIDE} x {SIDE} grid, {} horizon values: patch horizons and day-355 radiation equal \
         the patch alone ({valid} valid cells, {nonzero} positive horizons)",
        n_pixels * DIRECTIONS
    );
}
