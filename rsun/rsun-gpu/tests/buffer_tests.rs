// SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
//
// SPDX-License-Identifier: GPL-2.0-or-later

//! Buffer upload, readback and the error paths of rsun-gpu (F-C-451, F-C-454). GPU tests:
//! they run with `RSUN_GPU_TESTS=1` and print SKIPPED otherwise.

mod support;

use rsun_core::types::{Grid, SolarParams};
use rsun_gpu::buffers::GpuBuffers;
use rsun_gpu::pipeline::{HorizonPipeline, RadiationPipeline};

/// A `rows x cols` grid filled by `f(row, col)`.
fn grid(rows: usize, cols: usize, f: impl Fn(usize, usize) -> f32) -> Grid {
    let mut g = Grid::new(rows, cols, f32::NAN);
    for r in 0..rows {
        for c in 0..cols {
            g.set(r, c, f(r, c));
        }
    }
    g
}

/// DEM, slope, aspect, latitude and longitude of a 10 x 10 grid of tilted cells (slope and
/// aspect vary per pixel so that a readback in the wrong order would show).
fn inputs(rows: usize, cols: usize) -> [Grid; 5] {
    [
        grid(rows, cols, |r, c| 1000.0 + (r * cols + c) as f32),
        grid(rows, cols, |r, c| {
            (5.0 + 3.0 * ((r + c) % 7) as f32).to_radians()
        }),
        grid(rows, cols, |r, c| ((r * 37 + c * 53) % 360) as f32),
        grid(rows, cols, |_, _| 40.0_f32.to_radians()),
        grid(rows, cols, |_, _| (-105.0_f32).to_radians()),
    ]
}

fn params(day: u16) -> SolarParams {
    SolarParams {
        day,
        step: 0.25,
        linke: 1.9,
        albedo: 0.2,
        solar_constant: 1367.0,
    }
}

#[test]
fn test_buffer_upload_and_readback() {
    let Some(ctx) = support::gpu() else {
        return;
    };
    let [dem, slope, aspect, lat, lon] = inputs(10, 10);
    let buffers = GpuBuffers::new(&ctx, &dem, &slope, &aspect, &lat).unwrap();
    assert_eq!(
        (buffers.rows, buffers.cols, buffers.n_pixels),
        (10, 10, 100)
    );

    // The uploaded validity mask reads back as all valid.
    assert_eq!(buffers.readback_validity(&ctx).unwrap(), vec![1u32; 100]);

    // The radiation outputs read back pixel by pixel in the CPU's order: every tilted
    // pixel has its own value, so a transposed or shifted readback fails here.
    let p = params(172);
    let gpu = RadiationPipeline::new(&ctx)
        .compute_day(&ctx, &buffers, &p)
        .unwrap();
    let cpu = rsun_core::compute_day(&dem, &slope, &aspect, &lat, &lon, None, &p);
    assert_eq!(gpu.glob_rad.rows, 10);
    assert_eq!(gpu.glob_rad.cols, 10);
    assert_eq!(
        support::assert_day_matches_cpu("10x10 tilted, day 172", &gpu, &cpu, p.step),
        100
    );
}

#[test]
fn test_buffer_with_nodata() {
    let Some(ctx) = support::gpu() else {
        return;
    };
    let [mut dem, slope, aspect, lat, _] = inputs(5, 5);
    dem.set(2, 2, f32::NAN);
    let buffers = GpuBuffers::new(&ctx, &dem, &slope, &aspect, &lat).unwrap();
    assert_eq!(buffers.n_pixels, 25);

    let mut expected = vec![1u32; 25];
    expected[2 * 5 + 2] = 0;
    assert_eq!(buffers.readback_validity(&ctx).unwrap(), expected);

    let gpu = RadiationPipeline::new(&ctx)
        .compute_day(&ctx, &buffers, &params(172))
        .unwrap();
    for i in 0..25 {
        let (g, t) = (gpu.glob_rad.data[i], gpu.insol_time.data[i]);
        if i == 2 * 5 + 2 {
            assert!(g.is_nan() && t.is_nan(), "nodata pixel: {g}, {t}");
        } else {
            assert!(
                g.is_finite() && g > 0.0 && t.is_finite(),
                "pixel {i}: {g}, {t}"
            );
        }
    }
}

/// F-C-451: a horizon buffer above the device's binding limit is an `Err` from
/// `create_buffer` (nothing is allocated), not a wgpu validation panic in `compute`.
#[test]
fn horizon_buffer_above_the_binding_limit_is_an_error() {
    let Some(ctx) = support::gpu() else {
        return;
    };
    let limit = ctx.max_binding_bytes();
    let dirs = 36u32;
    let n_pixels = u32::try_from(limit / (4 * dirs as u64) + 1).unwrap();
    let err = HorizonPipeline::new(&ctx)
        .create_buffer(&ctx, n_pixels, dirs)
        .err()
        .expect("a horizon buffer above the binding limit must be refused");
    eprintln!("{err}");
    assert!(err.contains("binds at most"), "{err}");

    // Just below the limit is accepted by the check (not allocated here).
    assert!(ctx
        .check_binding("test", (n_pixels as u64 - 1) * 4 * dirs as u64)
        .is_ok());
}

/// F-C-451: the other misuse cases return `Err` instead of panicking.
#[test]
fn misuse_is_an_error_not_a_panic() {
    let Some(ctx) = support::gpu() else {
        return;
    };
    let [dem, slope, aspect, lat, _] = inputs(4, 4);
    let [_, small, ..] = inputs(3, 4);
    assert!(GpuBuffers::new(&ctx, &dem, &small, &aspect, &lat)
        .err()
        .unwrap()
        .contains("slope grid is 3 x 4"));

    let buffers = GpuBuffers::new(&ctx, &dem, &slope, &aspect, &lat).unwrap();
    let rp = RadiationPipeline::new(&ctx);
    for bad in [
        SolarParams {
            step: 0.0,
            ..params(172)
        },
        SolarParams {
            step: 25.0,
            ..params(172)
        },
        SolarParams {
            day: 0,
            ..params(172)
        },
    ] {
        assert!(rp.compute_day(&ctx, &buffers, &bad).is_err(), "{bad:?}");
    }

    let hp = HorizonPipeline::new(&ctx);
    assert!(hp.create_buffer(&ctx, 16, 0).is_err());
    let other = hp.create_buffer(&ctx, 9, 8).unwrap();
    assert!(hp.compute(&ctx, &buffers, &other, 10.0, 10.0).is_err());
    let hbuf = hp.create_buffer(&ctx, 16, 8).unwrap();
    assert!(hp.compute(&ctx, &buffers, &hbuf, 0.0, 10.0).is_err());
    hp.compute(&ctx, &buffers, &hbuf, 10.0, 10.0).unwrap();
    assert_eq!(hp.readback(&ctx, &hbuf).unwrap().len(), 16 * 8);
}

/// F-C-562: GpuBuffers::new takes latitudes in radians and refuses any outside
/// [-pi/2, pi/2] (a grid in degrees gave zero radiation), as rsun_core::check_inputs does.
#[test]
fn latitude_in_degrees_is_an_error() {
    let Some(ctx) = support::gpu() else {
        return;
    };
    let [dem, slope, aspect, mut lat, _] = inputs(4, 4);
    lat.set(1, 2, 40.0);
    let e = GpuBuffers::new(&ctx, &dem, &slope, &aspect, &lat)
        .err()
        .expect("a latitude of 40 radians was accepted");
    assert!(e.contains("latitude") && e.contains("radians"), "{e}");
    lat.set(1, 2, f32::NAN);
    assert!(GpuBuffers::new(&ctx, &dem, &slope, &aspect, &lat).is_ok());
}

/// F-C-562 (review): a cell whose latitude is nodata (NaN, or the latitude grid's own
/// nodata value) is nodata in the output, as in `rsun_core::compute_day`. The validity mask
/// used to come from the DEM alone, so on wgpu such a cell came back as 0 Wh/m2 and 0 h of
/// sun. The cell still obstructs its neighbours' horizons: CPU horizons depend on the DEM
/// only, so the horizon pipeline must give the same angles with and without that latitude.
#[test]
fn nodata_latitude_cell_is_nodata_as_on_the_cpu() {
    let Some(ctx) = support::gpu() else {
        return;
    };
    let [mut dem, slope, aspect, mut lat, lon] = inputs(5, 5);
    dem.set(2, 2, 1100.0); // a peak that shades its neighbours
    let full_lat = lat.clone();
    lat.nodata = -9999.0;
    lat.set(2, 2, f32::NAN);
    lat.set(1, 3, -9999.0);

    let p = params(172);
    let cpu = rsun_core::compute_day(&dem, &slope, &aspect, &lat, &lon, None, &p);
    let buffers = GpuBuffers::new(&ctx, &dem, &slope, &aspect, &lat).unwrap();
    let mut mask = vec![1u32; 25];
    mask[2 * 5 + 2] = 2;
    mask[5 + 3] = 2;
    assert_eq!(buffers.readback_validity(&ctx).unwrap(), mask);
    let gpu = RadiationPipeline::new(&ctx)
        .compute_day(&ctx, &buffers, &p)
        .unwrap();
    for (r, c) in [(2, 2), (1, 3)] {
        let i = r * 5 + c;
        assert!(
            cpu.glob_rad.data[i].is_nan() && cpu.insol_time.data[i].is_nan(),
            "CPU ({r}, {c})"
        );
        let (g, t) = (gpu.glob_rad.data[i], gpu.insol_time.data[i]);
        assert!(
            g.is_nan() && t.is_nan(),
            "wgpu ({r}, {c}) with nodata latitude: glob {g}, insol {t} (CPU: NaN)"
        );
    }
    assert_eq!(
        support::assert_day_matches_cpu("5x5, two nodata latitudes", &gpu, &cpu, p.step),
        23
    );

    let hp = HorizonPipeline::new(&ctx);
    let horizons = |lat: &Grid| {
        let b = GpuBuffers::new(&ctx, &dem, &slope, &aspect, lat).unwrap();
        let h = hp.create_buffer(&ctx, 25, 8).unwrap();
        hp.compute(&ctx, &b, &h, 10.0, 10.0).unwrap();
        hp.readback(&ctx, &h).unwrap()
    };
    let with_nodata = horizons(&lat);
    assert!(with_nodata.iter().any(|&a| a > 0.1), "{with_nodata:?}");
    assert_eq!(with_nodata, horizons(&full_lat));
}
