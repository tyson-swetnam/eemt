// SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
//
// SPDX-License-Identifier: GPL-2.0-or-later

//! Gordon Gulch DEM integration tests — GPU vs CPU comparison.
//!
//! Loads the real Gordon Gulch 10m DEM (434×296, ~128K pixels),
//! runs both CPU and GPU compute paths, and compares results
//! pixel-by-pixel with RMSE and max relative error metrics.
//!
//! Requires `RSUN_GPU_TESTS=1` with a GPU adapter, GDAL for I/O, and the Gordon Gulch DEM via
//! `RSUN_GORDON_GULCH_DEM` (fetch with `rsun/scripts/fetch_gordon_gulch_dem.sh`); each
//! test prints SKIPPED and returns when either variable is unset.

mod support;

use rsun_core::io::{compute_latlon_grid, read_geotiff};
use rsun_core::terrain::slope_aspect;
use rsun_core::types::{Grid, SolarParams};
use rsun_gpu::buffers::GpuBuffers;
use rsun_gpu::pipeline::RadiationPipeline;

/// Load Gordon Gulch DEM and compute all derived grids.
fn load_gordon_gulch(path: &str) -> (Grid, Grid, Grid, Grid, Grid) {
    let (dem, geo) = read_geotiff(path).expect("Failed to read Gordon Gulch DEM");
    let (slope, aspect) = slope_aspect(&dem, geo.x_res, geo.y_res);
    let (lat_grid, lon_grid) =
        compute_latlon_grid(dem.rows, dem.cols, &geo).expect("Failed to compute lat/lon grid");
    (dem, slope, aspect, lat_grid, lon_grid)
}

// ============================================================================
// GPU vs CPU — Single Day Comparison
// ============================================================================

#[test]
fn test_gordon_gulch_gpu_vs_cpu_summer() {
    let Some(ctx) = support::gpu() else {
        return;
    };
    let Some(path) = support::core_common::data::gordon_gulch_dem() else {
        return;
    };
    let (dem, slope, aspect, lat_grid, lon_grid) = load_gordon_gulch(&path);

    let params = SolarParams {
        day: 172,
        step: 0.5,
        linke: 3.0,
        albedo: 0.2,
        solar_constant: 1367.0,
    };

    let buffers = GpuBuffers::new(&ctx, &dem, &slope, &aspect, &lat_grid, &lon_grid).unwrap();
    let gpu_result = RadiationPipeline::new(&ctx)
        .compute_day(&ctx, &buffers, &params)
        .unwrap();
    let cpu_result =
        rsun_core::compute_day(&dem, &slope, &aspect, &lat_grid, &lon_grid, None, &params);
    let n = support::assert_day_matches_cpu("Gordon Gulch day 172", &gpu_result, &cpu_result, 0.5);
    // Every cell except the DEM border (no Horn neighbourhood) is compared.
    assert!(n > 120_000, "only {n} pixels compared");
}

#[test]
fn test_gordon_gulch_gpu_vs_cpu_winter() {
    let Some(ctx) = support::gpu() else {
        return;
    };
    let Some(path) = support::core_common::data::gordon_gulch_dem() else {
        return;
    };
    let (dem, slope, aspect, lat_grid, lon_grid) = load_gordon_gulch(&path);

    let params = SolarParams {
        day: 355,
        step: 0.5,
        linke: 3.0,
        albedo: 0.2,
        solar_constant: 1367.0,
    };

    let buffers = GpuBuffers::new(&ctx, &dem, &slope, &aspect, &lat_grid, &lon_grid).unwrap();
    let gpu_result = RadiationPipeline::new(&ctx)
        .compute_day(&ctx, &buffers, &params)
        .unwrap();
    let cpu_result =
        rsun_core::compute_day(&dem, &slope, &aspect, &lat_grid, &lon_grid, None, &params);
    let n = support::assert_day_matches_cpu("Gordon Gulch day 355", &gpu_result, &cpu_result, 0.5);
    assert!(n > 120_000, "only {n} pixels compared");
}

// ============================================================================
// GPU vs CPU — Seasonal Batch (reuse buffers)
// ============================================================================

#[test]
fn test_gordon_gulch_gpu_seasonal_batch() {
    let Some(ctx) = support::gpu() else {
        return;
    };
    let Some(path) = support::core_common::data::gordon_gulch_dem() else {
        return;
    };
    let (dem, slope, aspect, lat_grid, lon_grid) = load_gordon_gulch(&path);

    // Upload once, compute 4 days
    let buffers = GpuBuffers::new(&ctx, &dem, &slope, &aspect, &lat_grid, &lon_grid).unwrap();
    let pipeline = RadiationPipeline::new(&ctx);

    let seasonal_days = [1u16, 91, 172, 274];
    let labels = ["Winter", "Spring", "Summer", "Fall"];
    let mut gpu_means = Vec::new();
    let mut cpu_means = Vec::new();

    for (i, &day) in seasonal_days.iter().enumerate() {
        let params = SolarParams {
            day,
            step: 0.5,
            linke: 3.0,
            albedo: 0.2,
            solar_constant: 1367.0,
        };

        let gpu_result = pipeline.compute_day(&ctx, &buffers, &params).unwrap();
        let cpu_result =
            rsun_core::compute_day(&dem, &slope, &aspect, &lat_grid, &lon_grid, None, &params);
        support::assert_day_matches_cpu(labels[i], &gpu_result, &cpu_result, 0.5);

        let gpu_mean = valid_mean(&gpu_result.glob_rad);
        let cpu_mean = valid_mean(&cpu_result.glob_rad);
        eprintln!(
            "  {}: GPU={:.0}, CPU={:.0} Wh/m²",
            labels[i], gpu_mean, cpu_mean
        );
        gpu_means.push(gpu_mean);
        cpu_means.push(cpu_mean);
    }

    // Both GPU and CPU should show same seasonal pattern
    // Winter < Spring < Summer, Summer > Fall
    for means in [&gpu_means, &cpu_means] {
        assert!(means[0] < means[1], "Winter should be < Spring");
        assert!(means[1] < means[2], "Spring should be < Summer");
        assert!(means[2] > means[3], "Summer should be > Fall");
    }
}

// ============================================================================
// GPU Nodata Consistency
// ============================================================================

#[test]
fn test_gordon_gulch_gpu_nodata_consistency() {
    let Some(ctx) = support::gpu() else {
        return;
    };
    let Some(path) = support::core_common::data::gordon_gulch_dem() else {
        return;
    };
    let (dem, slope, aspect, lat_grid, lon_grid) = load_gordon_gulch(&path);

    let params = SolarParams {
        day: 172,
        step: 0.5,
        linke: 3.0,
        albedo: 0.2,
        solar_constant: 1367.0,
    };

    let buffers = GpuBuffers::new(&ctx, &dem, &slope, &aspect, &lat_grid, &lon_grid).unwrap();
    let gpu_result = RadiationPipeline::new(&ctx)
        .compute_day(&ctx, &buffers, &params)
        .unwrap();
    let cpu_result =
        rsun_core::compute_day(&dem, &slope, &aspect, &lat_grid, &lon_grid, None, &params);

    // The same pixels are NaN on both (per pixel, not just in count), in both outputs.
    for (name, g, c) in [
        ("glob_rad", &gpu_result.glob_rad, &cpu_result.glob_rad),
        ("insol_time", &gpu_result.insol_time, &cpu_result.insol_time),
    ] {
        let mismatched = g
            .data
            .iter()
            .zip(&c.data)
            .filter(|(a, b)| a.is_nan() != b.is_nan())
            .count();
        let nan = c.data.iter().filter(|v| v.is_nan()).count();
        eprintln!("{name}: {nan} NaN pixels on the CPU, {mismatched} NaN mismatches");
        assert_eq!(
            mismatched, 0,
            "{name}: NaN masks differ in {mismatched} pixels"
        );
        assert!(nan < c.data.len(), "{name}: every pixel is NaN");
    }
}

/// Mean of valid (non-NaN) pixels.
fn valid_mean(grid: &Grid) -> f64 {
    let mut sum = 0.0_f64;
    let mut count = 0usize;
    for &v in &grid.data {
        if !v.is_nan() {
            sum += v as f64;
            count += 1;
        }
    }
    if count > 0 {
        sum / count as f64
    } else {
        0.0
    }
}
