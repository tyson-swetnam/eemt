// SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
//
// SPDX-License-Identifier: GPL-2.0-or-later

mod support;

use rsun_core::types::{Grid, SolarParams};
use rsun_gpu::buffers::GpuBuffers;
use rsun_gpu::pipeline::RadiationPipeline;
use std::time::Instant;

fn make_test_data(rows: usize, cols: usize) -> (Grid, Grid, Grid, Grid, Grid) {
    let mut dem = Grid::new(rows, cols, f32::NAN);
    let mut slope = Grid::new(rows, cols, f32::NAN);
    let mut aspect = Grid::new(rows, cols, f32::NAN);
    let mut lat = Grid::new(rows, cols, f32::NAN);
    let mut lon = Grid::new(rows, cols, f32::NAN);
    for r in 0..rows {
        for c in 0..cols {
            // Gentle slope to make it more realistic
            dem.set(r, c, 2500.0 + (r as f32) * 0.5);
            slope.set(r, c, 0.05); // ~3 degrees
            aspect.set(r, c, 180.0); // south-facing
            lat.set(r, c, 40.0_f32.to_radians());
            lon.set(r, c, (-105.0_f32).to_radians());
        }
    }
    (dem, slope, aspect, lat, lon)
}

#[test]
fn test_multi_day_gpu_batch() {
    let Some(ctx) = support::gpu() else {
        return;
    };
    let (dem, slope, aspect, lat, lon) = make_test_data(100, 100);
    let buffers = GpuBuffers::new(&ctx, &dem, &slope, &aspect, &lat, &lon).unwrap();
    let pipeline = RadiationPipeline::new(&ctx);

    let days: Vec<u16> = (1..=365).collect();

    // GPU: batch all 365 days (DEM stays in GPU memory)
    let gpu_start = Instant::now();
    let mut gpu_results = Vec::new();
    for &day in &days {
        let params = SolarParams {
            day,
            step: 0.5,
            linke: 3.0,
            albedo: 0.2,
            solar_constant: 1367.0,
        };
        gpu_results.push(pipeline.compute_day(&ctx, &buffers, &params).unwrap());
    }
    let gpu_elapsed = gpu_start.elapsed();

    // CPU: batch all 365 days
    let cpu_start = Instant::now();
    let mut cpu_results = Vec::new();
    for &day in &days {
        let params = SolarParams {
            day,
            step: 0.5,
            linke: 3.0,
            albedo: 0.2,
            solar_constant: 1367.0,
        };
        cpu_results.push(rsun_core::compute_day(
            &dem, &slope, &aspect, &lat, &lon, None, &params,
        ));
    }
    let cpu_elapsed = cpu_start.elapsed();

    let speedup = cpu_elapsed.as_secs_f64() / gpu_elapsed.as_secs_f64();

    eprintln!("\n=== 365-Day Benchmark (100x100 = 10K pixels) ===");
    eprintln!(
        "GPU: {:.2}s ({:.1}ms/day)",
        gpu_elapsed.as_secs_f64(),
        gpu_elapsed.as_millis() as f64 / 365.0
    );
    eprintln!(
        "CPU: {:.2}s ({:.1}ms/day)",
        cpu_elapsed.as_secs_f64(),
        cpu_elapsed.as_millis() as f64 / 365.0
    );
    eprintln!("Speedup: {speedup:.1}x");

    // Every pixel of every day agrees with the CPU (timings are printed, not asserted: they
    // depend on the host).
    for (gpu, cpu) in gpu_results.iter().zip(&cpu_results) {
        support::assert_day_matches_cpu(&format!("day {}", cpu.day), gpu, cpu, 0.5);
    }
}

#[test]
fn test_gpu_throughput_larger_grid() {
    // Test with a larger grid to measure GPU utilization
    let Some(ctx) = support::gpu() else {
        return;
    };
    let (dem, slope, aspect, lat, lon) = make_test_data(500, 500);
    let buffers = GpuBuffers::new(&ctx, &dem, &slope, &aspect, &lat, &lon).unwrap();
    let pipeline = RadiationPipeline::new(&ctx);

    let params = SolarParams {
        day: 172,
        step: 0.5,
        linke: 3.0,
        albedo: 0.2,
        solar_constant: 1367.0,
    };

    // Warm up
    pipeline.compute_day(&ctx, &buffers, &params).unwrap();

    // Benchmark: 10 days
    let gpu_start = Instant::now();
    let mut gpu_days = Vec::new();
    for day in 170..180 {
        let p = SolarParams { day, ..params };
        gpu_days.push(pipeline.compute_day(&ctx, &buffers, &p).unwrap());
    }
    let gpu_elapsed = gpu_start.elapsed();

    // CPU benchmark: 10 days
    let cpu_start = Instant::now();
    let mut cpu_days = Vec::new();
    for day in 170..180 {
        let p = SolarParams { day, ..params };
        cpu_days.push(rsun_core::compute_day(
            &dem, &slope, &aspect, &lat, &lon, None, &p,
        ));
    }
    let cpu_elapsed = cpu_start.elapsed();

    // The timed results are the real ones: all 250,000 pixels of every day must agree.
    for (gpu, cpu) in gpu_days.iter().zip(&cpu_days) {
        let n = support::assert_day_matches_cpu(&format!("day {}", cpu.day), gpu, cpu, 0.5);
        assert_eq!(n, 500 * 500);
    }

    let speedup = cpu_elapsed.as_secs_f64() / gpu_elapsed.as_secs_f64();
    let pixels = 500 * 500;

    eprintln!("\n=== 10-Day Benchmark (500x500 = 250K pixels) ===");
    eprintln!(
        "GPU: {:.2}s ({:.0}ms/day, {:.0} Mpixels/s)",
        gpu_elapsed.as_secs_f64(),
        gpu_elapsed.as_millis() as f64 / 10.0,
        pixels as f64 * 10.0 / gpu_elapsed.as_secs_f64() / 1e6
    );
    eprintln!(
        "CPU: {:.2}s ({:.0}ms/day, {:.0} Mpixels/s)",
        cpu_elapsed.as_secs_f64(),
        cpu_elapsed.as_millis() as f64 / 10.0,
        pixels as f64 * 10.0 / cpu_elapsed.as_secs_f64() / 1e6
    );
    eprintln!("Speedup: {speedup:.1}x");
}
