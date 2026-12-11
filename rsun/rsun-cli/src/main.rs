// SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
//
// SPDX-License-Identifier: GPL-2.0-or-later

use clap::{Parser, Subcommand};
use rsun_core::horizon::compute_horizons;
use rsun_core::horizon::HorizonGrid;
use rsun_core::io::{
    cell_size_metres, check_elevation_unit, compute_latlon_grid, read_geotiff, write_geotiff,
    write_geotiff_with_metadata,
};
use rsun_core::terrain::slope_aspect;
use rsun_core::types::{Grid, SolarParams, MONTHS, MONTH_DAYS, MONTH_DAYS_LEAP};
use std::time::Instant;

/// rsun — solar radiation toolkit (Rust port of GRASS GIS r.sun)
#[derive(Parser)]
#[command(name = "rsun", version = env!("CARGO_PKG_VERSION"), about = "GPU-accelerated solar radiation computation")]
struct Cli {
    #[command(subcommand)]
    command: Commands,
}

#[derive(Subcommand)]
enum Commands {
    /// Compute solar radiation for one or more days
    Compute {
        /// Input DEM GeoTIFF
        #[arg(long)]
        dem: String,

        /// Day specification: single day ("172"), range ("1-365"), or "all"
        #[arg(long)]
        day: String,

        /// Time step in decimal hours, in (0, 1] (default: 0.5; 15 minutes is 0.25)
        #[arg(long, default_value_t = 0.5)]
        step: f64,

        /// Linke turbidity factor, in [1, 8] (default: 1.9, SDR-069)
        #[arg(long, default_value_t = SolarParams::DEFAULT_LINKE)]
        linke: f64,

        /// Surface albedo (default: 0.2)
        #[arg(long, default_value_t = 0.2)]
        albedo: f64,

        /// Backend: "auto" (default: CUDA, else wgpu, else CPU), "cpu", "cuda[:N]" (CUDA
        /// device N, default 0) or "wgpu[:N]" (wgpu adapter N as listed by `rsun info`).
        /// The backends differ in floating-point precision (CPU f64, GPU f32); the one used
        /// is printed and written to every output raster's RSUN_BACKEND metadata item.
        #[arg(long, default_value = "auto")]
        gpu: String,

        /// Output global radiation GeoTIFF (single-day mode)
        #[arg(long)]
        glob_rad: Option<String>,

        /// Output insolation time GeoTIFF (single-day mode)
        #[arg(long)]
        insol_time: Option<String>,

        /// Output directory (multi-day mode)
        #[arg(long)]
        output_dir: Option<String>,

        /// Calendar year for leap year support
        #[arg(long)]
        year: Option<u16>,

        /// Number of horizon directions for topographic shading (0 = disabled, 36 = typical)
        #[arg(long, default_value_t = 0)]
        horizons: usize,

        /// Generate monthly sum GeoTIFFs after daily computation (multi-day mode only)
        #[arg(long)]
        monthly_sums: bool,
    },

    /// Compute slope and aspect from a DEM
    Terrain {
        #[arg(long)]
        dem: String,
        #[arg(long)]
        slope_out: String,
        #[arg(long)]
        aspect_out: String,
    },

    /// Show version, GPU, and backend info
    Info,
}

fn parse_days(spec: &str, year: Option<u16>) -> Result<Vec<u16>, String> {
    let is_leap = year.map(is_leap_year).unwrap_or(false);
    let max_day: u16 = if is_leap { 366 } else { 365 };

    if spec == "all" {
        return Ok((1..=max_day).collect());
    }
    if let Some(dash_pos) = spec.find('-') {
        let start: u16 = spec[..dash_pos]
            .parse()
            .map_err(|_| format!("Invalid start day: '{}'", &spec[..dash_pos]))?;
        let end: u16 = spec[dash_pos + 1..]
            .parse()
            .map_err(|_| format!("Invalid end day: '{}'", &spec[dash_pos + 1..]))?;
        if start < 1 || end > max_day || start > end {
            return Err(format!(
                "Day range {start}-{end} out of bounds (1-{max_day})"
            ));
        }
        return Ok((start..=end).collect());
    }
    let d: u16 = spec.parse().map_err(|_| format!("Invalid day: '{spec}'"))?;
    if d < 1 || d > max_day {
        return Err(format!("Day {d} out of bounds (1-{max_day})"));
    }
    Ok(vec![d])
}

fn is_leap_year(year: u16) -> bool {
    let y = year as u32;
    (y % 4 == 0 && y % 100 != 0) || y % 400 == 0
}

fn run() -> Result<(), String> {
    let cli = Cli::parse();

    match cli.command {
        Commands::Info => {
            println!("rsun v{}", env!("CARGO_PKG_VERSION"));
            println!("Backend: rsun-core (Rust port of GRASS GIS r.sun)");
            println!("GDAL support: enabled");
            println!();
            #[cfg(not(feature = "cuda"))]
            {
                println!("CUDA: not compiled in (built without the `cuda` feature)");
                println!();
            }

            // CUDA devices
            #[cfg(feature = "cuda")]
            {
                let cuda_devs = rsun_cuda::CudaHorizonContext::list_devices();
                if let Err(e) = rsun_cuda::cuda_available() {
                    println!("CUDA: not available ({e})");
                } else if cuda_devs.is_empty() {
                    println!("CUDA: not available (no device)");
                } else {
                    println!("CUDA devices ({}):", cuda_devs.len());
                    for d in &cuda_devs {
                        println!("  {d}");
                    }
                }
                println!();
            }

            // wgpu/Vulkan adapters
            let adapters = rsun_gpu::context::GpuContext::list_adapters();
            if adapters.is_empty() {
                println!("wgpu: none detected");
            } else {
                println!("wgpu adapters ({}):", adapters.len());
                for (i, a) in adapters.iter().enumerate() {
                    println!(
                        "  [{i}] {} ({}, {}, max_buffer={}MB)",
                        a.name,
                        a.backend,
                        a.device_type,
                        a.max_buffer_bytes / (1024 * 1024)
                    );
                }
            }
        }

        Commands::Terrain {
            dem,
            slope_out,
            aspect_out,
        } => {
            eprintln!("Reading DEM: {dem}");
            let (dem_grid, geo) = read_geotiff(&dem)?;
            check_elevation_unit(&dem)?;
            let (ew_res, ns_res) = cell_size_metres(&geo, dem_grid.rows, dem_grid.cols)?;
            eprintln!(
                "DEM size: {}x{} (rows x cols)",
                dem_grid.rows, dem_grid.cols
            );
            eprintln!("Computing slope and aspect...");
            let (slope_grid, aspect_grid) = slope_aspect(&dem_grid, ew_res, ns_res);
            write_geotiff(&slope_out, &slope_grid, &geo, Some(&dem))?;
            write_geotiff(&aspect_out, &aspect_grid, &geo, Some(&dem))?;
            eprintln!("Wrote: {slope_out}, {aspect_out}");
        }

        Commands::Compute {
            dem,
            day,
            step,
            linke,
            albedo,
            gpu,
            glob_rad,
            insol_time,
            output_dir,
            year,
            horizons,
            monthly_sums,
        } => {
            let days = parse_days(&day, year)?;
            let multi_day = days.len() > 1;
            check_cli_params(step, linke, albedo)?;
            BackendRequest::parse(&gpu)?;

            check_output_flags(
                multi_day,
                glob_rad.is_some() || insol_time.is_some(),
                output_dir.is_some(),
                monthly_sums,
            )?;

            if let Some(ref out_dir) = output_dir {
                std::fs::create_dir_all(format!("{out_dir}/global/daily"))
                    .map_err(|e| format!("Failed to create output dirs: {e}"))?;
                std::fs::create_dir_all(format!("{out_dir}/insol/daily"))
                    .map_err(|e| format!("Failed to create output dirs: {e}"))?;
                if monthly_sums {
                    std::fs::create_dir_all(format!("{out_dir}/global/monthly"))
                        .map_err(|e| format!("Failed to create output dirs: {e}"))?;
                    std::fs::create_dir_all(format!("{out_dir}/insol/monthly"))
                        .map_err(|e| format!("Failed to create output dirs: {e}"))?;
                }
            }

            // Read DEM
            eprintln!("Reading DEM: {dem}");
            let (dem_grid, geo) = read_geotiff(&dem)?;
            check_elevation_unit(&dem)?;
            let (ew_res, ns_res) = cell_size_metres(&geo, dem_grid.rows, dem_grid.cols)?;
            let n_pixels = dem_grid.rows * dem_grid.cols;
            eprintln!(
                "DEM size: {}x{} ({} pixels)",
                dem_grid.rows, dem_grid.cols, n_pixels
            );

            // Compute lat/lon and terrain
            eprintln!("Computing lat/lon coordinate grids...");
            let (lat_grid, lon_grid) = compute_latlon_grid(dem_grid.rows, dem_grid.cols, &geo)?;
            eprintln!("Computing slope and aspect...");
            let (slope_grid, aspect_grid) = slope_aspect(&dem_grid, ew_res, ns_res);

            let request = BackendRequest::parse(&gpu)?;

            // Horizon pre-computation (optional topographic shading).
            let (horizon_grid, horizon_backend) = if horizons > 0 {
                eprintln!("Computing horizon angles ({horizons} directions)...");
                let t0 = Instant::now();
                let inputs = [&dem_grid, &slope_grid, &aspect_grid, &lat_grid];
                let (hg, label) =
                    compute_horizons_with(request, inputs, (ew_res, ns_res), horizons)?;
                eprintln!(
                    "  Horizons computed in {:.1}s on {label}",
                    t0.elapsed().as_secs_f64()
                );
                (Some(hg), Some(label))
            } else {
                (None, None)
            };

            let engine = RadiationEngine::select(
                request,
                &dem_grid,
                &slope_grid,
                &aspect_grid,
                &lat_grid,
                horizon_grid.as_ref(),
            )?;
            let backend = match &horizon_backend {
                Some(h) => format!("radiation={}; horizons={h}", engine.label()),
                None => format!("radiation={}; horizons=none", engine.label()),
            };
            eprintln!("Backend: {backend}");
            let metadata = [
                ("RSUN_BACKEND", backend.as_str()),
                ("RSUN_VERSION", env!("CARGO_PKG_VERSION")),
            ];

            let total_days = days.len();
            let start_time = Instant::now();
            eprintln!("Processing {total_days} days...");
            for (i, &d) in days.iter().enumerate() {
                let params = SolarParams {
                    day: d,
                    step,
                    linke,
                    albedo,
                    solar_constant: 1367.0,
                };
                let result = engine.compute_day(
                    &dem_grid,
                    &slope_grid,
                    &aspect_grid,
                    &lat_grid,
                    &lon_grid,
                    horizon_grid.as_ref(),
                    &params,
                )?;

                if (i + 1) % 50 == 0 || i + 1 == total_days || total_days == 1 {
                    let elapsed = start_time.elapsed().as_secs_f64();
                    let rate = (i + 1) as f64 / elapsed;
                    eprintln!(
                        "  Day {}/{} (DOY {}) — {:.1} days/sec",
                        i + 1,
                        total_days,
                        d,
                        rate
                    );
                }

                write_outputs(
                    &result,
                    d,
                    &glob_rad,
                    &insol_time,
                    &output_dir,
                    &geo,
                    &dem,
                    &metadata,
                )?;
            }

            let total_elapsed = start_time.elapsed();
            eprintln!(
                "Done. {} days in {:.1}s ({:.1} days/sec, {})",
                total_days,
                total_elapsed.as_secs_f64(),
                total_days as f64 / total_elapsed.as_secs_f64(),
                backend
            );

            // Monthly sum generation
            if monthly_sums {
                if let Some(ref out_dir) = output_dir {
                    eprintln!("Generating monthly sums...");
                    let is_leap = year.map(is_leap_year).unwrap_or(false);
                    let month_days = if is_leap {
                        &MONTH_DAYS_LEAP
                    } else {
                        &MONTH_DAYS
                    };

                    for (month_idx, &(start_day, end_day)) in month_days.iter().enumerate() {
                        // Collect daily files for this month that were actually computed
                        let month_days_in_range: Vec<u16> =
                            (start_day..=end_day).filter(|d| days.contains(d)).collect();
                        let month_name = MONTHS[month_idx];

                        // A month sum is written only when every day of the month was
                        // computed: a partial sum under the full-month file name would read
                        // as a monthly total.
                        if !complete_month(&month_days_in_range, start_day, end_day) {
                            if !month_days_in_range.is_empty() {
                                eprintln!(
                                    "  {month_name}: skipped, {} of {} days computed",
                                    month_days_in_range.len(),
                                    end_day - start_day + 1
                                );
                            }
                            continue;
                        }

                        // Sum glob_rad. The sums carry the daily rasters' RSUN_BACKEND and
                        // RSUN_VERSION: every day of this run came from the same engine.
                        let glob_sum = sum_daily_geotiffs(
                            &month_days_in_range,
                            &format!("{out_dir}/global/daily"),
                            "total_sun_day",
                        )?;
                        let glob_out =
                            format!("{out_dir}/global/monthly/total_sun_{month_name}_sum.tif");
                        write_geotiff_with_metadata(
                            &glob_out,
                            &glob_sum,
                            &geo,
                            Some(&dem),
                            &metadata,
                        )?;

                        // Sum insol_time
                        let insol_sum = sum_daily_geotiffs(
                            &month_days_in_range,
                            &format!("{out_dir}/insol/daily"),
                            "hours_sun_day",
                        )?;
                        let insol_out =
                            format!("{out_dir}/insol/monthly/hours_sun_{month_name}_sum.tif");
                        write_geotiff_with_metadata(
                            &insol_out,
                            &insol_sum,
                            &geo,
                            Some(&dem),
                            &metadata,
                        )?;

                        eprintln!("  {month_name}: {} days summed", month_days_in_range.len());
                    }
                    eprintln!("Monthly sums complete.");
                }
            }
        }
    }

    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn write_outputs(
    result: &rsun_core::types::DayResult,
    day: u16,
    glob_rad: &Option<String>,
    insol_time: &Option<String>,
    output_dir: &Option<String>,
    geo: &rsun_core::types::GeoTransform,
    dem_path: &str,
    metadata: &[(&str, &str)],
) -> Result<(), String> {
    let (glob_path, insol_path) = if let Some(ref out_dir) = output_dir {
        (
            Some(format!("{out_dir}/global/daily/total_sun_day_{day}.tif")),
            Some(format!("{out_dir}/insol/daily/hours_sun_day_{day}.tif")),
        )
    } else {
        (glob_rad.clone(), insol_time.clone())
    };

    if let Some(ref path) = glob_path {
        write_geotiff_with_metadata(path, &result.glob_rad, geo, Some(dem_path), metadata)?;
    }
    if let Some(ref path) = insol_path {
        write_geotiff_with_metadata(path, &result.insol_time, geo, Some(dem_path), metadata)?;
    }
    Ok(())
}

/// Reject output flag combinations that would be silently ignored: explicit raster paths
/// together with --output-dir (the directory layout wins), --monthly-sums without
/// --output-dir (the sums read the daily files from it), several days without
/// --output-dir, or no output at all.
fn check_output_flags(
    multi_day: bool,
    explicit_paths: bool,
    output_dir: bool,
    monthly_sums: bool,
) -> Result<(), String> {
    if output_dir && explicit_paths {
        return Err(
            "--glob-rad/--insol-time cannot be combined with --output-dir (the directory \
             layout names the files)"
                .to_string(),
        );
    }
    if monthly_sums && !output_dir {
        return Err("--monthly-sums requires --output-dir".to_string());
    }
    if multi_day && !output_dir {
        return Err("--output-dir required for multi-day computation".to_string());
    }
    if !explicit_paths && !output_dir {
        return Err(
            "At least one of --glob-rad, --insol-time, or --output-dir required".to_string(),
        );
    }
    Ok(())
}

/// Whether `computed` (sorted, within the month) covers every day `first..=last`.
fn complete_month(computed: &[u16], first: u16, last: u16) -> bool {
    computed.len() == usize::from(last - first + 1)
}

/// The CLI's step range [h]: r.sun accepts (0, 24], but a step above one hour is almost
/// always a step in minutes passed as hours (15 instead of 0.25), which integrates one
/// sample per 15 h.
const CLI_MAX_STEP_H: f64 = 1.0;

/// Check the radiation parameters before any file is read: rsun-core's domain
/// (SolarParams::validate) plus the CLI's step limit.
fn check_cli_params(step: f64, linke: f64, albedo: f64) -> Result<(), String> {
    SolarParams {
        day: 1,
        step,
        linke,
        albedo,
        solar_constant: 1367.0,
    }
    .validate()
    .map_err(|e| format!("invalid parameter: {e}"))?;
    if step > CLI_MAX_STEP_H {
        return Err(format!(
            "--step {step} is in decimal hours and must be at most {CLI_MAX_STEP_H} \
             (15 minutes is --step 0.25)"
        ));
    }
    Ok(())
}

/// The backend asked for with `--gpu`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum BackendRequest {
    /// CUDA if available, else wgpu, else CPU (each fallback is printed).
    Auto,
    /// rsun-core on the CPU for horizons and radiation.
    Cpu,
    /// CUDA device N for horizons and radiation; an error if unavailable.
    Cuda(usize),
    /// wgpu adapter N (or the default adapter); an error if unavailable.
    Wgpu(Option<usize>),
}

impl BackendRequest {
    fn parse(s: &str) -> Result<Self, String> {
        let index = |n: &str| {
            n.parse::<usize>()
                .map_err(|_| format!("--gpu {s}: '{n}' is not a device index"))
        };
        match s {
            "auto" => Ok(Self::Auto),
            "cpu" => Ok(Self::Cpu),
            "cuda" => Ok(Self::Cuda(0)),
            "wgpu" => Ok(Self::Wgpu(None)),
            _ => {
                if let Some(n) = s.strip_prefix("cuda:") {
                    Ok(Self::Cuda(index(n)?))
                } else if let Some(n) = s.strip_prefix("wgpu:") {
                    Ok(Self::Wgpu(Some(index(n)?)))
                } else if s.parse::<usize>().is_ok() {
                    Err(format!(
                        "--gpu {s}: a bare index is ambiguous (CUDA device or wgpu adapter); \
                         use --gpu cuda:{s} or --gpu wgpu:{s}"
                    ))
                } else {
                    Err(format!(
                        "--gpu {s}: expected auto, cpu, cuda, cuda:N, wgpu or wgpu:N"
                    ))
                }
            }
        }
    }
}

/// A wgpu context on adapter `index` (as `rsun info` lists them) or the default adapter, or
/// why there is none.
fn wgpu_context(index: Option<usize>) -> Result<rsun_gpu::context::GpuContext, String> {
    rsun_gpu::context::GpuContext::try_new(index)
}

/// Compute the horizon grid on the requested backend. Returns the grid and a label of the
/// backend that computed it.
fn compute_horizons_with(
    request: BackendRequest,
    [dem_grid, slope, aspect, lat]: [&Grid; 4],
    (ew_res, ns_res): (f64, f64),
    horizons: usize,
) -> Result<(HorizonGrid, String), String> {
    let n_pixels = dem_grid.rows * dem_grid.cols;
    let cpu = || -> Result<(HorizonGrid, String), String> {
        Ok((
            compute_horizons(dem_grid, ew_res, ns_res, horizons),
            "cpu".to_string(),
        ))
    };
    let buf_bytes = (n_pixels as u64) * (horizons as u64) * 4;
    #[cfg(feature = "cuda")]
    let cuda = |dev: usize| -> Result<(HorizonGrid, String), String> {
        let ctx = rsun_cuda::CudaHorizonContext::new(dev)?;
        let hg = ctx.compute_horizons(dem_grid, ew_res, ns_res, horizons)?;
        Ok((hg, format!("cuda:{dev} ({})", ctx.device_name)))
    };
    #[cfg(not(feature = "cuda"))]
    let cuda = |_dev: usize| -> Result<(HorizonGrid, String), String> {
        Err("this rsun was built without the `cuda` feature".to_string())
    };
    let wgpu = |index: Option<usize>| -> Result<(HorizonGrid, String), String> {
        let ctx = wgpu_context(index)?;
        // rsun-gpu checks the binding limit itself (create_buffer returns Err); checking
        // here first avoids uploading the grids for nothing.
        ctx.check_binding("the horizon grid", buf_bytes)?;
        let buffers = rsun_gpu::buffers::GpuBuffers::new(&ctx, dem_grid, slope, aspect, lat)?;
        let h_pipeline = rsun_gpu::pipeline::HorizonPipeline::new(&ctx);
        let h_buf = h_pipeline.create_buffer(&ctx, buffers.n_pixels, horizons as u32)?;
        h_pipeline.compute(&ctx, &buffers, &h_buf, ew_res, ns_res)?;
        let angles = h_pipeline.readback(&ctx, &h_buf)?;
        let azimuths = (0..horizons)
            .map(|d| 2.0 * std::f64::consts::PI * d as f64 / horizons as f64)
            .collect();
        Ok((
            HorizonGrid {
                angles,
                rows: dem_grid.rows,
                cols: dem_grid.cols,
                n_directions: horizons,
                azimuths,
            },
            format!("wgpu ({})", ctx.adapter_name),
        ))
    };
    match request {
        BackendRequest::Cpu => cpu(),
        BackendRequest::Cuda(dev) => cuda(dev),
        BackendRequest::Wgpu(index) => wgpu(index),
        BackendRequest::Auto => cuda(0)
            .or_else(|e| {
                eprintln!("  CUDA horizons unavailable: {e}");
                wgpu(None)
            })
            .or_else(|e| {
                eprintln!("  wgpu horizons unavailable: {e}; using the CPU");
                cpu()
            }),
    }
}

/// The radiation backend, with whatever it uploaded once for all days.
// One engine exists per run, so the size of the wgpu variant does not matter.
#[allow(clippy::large_enum_variant)]
enum RadiationEngine {
    Cpu,
    Wgpu {
        ctx: rsun_gpu::context::GpuContext,
        buffers: rsun_gpu::buffers::GpuBuffers,
        pipeline: rsun_gpu::pipeline::RadiationPipeline,
    },
    #[cfg(feature = "cuda")]
    Cuda {
        ctx: rsun_cuda::CudaRadiationContext,
        device: usize,
    },
}

impl RadiationEngine {
    fn select(
        request: BackendRequest,
        dem: &Grid,
        slope: &Grid,
        aspect: &Grid,
        lat: &Grid,
        horizons: Option<&HorizonGrid>,
    ) -> Result<Self, String> {
        #[cfg(feature = "cuda")]
        let cuda = |dev: usize| -> Result<Self, String> {
            let ctx = rsun_cuda::CudaRadiationContext::new(dev, dem, slope, aspect, lat, horizons)?;
            Ok(Self::Cuda { ctx, device: dev })
        };
        #[cfg(not(feature = "cuda"))]
        let cuda = |_dev: usize| -> Result<Self, String> {
            Err("this rsun was built without the `cuda` feature".to_string())
        };
        let wgpu = |index: Option<usize>| -> Result<Self, String> {
            if horizons.is_some() {
                return Err(
                    "the wgpu radiation shader has no horizon shading (use --gpu cpu or cuda)"
                        .to_string(),
                );
            }
            let ctx = wgpu_context(index)?;
            let buffers = rsun_gpu::buffers::GpuBuffers::new(&ctx, dem, slope, aspect, lat)?;
            let pipeline = rsun_gpu::pipeline::RadiationPipeline::new(&ctx);
            Ok(Self::Wgpu {
                ctx,
                buffers,
                pipeline,
            })
        };
        match request {
            BackendRequest::Cpu => Ok(Self::Cpu),
            BackendRequest::Cuda(dev) => cuda(dev),
            BackendRequest::Wgpu(index) => wgpu(index),
            BackendRequest::Auto => cuda(0)
                .or_else(|e| {
                    eprintln!("CUDA radiation unavailable: {e}");
                    wgpu(None)
                })
                .or_else(|e| {
                    eprintln!("wgpu radiation unavailable: {e}; using the CPU");
                    Ok(Self::Cpu)
                }),
        }
    }

    fn label(&self) -> String {
        match self {
            Self::Cpu => "cpu".to_string(),
            Self::Wgpu { ctx, .. } => format!("wgpu ({})", ctx.adapter_name),
            #[cfg(feature = "cuda")]
            Self::Cuda { ctx, device } => format!("cuda:{device} ({})", ctx.device_name),
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn compute_day(
        &self,
        dem: &Grid,
        slope: &Grid,
        aspect: &Grid,
        lat: &Grid,
        lon: &Grid,
        horizons: Option<&HorizonGrid>,
        params: &SolarParams,
    ) -> Result<rsun_core::types::DayResult, String> {
        match self {
            Self::Cpu => {
                rsun_core::check_inputs(dem, slope, aspect, lat, lon, horizons, params)?;
                Ok(rsun_core::compute_day(
                    dem, slope, aspect, lat, lon, horizons, params,
                ))
            }
            Self::Wgpu {
                ctx,
                buffers,
                pipeline,
            } => pipeline.compute_day(ctx, buffers, params),
            #[cfg(feature = "cuda")]
            Self::Cuda { ctx, .. } => ctx.compute_day(params),
        }
    }
}

fn main() {
    if let Err(e) = run() {
        eprintln!("Error: {e}");
        std::process::exit(1);
    }
}

/// Sum a set of daily GeoTIFFs into a single Grid (pixel-wise addition).
/// NaN values are propagated: a pixel is NaN if any contributing day is NaN.
fn sum_daily_geotiffs(days: &[u16], dir: &str, prefix: &str) -> Result<Grid, String> {
    let first_path = format!("{dir}/{prefix}_{}.tif", days[0]);
    let (first, _) = read_geotiff(&first_path)?;

    let mut sum_data: Vec<f64> = first.data.iter().map(|&v| v as f64).collect();

    for &day in &days[1..] {
        let path = format!("{dir}/{prefix}_{day}.tif");
        let (grid, _) = read_geotiff(&path)?;
        for (i, &v) in grid.data.iter().enumerate() {
            sum_data[i] += v as f64;
        }
    }

    let mut result = Grid::new(first.rows, first.cols, f32::NAN);
    result.data = sum_data.iter().map(|&v| v as f32).collect();
    Ok(result)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// SDR-069 A: `rsun compute` defaults to Linke 1.9 (was 3.0).
    #[test]
    fn compute_defaults_to_linke_1_9() {
        let cli = Cli::try_parse_from(["rsun", "compute", "--dem", "d.tif", "--day", "1"]).unwrap();
        match cli.command {
            Commands::Compute { linke, step, .. } => {
                assert_eq!(linke, 1.9);
                assert_eq!(step, 0.5);
            }
            _ => panic!("not the compute subcommand"),
        }
    }

    #[test]
    fn output_flags_that_would_be_ignored_are_errors() {
        assert_eq!(check_output_flags(false, true, false, false), Ok(()));
        assert_eq!(check_output_flags(true, false, true, true), Ok(()));
        assert!(check_output_flags(false, true, true, false).is_err());
        assert!(check_output_flags(false, true, false, true).is_err());
        assert!(check_output_flags(true, false, false, false).is_err());
        assert!(check_output_flags(false, false, false, false).is_err());
    }

    #[test]
    fn only_complete_months_are_summed() {
        assert!(complete_month(&(1..=31).collect::<Vec<u16>>(), 1, 31));
        assert!(!complete_month(&[1, 2, 3], 1, 31));
        assert!(!complete_month(&[], 32, 59));
    }

    #[test]
    fn backend_request_parses_the_documented_forms() {
        assert_eq!(BackendRequest::parse("auto"), Ok(BackendRequest::Auto));
        assert_eq!(BackendRequest::parse("cpu"), Ok(BackendRequest::Cpu));
        assert_eq!(BackendRequest::parse("cuda"), Ok(BackendRequest::Cuda(0)));
        assert_eq!(BackendRequest::parse("cuda:2"), Ok(BackendRequest::Cuda(2)));
        assert_eq!(
            BackendRequest::parse("wgpu"),
            Ok(BackendRequest::Wgpu(None))
        );
        assert_eq!(
            BackendRequest::parse("wgpu:1"),
            Ok(BackendRequest::Wgpu(Some(1)))
        );
    }

    #[test]
    fn backend_request_rejects_ambiguous_and_unknown_values() {
        let e = BackendRequest::parse("1").unwrap_err();
        assert!(e.contains("cuda:1") && e.contains("wgpu:1"), "{e}");
        assert!(BackendRequest::parse("bogus").is_err());
        assert!(BackendRequest::parse("cuda:x").is_err());
    }

    #[test]
    fn cli_params_reject_minutes_as_hours_and_out_of_range_values() {
        assert_eq!(check_cli_params(0.5, 1.9, 0.2), Ok(()));
        assert_eq!(check_cli_params(0.25, 1.9, 0.2), Ok(()));
        let e = check_cli_params(15.0, 1.9, 0.2).unwrap_err();
        assert!(e.contains("--step 0.25"), "{e}");
        assert!(check_cli_params(0.0, 1.9, 0.2).is_err());
        assert!(check_cli_params(-0.5, 1.9, 0.2).is_err());
        assert!(check_cli_params(0.5, 0.3, 0.2).is_err());
        assert!(check_cli_params(0.5, 1.9, 1.5).is_err());
    }

    /// The CPU engine exists in every build (with and without the `cuda` feature) and
    /// computes: a build without `cuda` used to compile the whole radiation chain out.
    #[test]
    fn cpu_engine_computes_in_every_build() {
        let mut dem = Grid::new(5, 5, f32::NAN);
        let mut lat = Grid::new(5, 5, f32::NAN);
        for r in 0..5 {
            for c in 0..5 {
                dem.set(r, c, 1000.0);
                lat.set(r, c, 40.0_f32.to_radians());
            }
        }
        let lon = Grid {
            data: vec![0.0; 25],
            rows: 5,
            cols: 5,
            nodata: f32::NAN,
        };
        let (slope, aspect) = rsun_core::terrain::slope_aspect(&dem, 10.0, 10.0);
        let engine =
            RadiationEngine::select(BackendRequest::Cpu, &dem, &slope, &aspect, &lat, None)
                .unwrap();
        assert_eq!(engine.label(), "cpu");
        let params = SolarParams {
            day: 172,
            step: 0.5,
            linke: 1.9,
            albedo: 0.2,
            solar_constant: 1367.0,
        };
        let r = engine
            .compute_day(&dem, &slope, &aspect, &lat, &lon, None, &params)
            .unwrap();
        // Interior cell of a flat plain at 40 N on day 172: about 8 kWh m-2.
        let g = r.glob_rad.get(2, 2);
        assert!(g > 5000.0 && g < 12000.0, "glob {g}");
    }
}
