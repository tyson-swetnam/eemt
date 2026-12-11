// SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
//
// SPDX-License-Identifier: GPL-2.0-or-later

//! GPU buffer management for raster grids.
//!
//! Handles upload of rsun-core Grid data to GPU storage buffers
//! and readback of computed results.

use crate::context::GpuContext;
use rsun_core::types::Grid;
use wgpu::util::DeviceExt;

/// A set of GPU buffers for solar radiation computation.
pub struct GpuBuffers {
    /// DEM elevation [f32, rows*cols]
    pub dem: wgpu::Buffer,
    /// Slope [f32, rows*cols] in radians
    pub slope: wgpu::Buffer,
    /// Aspect [f32, rows*cols]: compass degrees (0 = North, clockwise), as terrain::slope_aspect writes it
    pub aspect: wgpu::Buffer,
    /// Latitude [f32, rows*cols] in radians
    pub latitude: wgpu::Buffer,
    /// Validity mask [u32, rows*cols]: 1 = valid, 0 = DEM nodata, 2 = latitude nodata on a
    /// valid DEM cell. The radiation shader computes only cells marked 1 (as
    /// `rsun_core::compute_day`, which masks DEM and latitude nodata); the horizon shader
    /// skips only cells marked 0, since horizons depend on the DEM alone.
    pub validity: wgpu::Buffer,
    /// Global radiation output [f32, rows*cols]
    pub glob_rad: wgpu::Buffer,
    /// Insolation time output [f32, rows*cols]
    pub insol_time: wgpu::Buffer,
    /// Staging buffer for readback
    pub staging: wgpu::Buffer,
    /// Grid dimensions
    pub rows: u32,
    pub cols: u32,
    pub n_pixels: u32,
}

impl GpuBuffers {
    /// Create GPU buffers from rsun-core Grid data.
    ///
    /// Uploads DEM, slope, aspect and latitude (no shader reads the longitude, so there is
    /// no longitude buffer) and creates the output buffers for glob_rad and insol_time.
    pub fn new(
        ctx: &GpuContext,
        dem: &Grid,
        slope: &Grid,
        aspect: &Grid,
        lat: &Grid,
    ) -> Result<Self, String> {
        // The shaders index every input with the DEM's pixel index: a grid of another shape
        // would be read out of range (wgpu clamps, so the result would be plausible and
        // wrong). Same contract as rsun_core::check_inputs.
        for (name, g) in [("slope", slope), ("aspect", aspect), ("latitude", lat)] {
            if !dem.same_shape(g) {
                return Err(format!(
                    "GpuBuffers::new: {name} grid is {} x {} ({} values), DEM is {} x {}",
                    g.rows,
                    g.cols,
                    g.data.len(),
                    dem.rows,
                    dem.cols
                ));
            }
        }
        // Latitudes in radians only (F-C-562): degrees gave zero radiation silently.
        rsun_core::check_latitudes(lat).map_err(|e| format!("GpuBuffers::new: {e}"))?;
        let n_pixels = u32::try_from(dem.rows * dem.cols).map_err(|_| {
            format!(
                "GpuBuffers::new: {} x {} cells exceed the shaders' u32 pixel index",
                dem.rows, dem.cols
            )
        })?;
        let buf_size = (n_pixels as u64) * 4; // f32 = 4 bytes
                                              // Every grid is bound whole: a binding above the device limit is a wgpu validation
                                              // error, which wgpu turns into a panic (F-C-451). Refuse it here instead.
        ctx.check_binding("each input grid", buf_size)?;
        ctx.push_error_scopes();

        // Build the validity mask (see `validity`). A nodata latitude (NaN or the grid's
        // nodata value, which check_latitudes lets through) used to be computed as a latitude
        // and came back as 0 Wh/m2 where the CPU writes NaN (F-C-562).
        let validity_data: Vec<u32> = (0..dem.rows)
            .flat_map(|r| {
                (0..dem.cols).map(move |c| {
                    if dem.is_nodata(r, c) {
                        0u32
                    } else if lat.is_nodata(r, c) {
                        2u32
                    } else {
                        1u32
                    }
                })
            })
            .collect();

        let dem_buf = ctx
            .device
            .create_buffer_init(&wgpu::util::BufferInitDescriptor {
                label: Some("dem"),
                contents: bytemuck::cast_slice(&dem.data),
                usage: wgpu::BufferUsages::STORAGE,
            });

        let slope_buf = ctx
            .device
            .create_buffer_init(&wgpu::util::BufferInitDescriptor {
                label: Some("slope"),
                contents: bytemuck::cast_slice(&slope.data),
                usage: wgpu::BufferUsages::STORAGE,
            });

        let aspect_buf = ctx
            .device
            .create_buffer_init(&wgpu::util::BufferInitDescriptor {
                label: Some("aspect"),
                contents: bytemuck::cast_slice(&aspect.data),
                usage: wgpu::BufferUsages::STORAGE,
            });

        let lat_buf = ctx
            .device
            .create_buffer_init(&wgpu::util::BufferInitDescriptor {
                label: Some("latitude"),
                contents: bytemuck::cast_slice(&lat.data),
                usage: wgpu::BufferUsages::STORAGE,
            });

        let validity_buf = ctx
            .device
            .create_buffer_init(&wgpu::util::BufferInitDescriptor {
                label: Some("validity"),
                contents: bytemuck::cast_slice(&validity_data),
                usage: wgpu::BufferUsages::STORAGE | wgpu::BufferUsages::COPY_SRC,
            });

        let glob_rad_buf = ctx.device.create_buffer(&wgpu::BufferDescriptor {
            label: Some("glob_rad"),
            size: buf_size,
            usage: wgpu::BufferUsages::STORAGE | wgpu::BufferUsages::COPY_SRC,
            mapped_at_creation: false,
        });

        let insol_time_buf = ctx.device.create_buffer(&wgpu::BufferDescriptor {
            label: Some("insol_time"),
            size: buf_size,
            usage: wgpu::BufferUsages::STORAGE | wgpu::BufferUsages::COPY_SRC,
            mapped_at_creation: false,
        });

        let staging_buf = ctx.device.create_buffer(&wgpu::BufferDescriptor {
            label: Some("staging"),
            size: buf_size,
            usage: wgpu::BufferUsages::MAP_READ | wgpu::BufferUsages::COPY_DST,
            mapped_at_creation: false,
        });

        ctx.pop_error_scopes("GpuBuffers::new")?;

        Ok(GpuBuffers {
            dem: dem_buf,
            slope: slope_buf,
            aspect: aspect_buf,
            latitude: lat_buf,
            validity: validity_buf,
            glob_rad: glob_rad_buf,
            insol_time: insol_time_buf,
            staging: staging_buf,
            rows: dem.rows as u32,
            cols: dem.cols as u32,
            n_pixels,
        })
    }

    /// Read back a GPU buffer (one f32 per pixel) to the CPU.
    pub fn readback(&self, ctx: &GpuContext, source: &wgpu::Buffer) -> Result<Vec<f32>, String> {
        self.readback_as(ctx, source)
    }

    fn readback_as<T: bytemuck::Pod>(
        &self,
        ctx: &GpuContext,
        source: &wgpu::Buffer,
    ) -> Result<Vec<T>, String> {
        let buf_size = (self.n_pixels as u64) * 4;

        let mut encoder = ctx
            .device
            .create_command_encoder(&wgpu::CommandEncoderDescriptor {
                label: Some("readback_encoder"),
            });
        encoder.copy_buffer_to_buffer(source, 0, &self.staging, 0, buf_size);
        ctx.queue.submit(Some(encoder.finish()));

        crate::context::read_staging(ctx, &self.staging, "buffer readback")
    }

    /// Read back glob_rad buffer as a Grid.
    pub fn readback_glob_rad(&self, ctx: &GpuContext) -> Result<Grid, String> {
        let data = self.readback(ctx, &self.glob_rad)?;
        Ok(Grid {
            data,
            rows: self.rows as usize,
            cols: self.cols as usize,
            nodata: f32::NAN,
        })
    }

    /// Read back insol_time buffer as a Grid.
    pub fn readback_insol_time(&self, ctx: &GpuContext) -> Result<Grid, String> {
        let data = self.readback(ctx, &self.insol_time)?;
        Ok(Grid {
            data,
            rows: self.rows as usize,
            cols: self.cols as usize,
            nodata: f32::NAN,
        })
    }

    /// Read back the validity mask (1 = valid, 0 = DEM nodata, 2 = latitude nodata), one
    /// value per pixel.
    pub fn readback_validity(&self, ctx: &GpuContext) -> Result<Vec<u32>, String> {
        self.readback_as(ctx, &self.validity)
    }
}
