// SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
//
// SPDX-License-Identifier: GPL-2.0-or-later

// Horizon angle pre-computation compute shader.
//
// For each pixel, march along N azimuthal directions across the DEM
// and record the maximum elevation angle to the horizon.
//
// Each thread handles one pixel for one direction.
// Dispatch: ceil(n_pixels / 64) workgroups per direction, iterated over directions.

struct HorizonParams {
    n_pixels: u32,
    cols: u32,
    rows: u32,
    n_directions: u32,
    direction_idx: u32,   // which direction this dispatch computes
    ew_res: f32,          // east-west cell resolution (meters)
    ns_res: f32,          // north-south cell resolution (meters)
    dispatch_x: u32,      // workgroups in x dimension (for 2D dispatch)
    dcol: f32,            // columns per march step (east positive), from the host
    drow: f32,            // rows per march step (south positive), from the host
    _pad0: u32,
    _pad1: u32,
}

@group(0) @binding(0) var<uniform> params: HorizonParams;
@group(0) @binding(1) var<storage, read> dem: array<f32>;
// 0 = DEM nodata; any other value (1, or 2 for a latitude nodata cell) has an elevation.
@group(0) @binding(2) var<storage, read> validity: array<u32>;
@group(0) @binding(3) var<storage, read_write> horizons: array<f32>;

const EARTH_RADIUS_M: f32 = 6371000.0;

// horizon::cell_offset in f32: the nearest whole-cell offset of k * d; an exact half-cell
// tie goes away from the pixel when `away` (columns), towards it otherwise (rows).
// o = k d rounded, e = k d - o (exact where fma is fused, as on NVIDIA Vulkan), so a rounded
// product that lands on a half is a tie only when e == 0.
fn cell_offset(fk: f32, d: f32, away: bool) -> f32 {
    let o = fk * d;
    let e = fma(fk, d, -o);
    let fl = floor(o);
    let fr = o - fl;
    if fr > 0.5 {
        return fl + 1.0;
    }
    if fr < 0.5 {
        return fl;
    }
    if e != 0.0 {
        return select(fl, fl + 1.0, e > 0.0);
    }
    return select(fl, fl + 1.0, (o > 0.0) == away);
}

// The march is rsun-core's horizon::march_pixel (r.horizon semantics, SDR-037 A) and the CUDA
// kernel's: direction d has compass azimuth 2 pi d / N (0 = North, clockwise); step k is at
// (col + k dcol, row + k drow) with (dcol, drow) computed by the host in f64 and rounded to
// f32 (horizon::march_steps), the offset k d rounded to the nearest cell as
// horizon::cell_offset does (see cell_offset below); a sampled cell contributes at the distance between the cell centres with the
// Earth-curvature drop L^2 / (2R); nodata cells never obstruct; a nodata pixel gets 0.
@compute @workgroup_size(64)
fn main(@builtin(global_invocation_id) id: vec3<u32>) {
    let pixel_idx = id.y * params.dispatch_x * 64u + id.x;
    if pixel_idx >= params.n_pixels {
        return;
    }
    let out_idx = pixel_idx * params.n_directions + params.direction_idx;

    if validity[pixel_idx] == 0u {
        horizons[out_idx] = 0.0;
        return;
    }

    let row = f32(pixel_idx / params.cols);
    let col = f32(pixel_idx % params.cols);
    let z0 = dem[pixel_idx];

    var tan_max: f32 = 0.0;
    var k: u32 = 1u;
    loop {
        let fk = f32(k);
        k += 1u;
        let c = col + cell_offset(fk, params.dcol, true);
        let r = row + cell_offset(fk, params.drow, false);
        if c < 0.0 || c >= f32(params.cols) || r < 0.0 || r >= f32(params.rows) {
            break;
        }
        if c == col && r == row {
            continue;
        }
        let remote_idx = u32(r) * params.cols + u32(c);
        if validity[remote_idx] == 0u {
            continue;
        }
        let dx = (c - col) * params.ew_res;
        let dy = (r - row) * params.ns_res;
        let l = sqrt(dx * dx + dy * dy);
        let t = (dem[remote_idx] - z0 - l * l / (2.0 * EARTH_RADIUS_M)) / l;
        if tan_max < t {
            tan_max = t;
        }
    }

    horizons[out_idx] = atan(tan_max);
}
