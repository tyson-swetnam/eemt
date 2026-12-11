// SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
//
// SPDX-License-Identifier: GPL-2.0-or-later

//! Write rsun-core's horizon angles for a GeoTIFF DEM to a raw file, for the comparison with
//! GRASS r.horizon (`rsun/scripts/compare_horizons_grass.sh`, SDR-037 A).
//!
//! ```text
//! cargo run --release -p rsun-core --features io --example dump_horizons -- DEM OUT.f32 N
//! ```
//!
//! `OUT.f32` holds `rows * cols * N` little-endian f32 radians in the `HorizonGrid` layout
//! (row 0 = north, direction d at compass azimuth 360 d / N degrees, clockwise from grid
//! north); `OUT.f32.json` records rows, cols, N and the cell size.

use std::io::Write;

fn main() -> Result<(), String> {
    let args: Vec<String> = std::env::args().collect();
    if args.len() != 4 {
        return Err(format!("usage: {} DEM OUT.f32 N_DIRECTIONS", args[0]));
    }
    let n: usize = args[3]
        .parse()
        .map_err(|e| format!("N_DIRECTIONS {:?}: {e}", args[3]))?;
    if n == 0 {
        return Err("N_DIRECTIONS must be > 0".into());
    }
    let (dem, geo) = rsun_core::io::read_geotiff(&args[1])?;
    rsun_core::io::check_elevation_unit(&args[1])?;
    let (ew_res, ns_res) = rsun_core::io::cell_size_metres(&geo, dem.rows, dem.cols)?;
    let hg = rsun_core::horizon::compute_horizons(&dem, ew_res, ns_res, n);

    let mut bytes = Vec::with_capacity(hg.angles.len() * 4);
    for v in &hg.angles {
        bytes.extend_from_slice(&v.to_le_bytes());
    }
    let mut f = std::fs::File::create(&args[2]).map_err(|e| format!("{}: {e}", args[2]))?;
    f.write_all(&bytes)
        .map_err(|e| format!("{}: {e}", args[2]))?;

    let meta = format!(
        "{{\"rows\": {}, \"cols\": {}, \"n_directions\": {}, \"ew_res\": {}, \"ns_res\": {}, \
         \"layout\": \"row-major, row 0 north, direction d at compass 360*d/n deg\"}}\n",
        hg.rows, hg.cols, hg.n_directions, geo.x_res, geo.y_res
    );
    std::fs::write(format!("{}.json", args[2]), meta).map_err(|e| e.to_string())?;
    eprintln!(
        "wrote {} ({} x {} cells, {} directions)",
        args[2], hg.rows, hg.cols, hg.n_directions
    );
    Ok(())
}
