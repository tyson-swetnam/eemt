// SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
//
// SPDX-License-Identifier: GPL-2.0-or-later

//! GeoTIFF I/O (`io` feature). `sol/examples/mcn_10m.tif` is tracked in the repository, so a
//! missing file is a failure, never a skip; the Gordon Gulch DEM is read when
//! `RSUN_GORDON_GULCH_DEM` is set (a set variable pointing at a missing or different file
//! fails).

#![cfg(feature = "io")]

mod common;

use rsun_core::io;
use rsun_core::types::{GeoTransform, Grid};

#[test]
fn read_mcn_10m() {
    let dem_path = common::data::tracked("sol/examples/mcn_10m.tif");
    let (grid, geo) = io::read_geotiff(&dem_path).expect("Failed to read DEM");
    // 211 rows x 228 columns of 10 m, EPSG:26913, NaN nodata (92 cells).
    assert_eq!((grid.rows, grid.cols), (211, 228));
    assert!((geo.x_res - 10.0).abs() < 1e-9 && (geo.y_res - 10.0).abs() < 1e-9);
    let nodata = (0..grid.rows)
        .flat_map(|r| (0..grid.cols).map(move |c| (r, c)))
        .filter(|&(r, c)| grid.is_nodata(r, c))
        .count();
    assert_eq!(nodata, 92, "nodata cells");
    assert!(geo.crs_wkt.contains("26913"), "CRS: {}", geo.crs_wkt);

    // Pixel centres reproject to about 35.8 N, 106.6 W.
    let (lat, lon) = io::compute_latlon_grid(grid.rows, grid.cols, &geo).expect("lat/lon");
    let (la, lo) = (
        lat.get(105, 114).to_degrees() as f64,
        lon.get(105, 114).to_degrees() as f64,
    );
    assert!(
        (la - 35.8).abs() < 0.1 && (lo + 106.6).abs() < 0.1,
        "{la} {lo}"
    );
}

#[test]
fn read_gordon_gulch_when_configured() {
    let Some(path) = common::data::gordon_gulch_dem() else {
        return;
    };
    let (grid, geo) = io::read_geotiff(&path).expect("Failed to read the Gordon Gulch DEM");
    assert_eq!((grid.rows, grid.cols), (296, 434));
    assert!((geo.x_res - 10.0).abs() < 1e-6, "x_res {}", geo.x_res);
}

#[test]
fn write_read_roundtrip() {
    let mut grid = Grid::new(5, 5, f32::NAN);
    for r in 0..5 {
        for c in 0..5 {
            grid.set(r, c, (r * 5 + c) as f32 * 100.0);
        }
    }
    grid.set(2, 2, f32::NAN);

    let geo = GeoTransform {
        x_origin: 1000.0,
        y_origin: 50.0,
        x_res: 10.0,
        y_res: 20.0,
        crs_wkt: String::new(),
    };

    // A path of this process's own, not a fixed name in a shared /tmp.
    let dir = std::env::temp_dir().join(format!("rsun-io-test-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let tmp = dir.join("roundtrip.tif");
    let tmp = tmp.to_str().unwrap();
    io::write_geotiff_with_metadata(tmp, &grid, &geo, None, &[("RSUN_BACKEND", "cpu")])
        .expect("Failed to write");

    let (grid2, geo2) = io::read_geotiff(tmp).expect("Failed to read back");
    let backend = io::read_metadata_item(tmp, "RSUN_BACKEND").expect("metadata");
    let missing = io::read_metadata_item(tmp, "RSUN_NOT_SET").expect("metadata");
    std::fs::remove_dir_all(&dir).ok();
    assert_eq!(backend.as_deref(), Some("cpu"));
    assert_eq!(missing, None);
    assert_eq!((grid2.rows, grid2.cols), (5, 5));
    assert_eq!(
        (geo2.x_origin, geo2.y_origin, geo2.x_res, geo2.y_res),
        (1000.0, 50.0, 10.0, 20.0)
    );
    for r in 0..5 {
        for c in 0..5 {
            let (a, b) = (grid.get(r, c), grid2.get(r, c));
            assert!(
                a.to_bits() == b.to_bits() || (a.is_nan() && b.is_nan()),
                "({r},{c}): wrote {a}, read {b}"
            );
        }
    }
}
