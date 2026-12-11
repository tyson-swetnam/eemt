// SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
//
// SPDX-License-Identifier: GPL-2.0-or-later

//! The `rsun` binary refuses DEMs whose cell size is not in metres (F-C-426): Horn's slope
//! and the horizon march divide elevation differences [m] by the cell size, which
//! read_geotiff reports in CRS units.

use rsun_core::types::{GeoTransform, Grid};
use std::process::Command;

/// WGS 84 (EPSG:4326) as WKT1, so the test needs no PROJ database lookup of its own.
const WGS84_WKT: &str = r#"GEOGCS["WGS 84",DATUM["WGS_1984",SPHEROID["WGS 84",6378137,298.257223563]],PRIMEM["Greenwich",0],UNIT["degree",0.0174532925199433]]"#;

fn rsun(args: &[&str]) -> (bool, String) {
    let out = Command::new(env!("CARGO_BIN_EXE_rsun"))
        .args(args)
        .output()
        .expect("run rsun");
    (
        out.status.success(),
        String::from_utf8_lossy(&out.stderr).into_owned(),
    )
}

#[test]
fn geographic_dem_is_refused_with_a_message() {
    let dir = std::env::temp_dir().join(format!("rsun-cli-georef-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let p = |n: &str| dir.join(n).to_string_lossy().into_owned();

    // 5 x 5 cells of 1 arcsecond at 40 N, rising 1 m per column (true slope about 2.4 deg).
    let mut dem = Grid::new(5, 5, f32::NAN);
    for r in 0..5 {
        for c in 0..5 {
            dem.set(r, c, 1000.0 + c as f32);
        }
    }
    let geo = GeoTransform {
        x_origin: -105.0,
        y_origin: 40.0,
        x_res: 1.0 / 3600.0,
        y_res: 1.0 / 3600.0,
        crs_wkt: WGS84_WKT.to_string(),
    };
    rsun_core::io::write_geotiff(&p("dem.tif"), &dem, &geo, None).unwrap();

    let terrain = rsun(&[
        "terrain",
        "--dem",
        &p("dem.tif"),
        "--slope-out",
        &p("slope.tif"),
        "--aspect-out",
        &p("aspect.tif"),
    ]);
    let compute = rsun(&[
        "compute",
        "--dem",
        &p("dem.tif"),
        "--day",
        "172",
        "--gpu",
        "cpu",
        "--glob-rad",
        &p("glob.tif"),
    ]);
    let wrote_slope = std::path::Path::new(&p("slope.tif")).exists();
    let wrote_glob = std::path::Path::new(&p("glob.tif")).exists();
    std::fs::remove_dir_all(&dir).ok();

    for (name, (ok, stderr)) in [("terrain", terrain), ("compute", compute)] {
        assert!(!ok, "rsun {name} accepted a geographic DEM: {stderr}");
        assert!(
            stderr.contains("geographic") && stderr.contains("metres"),
            "rsun {name}: {stderr}"
        );
    }
    assert!(!wrote_slope && !wrote_glob, "an output was written");
}

/// WGS 84 / World Mercator (EPSG:3395) as WKT1.
const WORLD_MERCATOR_WKT: &str = r#"PROJCS["WGS 84 / World Mercator",GEOGCS["WGS 84",DATUM["WGS_1984",SPHEROID["WGS 84",6378137,298.257223563]],PRIMEM["Greenwich",0],UNIT["degree",0.0174532925199433]],PROJECTION["Mercator_1SP"],PARAMETER["central_meridian",0],PARAMETER["scale_factor",1],PARAMETER["false_easting",0],PARAMETER["false_northing",0],UNIT["metre",1],AXIS["Easting",EAST],AXIS["Northing",NORTH]]"#;

/// F-C-559: a World Mercator DEM at 35.8 N (scale factor 1.23, so its 10 m cells are
/// 8.1 m on the ground) was accepted by `rsun terrain` and `rsun compute`, with slopes 17 %
/// too low. Both refuse it now and write nothing.
#[test]
fn world_mercator_dem_is_refused_with_a_message() {
    let dir = std::env::temp_dir().join(format!("rsun-cli-merc-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let p = |n: &str| dir.join(n).to_string_lossy().into_owned();

    let mut dem = Grid::new(5, 5, f32::NAN);
    for r in 0..5 {
        for c in 0..5 {
            dem.set(r, c, 1000.0 + c as f32);
        }
    }
    // 106.5 W, 35.8 N in EPSG:3395.
    let geo = GeoTransform {
        x_origin: -11_855_526.0,
        y_origin: 4_248_141.0,
        x_res: 10.0,
        y_res: 10.0,
        crs_wkt: WORLD_MERCATOR_WKT.to_string(),
    };
    rsun_core::io::write_geotiff(&p("dem.tif"), &dem, &geo, None).unwrap();

    let terrain = rsun(&[
        "terrain",
        "--dem",
        &p("dem.tif"),
        "--slope-out",
        &p("slope.tif"),
        "--aspect-out",
        &p("aspect.tif"),
    ]);
    let compute = rsun(&[
        "compute",
        "--dem",
        &p("dem.tif"),
        "--day",
        "172",
        "--gpu",
        "cpu",
        "--glob-rad",
        &p("glob.tif"),
    ]);
    let wrote_slope = std::path::Path::new(&p("slope.tif")).exists();
    let wrote_glob = std::path::Path::new(&p("glob.tif")).exists();
    std::fs::remove_dir_all(&dir).ok();

    for (name, (ok, stderr)) in [("terrain", terrain), ("compute", compute)] {
        assert!(!ok, "rsun {name} accepted a World Mercator DEM: {stderr}");
        assert!(
            stderr.contains("scale factor") && stderr.contains("ground metres"),
            "rsun {name}: {stderr}"
        );
    }
    assert!(!wrote_slope && !wrote_glob, "an output was written");
}
