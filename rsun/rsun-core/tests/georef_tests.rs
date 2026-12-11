// SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
//
// SPDX-License-Identifier: GPL-2.0-or-later

//! Georeferencing of the GeoTIFF I/O (`io` feature): which rasters rsun accepts, and the
//! latitudes it derives from them. Each raster is written in the test with GDAL, in a
//! directory of this process's own.

#![cfg(feature = "io")]

use gdal::raster::Buffer;
use gdal::spatial_ref::SpatialRef;
use gdal::DriverManager;
use rsun_core::io;
use rsun_core::types::{GeoTransform, Grid};
use std::path::PathBuf;

/// A directory for this test's files (removed by the caller).
fn scratch(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("rsun-georef-{}-{name}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

fn wkt(epsg: u32) -> String {
    SpatialRef::from_epsg(epsg).unwrap().to_wkt().unwrap()
}

/// Write a 3 x 3 Float32 GeoTIFF with the GDAL geotransform `gt` and CRS `wkt` (may be empty).
fn write_raw(path: &str, gt: [f64; 6], wkt: &str) {
    let driver = DriverManager::get_driver_by_name("GTiff").unwrap();
    let mut ds = driver
        .create_with_band_type::<f32, _>(path, 3, 3, 1)
        .unwrap();
    ds.set_geo_transform(&gt).unwrap();
    if !wkt.is_empty() {
        ds.set_projection(wkt).unwrap();
    }
    let mut band = ds.rasterband(1).unwrap();
    let mut buf = Buffer::new((3, 3), (0..9).map(|v| 1000.0 + v as f32).collect());
    band.write((0, 0), (3, 3), &mut buf).unwrap();
}

// --- F-C-425: a raster without a CRS is not geographic -----------------------------------

/// Projected coordinates without a CRS used to be read as degrees: latitude 4.4 million
/// degrees, no error.
#[test]
fn latlon_requires_a_crs() {
    let geo = GeoTransform {
        x_origin: 450_000.0,
        y_origin: 4_430_000.0,
        x_res: 10.0,
        y_res: 10.0,
        crs_wkt: String::new(),
    };
    let e = io::compute_latlon_grid(2, 2, &geo).unwrap_err();
    assert!(e.contains("no coordinate reference system"), "{e}");
}

/// A geographic CRS whose coordinates are not degrees of latitude and longitude is an error.
#[test]
fn geographic_coordinates_must_be_degrees() {
    let geo = GeoTransform {
        x_origin: 450_000.0,
        y_origin: 4_430_000.0,
        x_res: 10.0,
        y_res: 10.0,
        crs_wkt: wkt(4326),
    };
    let e = io::compute_latlon_grid(2, 2, &geo).unwrap_err();
    assert!(e.contains("outside"), "{e}");

    // A real geographic grid still works: centres at 40.0 N, 105.0 W.
    let geo = GeoTransform {
        x_origin: -105.005,
        y_origin: 40.005,
        x_res: 0.01,
        y_res: 0.01,
        crs_wkt: wkt(4326),
    };
    let (lat, lon) = io::compute_latlon_grid(1, 1, &geo).unwrap();
    let (la, lo) = (
        (lat.get(0, 0) as f64).to_degrees(),
        (lon.get(0, 0) as f64).to_degrees(),
    );
    assert!(
        (la - 40.0).abs() < 1e-4 && (lo + 105.0).abs() < 1e-4,
        "{la} {lo}"
    );
}

// --- F-C-427: only north-up, unrotated rasters ---------------------------------------------

/// A south-up raster (positive y pixel size) used to be read as north-up, mirroring its
/// latitudes; a rotated raster was accepted with a pixel size of 0. Both are errors now, and
/// a north-up raster is read as before.
#[test]
fn read_geotiff_rejects_south_up_and_rotated_rasters() {
    let dir = scratch("orientation");
    let path = |n: &str| dir.join(n).to_string_lossy().into_owned();
    let utm = wkt(32613);

    write_raw(
        &path("north_up.tif"),
        [500_000.0, 10.0, 0.0, 3_964_000.0, 0.0, -10.0],
        &utm,
    );
    write_raw(
        &path("south_up.tif"),
        [500_000.0, 10.0, 0.0, 3_963_970.0, 0.0, 10.0],
        &utm,
    );
    write_raw(
        &path("rotated90.tif"),
        [500_000.0, 0.0, 10.0, 3_964_000.0, 10.0, 0.0],
        &utm,
    );
    write_raw(
        &path("rotated30.tif"),
        [500_000.0, 8.66, 5.0, 3_964_000.0, 5.0, -8.66],
        &utm,
    );
    write_raw(
        &path("east_to_west.tif"),
        [500_030.0, -10.0, 0.0, 3_964_000.0, 0.0, -10.0],
        &utm,
    );

    let north_up = io::read_geotiff(&path("north_up.tif"));
    let others: Vec<(&str, Result<_, String>)> =
        ["south_up", "rotated90", "rotated30", "east_to_west"]
            .into_iter()
            .map(|n| (n, io::read_geotiff(&path(&format!("{n}.tif"))).map(|_| ())))
            .collect();
    std::fs::remove_dir_all(&dir).ok();

    let (_, geo) = north_up.expect("north-up raster");
    assert_eq!((geo.x_res, geo.y_res), (10.0, 10.0));
    for (name, r) in others {
        let e = r.expect_err(name);
        assert!(e.contains("north-up"), "{name}: {e}");
    }
}

// --- F-C-428: write errors are reported ----------------------------------------------------

/// A CRS that cannot be set, or a source raster that cannot be opened, used to be ignored:
/// the file was written without a CRS and the call returned Ok.
#[test]
fn write_geotiff_reports_a_crs_it_cannot_write() {
    let dir = scratch("write");
    let out = dir.join("out.tif").to_string_lossy().into_owned();
    let grid = Grid::new(3, 3, f32::NAN);
    let geo = |crs: &str| GeoTransform {
        x_origin: 500_000.0,
        y_origin: 3_964_000.0,
        x_res: 10.0,
        y_res: 10.0,
        crs_wkt: crs.to_string(),
    };
    let bad_crs = io::write_geotiff(&out, &grid, &geo("NOT A CRS"), None);
    let missing_source = io::write_geotiff(
        &out,
        &grid,
        &geo(""),
        Some(&dir.join("missing.tif").to_string_lossy()),
    );
    let good = io::write_geotiff(&out, &grid, &geo(&wkt(32613)), None);
    let read_back = io::read_geotiff(&out);
    std::fs::remove_dir_all(&dir).ok();

    let e = bad_crs.expect_err("unparsable CRS");
    assert!(e.contains("CRS"), "{e}");
    let e = missing_source.expect_err("missing source raster");
    assert!(e.contains("missing.tif"), "{e}");
    good.expect("valid CRS");
    let (_, geo2) = read_back.expect("read back");
    assert!(
        geo2.crs_wkt.contains("32613"),
        "CRS read back: {}",
        geo2.crs_wkt
    );
}

// --- F-C-426: slope and horizons need the cell size in metres --------------------------

/// read_geotiff reports the cell size in CRS units; the CLI and Python passed it to Horn's
/// slope as metres, so a 1-arcsecond geographic DEM got slopes of 89.98 degrees for 2.42,
/// and a US-survey-foot DEM 1.75 degrees for 5.71. `cell_size_metres` accepts a projected
/// CRS in metres only.
#[test]
fn cell_size_must_be_metres() {
    let geo = |crs: String, res: f64| GeoTransform {
        x_origin: 0.0,
        y_origin: 0.0,
        x_res: res,
        y_res: res,
        crs_wkt: crs,
    };
    assert_eq!(
        io::cell_size_metres(&geo(wkt(26913), 10.0)),
        Ok((10.0, 10.0))
    );
    let e = io::cell_size_metres(&geo(wkt(4326), 1.0 / 3600.0)).unwrap_err();
    assert!(e.contains("geographic") && e.contains("metres"), "{e}");
    // EPSG:2232, NAD83 / Colorado Central (ftUS).
    let e = io::cell_size_metres(&geo(wkt(2232), 32.8083)).unwrap_err();
    assert!(
        e.contains("metres") && e.to_lowercase().contains("foot"),
        "{e}"
    );
    let e = io::cell_size_metres(&geo(String::new(), 10.0)).unwrap_err();
    assert!(e.contains("no coordinate reference system"), "{e}");
}

/// Web Mercator metres are ground metres only on the equator (scale 1/cos(latitude)): a
/// 10 m EPSG:3857 cell at 40 N is 7.66 m on the ground, and its slopes came out too low.
/// Every alias of the pseudo-Mercator CRS is refused; compound CRSs are judged by their
/// horizontal part; World Mercator (EPSG:3395, a different method) and UTM are accepted.
#[test]
fn web_mercator_cell_size_is_not_ground_metres() {
    let geo = |def: &str| GeoTransform {
        x_origin: -11_700_000.0,
        y_origin: 4_860_000.0,
        x_res: 10.0,
        y_res: 10.0,
        crs_wkt: SpatialRef::from_definition(def).unwrap().to_wkt().unwrap(),
    };
    for def in [
        "EPSG:3857",
        "EPSG:900913",
        "ESRI:102100",
        "ESRI:102113",
        "EPSG:3857+5703",
        "+proj=merc +a=6378137 +b=6378137 +lat_ts=0 +lon_0=0 +x_0=0 +y_0=0 +k=1 +units=m \
         +nadgrids=@null +wktext +no_defs",
    ] {
        let e = io::cell_size_metres(&geo(def)).unwrap_err();
        assert!(
            e.contains("Web Mercator") && e.contains("metres"),
            "{def}: {e}"
        );
    }
    for def in [
        "EPSG:3395",
        "EPSG:26913",
        "EPSG:26913+5703",
        "EPSG:6342+5703",
    ] {
        assert_eq!(io::cell_size_metres(&geo(def)), Ok((10.0, 10.0)), "{def}");
    }
}

/// A GeoTIFF in EPSG:3857 read back from disk is refused as well.
#[test]
fn web_mercator_geotiff_is_refused() {
    let dir = scratch("webmerc");
    let path = dir.join("dem_3857.tif");
    let path = path.to_str().unwrap();
    write_raw(
        path,
        [-11_700_000.0, 10.0, 0.0, 4_860_000.0, 0.0, -10.0],
        &wkt(3857),
    );
    let (_, geo) = io::read_geotiff(path).unwrap();
    let e = io::cell_size_metres(&geo).unwrap_err();
    assert!(e.contains("Web Mercator"), "{e}");
    std::fs::remove_dir_all(&dir).ok();
}

// --- F-C-439: the source CRS is read in east, north order --------------------------------

/// Latitude and longitude [degrees] of the centre of cell (0, 0) for a GeoTransform with
/// 100 m cells centred on (x, y) in CRS `epsg` (x easting, y northing, as GDAL
/// geotransforms are).
fn centre_latlon(epsg: u32, x: f64, y: f64) -> (f64, f64) {
    let geo = GeoTransform {
        x_origin: x - 50.0,
        y_origin: y + 50.0,
        x_res: 100.0,
        y_res: 100.0,
        crs_wkt: wkt(epsg),
    };
    let (lat, lon) = io::compute_latlon_grid(1, 1, &geo).unwrap();
    (
        (lat.get(0, 0) as f64).to_degrees(),
        (lon.get(0, 0) as f64).to_degrees(),
    )
}

/// A projected CRS whose authority axis order is northing, easting (EPSG:3035, 2193 and
/// many national grids) had its easting read as northing: every latitude was wrong.
#[test]
fn projected_crs_with_northing_first_axis_order() {
    // EPSG:3035 (ETRS89-extended / LAEA Europe): the false origin E 4321000, N 3210000 is
    // 52 N, 10 E by definition.
    let (lat, lon) = centre_latlon(3035, 4_321_000.0, 3_210_000.0);
    assert!(
        (lat - 52.0).abs() < 1e-3 && (lon - 10.0).abs() < 1e-3,
        "EPSG:3035 origin: lat {lat:.4} lon {lon:.4} (expected 52, 10)"
    );
    // EPSG:2193 (NZTM2000): the central meridian is 173 E; N 5,400,000 is about 41.5 S.
    let (lat, lon) = centre_latlon(2193, 1_600_000.0, 5_400_000.0);
    assert!(
        (lat + 41.5).abs() < 0.2 && (lon - 173.0).abs() < 1e-3,
        "EPSG:2193: lat {lat:.4} lon {lon:.4} (expected about -41.5, 173)"
    );
}

/// Control: an easting-first CRS (UTM 13N) gives the same answer before and after.
#[test]
fn utm_latitudes_are_unchanged() {
    let (lat, lon) = centre_latlon(32613, 500_000.0, 3_964_000.0);
    assert!(
        (lat - 35.8201).abs() < 1e-3 && (lon + 105.0).abs() < 1e-3,
        "UTM 13N: lat {lat:.4} lon {lon:.4}"
    );
}
