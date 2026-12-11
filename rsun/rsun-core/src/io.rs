// SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
//
// SPDX-License-Identifier: GPL-2.0-or-later

//! GeoTIFF I/O and coordinate transformation utilities.

#[cfg(feature = "io")]
use gdal::Dataset;

use crate::types::{GeoTransform, Grid};

/// Read band 1 of a GeoTIFF into a [`Grid`] with its georeferencing.
///
/// Only north-up rasters are accepted: a positive x pixel size, a negative y pixel size and
/// no rotation terms (GDAL geotransform `[x0, dx, 0, y0, 0, -dy]`). [`GeoTransform`] stores
/// the origin and the two sizes only, so a south-up or rotated raster read into it would
/// get mirrored or wrong coordinates; such a raster is an error (warp it first, e.g. with
/// `gdalwarp`).
#[cfg(feature = "io")]
pub fn read_geotiff(path: &str) -> Result<(Grid, GeoTransform), String> {
    let dataset = Dataset::open(path).map_err(|e| format!("Failed to open {path}: {e}"))?;
    let transform = dataset
        .geo_transform()
        .map_err(|e| format!("No geotransform: {e}"))?;
    check_north_up(path, &transform)?;
    let band = dataset
        .rasterband(1)
        .map_err(|e| format!("No raster band: {e}"))?;
    let (cols, rows) = dataset.raster_size();
    let nodata = band.no_data_value().unwrap_or(f64::NAN) as f32;

    let buf = band
        .read_as::<f32>((0, 0), (cols, rows), (cols, rows), None)
        .map_err(|e| format!("Failed to read raster data: {e}"))?;

    let mut grid = Grid::new(rows, cols, nodata);
    grid.data = buf.data().to_vec();

    let crs_wkt = dataset.projection();

    let geo = GeoTransform {
        x_origin: transform[0],
        y_origin: transform[3],
        x_res: transform[1],
        y_res: -transform[5],
        crs_wkt,
    };

    Ok((grid, geo))
}

/// `Err` unless the GDAL geotransform `t` is north-up and unrotated (see [`read_geotiff`]).
#[cfg(feature = "io")]
fn check_north_up(path: &str, t: &[f64; 6]) -> Result<(), String> {
    if t[2] != 0.0 || t[4] != 0.0 {
        return Err(format!(
            "{path}: the geotransform is rotated or sheared (rotation terms {} and {}); rsun \
             reads north-up rasters only (warp the raster first, e.g. with gdalwarp)",
            t[2], t[4]
        ));
    }
    if !(t[1].is_finite() && t[1] > 0.0 && t[5].is_finite() && t[5] < 0.0) {
        return Err(format!(
            "{path}: the pixel size ({}, {}) is not that of a north-up raster (positive x \
             size, negative y size); rsun reads north-up rasters only (warp the raster \
             first, e.g. with gdalwarp)",
            t[1], t[5]
        ));
    }
    Ok(())
}

/// Write a Grid to a GeoTIFF file.
#[cfg(feature = "io")]
pub fn write_geotiff(
    path: &str,
    grid: &Grid,
    geo: &GeoTransform,
    source_path: Option<&str>,
) -> Result<(), String> {
    write_geotiff_with_metadata(path, grid, geo, source_path, &[])
}

/// [`write_geotiff`], plus GDAL metadata items (default domain) on the dataset, e.g. the
/// backend that computed the raster.
#[cfg(feature = "io")]
pub fn write_geotiff_with_metadata(
    path: &str,
    grid: &Grid,
    geo: &GeoTransform,
    source_path: Option<&str>,
    metadata: &[(&str, &str)],
) -> Result<(), String> {
    use gdal::DriverManager;
    use gdal::Metadata;

    let driver = DriverManager::get_driver_by_name("GTiff")
        .map_err(|e| format!("GTiff driver not found: {e}"))?;

    let options = gdal::raster::RasterCreationOptions::from_iter([
        "COMPRESS=LZW",
        "PREDICTOR=3", // float predictor for better LZW compression
        "TILED=YES",
    ]);

    let mut dataset = driver
        .create_with_band_type_with_options::<f32, &str>(path, grid.cols, grid.rows, 1, &options)
        .map_err(|e| format!("Failed to create output: {e}"))?;

    let transform = [geo.x_origin, geo.x_res, 0.0, geo.y_origin, 0.0, -geo.y_res];
    dataset
        .set_geo_transform(&transform)
        .map_err(|e| format!("Failed to set geotransform: {e}"))?;

    // The CRS: the source raster's, then the geotransform's WKT (which wins when both are
    // set). A CRS that cannot be read, parsed or set is an error, not a file without a CRS
    // (GDAL's SetProjection accepts an unparsable string and writes no CRS).
    if let Some(src_path) = source_path {
        let src_ds = Dataset::open(src_path)
            .map_err(|e| format!("Failed to open {src_path} for its CRS: {e}"))?;
        let proj = src_ds.projection();
        if !proj.is_empty() {
            set_crs(&mut dataset, &proj, path)?;
        }
    }

    if !geo.crs_wkt.is_empty() {
        set_crs(&mut dataset, &geo.crs_wkt, path)?;
    }

    for (key, value) in metadata {
        dataset
            .set_metadata_item(key, value, "")
            .map_err(|e| format!("Failed to set metadata {key}: {e}"))?;
    }

    {
        let mut band = dataset
            .rasterband(1)
            .map_err(|e| format!("Failed to get band: {e}"))?;
        band.set_no_data_value(Some(grid.nodata as f64))
            .map_err(|e| format!("Failed to set nodata: {e}"))?;

        let mut buf = gdal::raster::Buffer::new((grid.cols, grid.rows), grid.data.clone());
        band.write((0, 0), (grid.cols, grid.rows), &mut buf)
            .map_err(|e| format!("Failed to write data: {e}"))?;
    }

    // Closing writes the remaining compressed tiles; a failure there (e.g. a full disk)
    // must not be reported as success.
    dataset
        .close()
        .map_err(|e| format!("Failed to finish writing {path}: {e}"))
}

/// The cell size in metres, `(east-west, north-south)`, for slope and horizons, of a
/// `rows` x `cols` raster with georeferencing `geo`.
///
/// [`read_geotiff`] reports the cell size in the units of the raster's CRS, but Horn's
/// gradient ([`crate::terrain::slope_aspect`]) and the horizon march divide elevation
/// differences in metres by the cell size, so it must be in ground metres too (Horn 1981
/// p. 18: the grid interval in the units of the elevations). Accepted: a projected CRS whose
/// linear unit is the metre and whose point scale factor is within [`MAX_SCALE_ERROR`] of 1
/// at the DEM. A geographic CRS (cell size in degrees), a projected CRS in another unit
/// (e.g. US survey feet) and a raster without a CRS are errors that say to reproject the
/// DEM; rsun does not convert them.
///
/// Web Mercator (EPSG:3857 and its aliases 900913, 3785, ESRI:102100 and 102113: the
/// "Popular Visualisation Pseudo Mercator" method) is refused by name: its metres are ground
/// metres only on the equator and grow as 1/cos(latitude), so a 10 m cell at 40 N is 7.66 m
/// on the ground and slopes and horizon angles come out too low. Any other projection is
/// judged by its point scale factor (F-C-559): the ground length of one cell east and one
/// cell north, from the cell centre transformed to WGS84 and measured on the WGS84
/// ellipsoid, at the DEM's centre cell and its four corner cells. Ellipsoidal and spherical
/// Mercator (EPSG:3395, ESRI:54004, `+proj=merc`) and Plate Carree (`+proj=eqc`) away from
/// the equator, and UTM far outside its zone, are refused this way; UTM in its zone (within
/// 0.1 %), State Plane, national conformal grids and LAEA near its centre pass. Equal-area
/// conic grids are anisotropic: CONUS Albers (EPSG:5070) is within 1 % between about 26 N
/// and 48 N (0.97 % at 37.5 N) and is refused near 25 N and 49 N (1.2 %).
#[cfg(feature = "io")]
pub fn cell_size_metres(
    geo: &GeoTransform,
    rows: usize,
    cols: usize,
) -> Result<(f64, f64), String> {
    use gdal::spatial_ref::SpatialRef;
    if geo.crs_wkt.trim().is_empty() {
        return Err(format!(
            "the raster has no coordinate reference system, so the unit of its cell size \
             is unknown; slope and horizons need the cell size in metres: {REPROJECT}"
        ));
    }
    let srs = SpatialRef::from_wkt(&geo.crs_wkt)
        .map_err(|e| format!("Failed to parse the raster's CRS: {e}"))?;
    if srs.is_geographic() {
        return Err(format!(
            "the raster has a geographic CRS: its cell size ({} x {}) is in degrees, but \
             slope and horizons need it in metres: {REPROJECT}",
            geo.x_res, geo.y_res
        ));
    }
    if !srs.is_projected() {
        return Err(format!(
            "the raster's CRS is neither projected nor geographic, so the unit of its cell \
             size is unknown; slope and horizons need the cell size in metres: {REPROJECT}"
        ));
    }
    let metres_per_unit = srs.linear_units();
    if is_pseudo_mercator(&srs) {
        return Err(format!(
            "the raster's CRS is Web Mercator (pseudo-Mercator, e.g. EPSG:3857): its metres \
             are ground metres only on the equator and grow as 1/cos(latitude), but slope and \
             horizons need the cell size in ground metres: {REPROJECT}"
        ));
    }
    if metres_per_unit != 1.0 {
        let unit = srs
            .linear_units_name()
            .unwrap_or_else(|| "unnamed".to_string());
        return Err(format!(
            "the raster's projected CRS has the linear unit '{unit}' ({metres_per_unit} m), \
             but slope and horizons need the cell size in metres (and rsun reads elevations \
             as metres): {REPROJECT}"
        ));
    }
    check_vertical_unit(&srs)?;
    check_scale_factor(srs, geo, rows, cols)?;
    Ok((geo.x_res, geo.y_res))
}

/// `Err` when band 1 of the raster at `path` declares a length unit other than the metre
/// (F-C-563): rsun reads elevations as metres.
///
/// GDAL reports the vertical unit of a GeoTIFF 1.0 file with vertical GeoKeys (e.g.
/// VerticalCSTypeGeoKey 6360, NAVD88 height (ftUS)) as the band's unit type ("US survey
/// foot") and leaves the vertical part out of its CRS, so [`cell_size_metres`] cannot see
/// it there. Refused: feet in any spelling and scaled metres (cm, mm, dm, km); accepted:
/// no unit, "m", "metre(s)", "meter(s)", and any other text (a unit rsun cannot interpret
/// is not guessed).
#[cfg(feature = "io")]
pub fn check_elevation_unit(path: &str) -> Result<(), String> {
    let dataset = Dataset::open(path).map_err(|e| format!("Failed to open {path}: {e}"))?;
    let unit = dataset
        .rasterband(1)
        .map_err(|e| format!("No raster band: {e}"))?
        .unit();
    let u = unit.trim().to_lowercase();
    let feet = u.contains("foot")
        || u.contains("feet")
        || matches!(
            u.as_str(),
            "ft" | "us-ft" | "us_ft" | "ftus" | "ft-us" | "us ft" | "'"
        );
    let scaled = matches!(
        u.as_str(),
        "cm" | "mm"
            | "dm"
            | "km"
            | "centimetre"
            | "centimetres"
            | "centimeter"
            | "centimeters"
            | "millimetre"
            | "millimetres"
            | "millimeter"
            | "millimeters"
            | "decimetre"
            | "decimetres"
            | "decimeter"
            | "decimeters"
            | "kilometre"
            | "kilometres"
            | "kilometer"
            | "kilometers"
    );
    if feet || scaled {
        return Err(format!(
            "{path}: the elevations are in '{unit}' (band unit type), but rsun reads \
             elevations as metres (slope and horizons would be wrong by that factor): \
             convert the elevations to metres first"
        ));
    }
    Ok(())
}

/// `Err` when `srs` has a vertical axis (the "up" or "down" axis of a compound CRS's
/// vertical part, or of a 3D CRS) in a unit other than the metre (F-C-563).
///
/// rsun reads elevations as metres. A DEM whose CRS says its heights are in US survey feet
/// (e.g. EPSG:26913+6360, NAD83 / UTM 13N + NAVD88 height (ftUS), or a PROJ string with
/// `+vunits=us-ft`) used to be accepted with its feet read as metres, so slopes and horizon
/// tangents came out 3.28 times too steep. The axes are read from the CRS's PROJJSON. A
/// DEM in feet whose CRS has no vertical part cannot be detected here.
#[cfg(feature = "io")]
fn check_vertical_unit(srs: &gdal::spatial_ref::SpatialRef) -> Result<(), String> {
    let json = srs
        .to_projjson()
        .map_err(|e| format!("Failed to read the raster's CRS as PROJJSON: {e}"))?;
    let root = projjson::parse(&json)
        .map_err(|e| format!("Failed to parse the raster's CRS as PROJJSON: {e}"))?;
    let mut axes = Vec::new();
    projjson::vertical_axis_units(&root, &mut axes);
    for (name, factor) in axes {
        if factor != Some(1.0) {
            let factor = factor.map_or("unknown".to_string(), |f| format!("{f} m"));
            return Err(format!(
                "the raster's CRS has a vertical axis in '{name}' ({factor}), but rsun reads \
                 elevations as metres (slope and horizons would be wrong by that factor): \
                 convert the elevations to metres and assign a vertical CRS in metres (or \
                 none) first"
            ));
        }
    }
    Ok(())
}

/// The largest accepted difference of the point scale factor from 1 in
/// [`cell_size_metres`] (1 %: a slope of 30 degrees is then off by at most 0.25 degrees).
#[cfg(feature = "io")]
pub const MAX_SCALE_ERROR: f64 = 0.01;

#[cfg(feature = "io")]
const REPROJECT: &str = "reproject the DEM to a projected CRS in metres first (e.g. \
                         gdalwarp -t_srs EPSG:<UTM zone>)";

/// A transformation from `src` to WGS84 longitude and latitude [degrees], both in the
/// traditional GIS (x = easting, y = northing; lon, lat) order.
///
/// GDAL >= 3.0 uses each CRS's authority axis order by default: (lat, lon) for EPSG:4326,
/// and (northing, easting) for projected CRSs such as EPSG:3035 or 2193. The pixel centres
/// are (x = easting, y = northing), as in every GDAL geotransform, and the output is wanted
/// as (lon, lat): both ends use the traditional GIS order.
#[cfg(feature = "io")]
fn to_wgs84(
    mut src: gdal::spatial_ref::SpatialRef,
) -> Result<gdal::spatial_ref::CoordTransform, String> {
    use gdal::spatial_ref::{AxisMappingStrategy, CoordTransform, SpatialRef};
    let mut wgs84 =
        SpatialRef::from_epsg(4326).map_err(|e| format!("Failed to create WGS84 SRS: {e}"))?;
    src.set_axis_mapping_strategy(AxisMappingStrategy::TraditionalGisOrder);
    wgs84.set_axis_mapping_strategy(AxisMappingStrategy::TraditionalGisOrder);
    CoordTransform::new(&src, &wgs84)
        .map_err(|e| format!("Failed to create coordinate transform: {e}"))
}

/// Length [m] on the WGS84 ellipsoid between two nearby points given as (lon, lat) in
/// degrees: the meridional and prime-vertical radii of curvature at the mean latitude
/// (exact to O((d / R)^2), below 1e-8 relative for cells up to 50 km).
#[cfg(feature = "io")]
fn ground_length(p: (f64, f64), q: (f64, f64)) -> f64 {
    const A: f64 = 6_378_137.0;
    const F: f64 = 1.0 / 298.257_223_563;
    let e2 = F * (2.0 - F);
    let phi = (0.5 * (p.1 + q.1)).to_radians();
    let w = 1.0 - e2 * phi.sin().powi(2);
    let m = A * (1.0 - e2) / w.powf(1.5);
    let n = A / w.sqrt();
    let mut dlon = q.0 - p.0;
    if dlon > 180.0 {
        dlon -= 360.0;
    } else if dlon < -180.0 {
        dlon += 360.0;
    }
    (m * (q.1 - p.1).to_radians()).hypot(n * phi.cos() * dlon.to_radians())
}

/// `Err` unless the point scale factor of `srs` (CRS metres per ground metre, east-west and
/// north-south) is within [`MAX_SCALE_ERROR`] of 1 at the centre cell and the four corner
/// cells of the `rows` x `cols` raster; see [`cell_size_metres`].
#[cfg(feature = "io")]
fn check_scale_factor(
    srs: gdal::spatial_ref::SpatialRef,
    geo: &GeoTransform,
    rows: usize,
    cols: usize,
) -> Result<(), String> {
    if rows == 0 || cols == 0 {
        return Ok(());
    }
    let cells = [
        (rows / 2, cols / 2),
        (0, 0),
        (0, cols - 1),
        (rows - 1, 0),
        (rows - 1, cols - 1),
    ];
    // Per cell: its centre, one cell east of it, one cell north of it.
    let (mut xs, mut ys) = (Vec::new(), Vec::new());
    for &(r, c) in &cells {
        let x = geo.x_origin + (c as f64 + 0.5) * geo.x_res;
        let y = geo.y_origin - (r as f64 + 0.5) * geo.y_res;
        xs.extend([x, x + geo.x_res, x]);
        ys.extend([y, y, y + geo.y_res]);
    }
    to_wgs84(srs)?
        .transform_coords(&mut xs, &mut ys, &mut [])
        .map_err(|e| format!("the raster's CRS cannot be transformed to WGS84 at the DEM: {e}"))?;
    let mut worst: Option<(f64, f64, f64, usize, usize, f64, f64)> = None;
    for (i, &(r, c)) in cells.iter().enumerate() {
        let p = |j: usize| (xs[3 * i + j], ys[3 * i + j]);
        let k_ew = geo.x_res / ground_length(p(0), p(1));
        let k_ns = geo.y_res / ground_length(p(0), p(2));
        let err = (k_ew - 1.0).abs().max((k_ns - 1.0).abs());
        if !err.is_finite() || worst.is_none_or(|w| err > w.0) {
            worst = Some((err, k_ew, k_ns, r, c, p(0).1, p(0).0));
            if !err.is_finite() {
                break;
            }
        }
    }
    let (err, k_ew, k_ns, r, c, lat, lon) = worst.expect("five cells");
    if err.is_finite() && err <= MAX_SCALE_ERROR {
        return Ok(());
    }
    Err(format!(
        "the raster's CRS is not true to scale at the DEM: its point scale factor is {k_ew:.4} \
         east-west and {k_ns:.4} north-south at row {r}, column {c} ({lat:.3}, {lon:.3} \
         degrees), {:.2} % from 1 (at most {} % is accepted), so its metres are not ground \
         metres, but slope and horizons need the cell size in ground metres (Mercator and \
         equirectangular projections away from the equator, or UTM far outside its zone): \
         {REPROJECT}",
        100.0 * err,
        100.0 * MAX_SCALE_ERROR
    ))
}

/// Whether `srs` (or the horizontal part of a compound CRS) uses the "Popular Visualisation
/// Pseudo Mercator" method (EPSG method 1024): EPSG:3857 and its aliases. PROJ names the
/// method in the PROJJSON of all of them; the PROJ string of a CRS built from a proj4
/// definition is checked as well.
#[cfg(feature = "io")]
fn is_pseudo_mercator(srs: &gdal::spatial_ref::SpatialRef) -> bool {
    let by_method = srs
        .to_projjson()
        .map(|j| j.contains("Popular Visualisation Pseudo Mercator"))
        .unwrap_or(false);
    let by_proj4 = srs
        .to_proj4()
        .map(|p| {
            p.contains("+proj=merc")
                && p.contains("+a=6378137 ")
                && p.contains("+b=6378137 ")
                && p.contains("+nadgrids=@null")
        })
        .unwrap_or(false);
    by_method || by_proj4
}

/// The GDAL metadata item `key` (default domain) of the raster at `path`, as
/// [`write_geotiff_with_metadata`] writes it; `None` when the raster has no such item.
#[cfg(feature = "io")]
pub fn read_metadata_item(path: &str, key: &str) -> Result<Option<String>, String> {
    use gdal::Metadata;
    let dataset = Dataset::open(path).map_err(|e| format!("Failed to open {path}: {e}"))?;
    Ok(dataset.metadata_item(key, ""))
}

/// Parse `wkt` and set it as the CRS of `dataset` (written to `path`); `Err` when it cannot
/// be parsed or set, or does not read back.
#[cfg(feature = "io")]
fn set_crs(dataset: &mut Dataset, wkt: &str, path: &str) -> Result<(), String> {
    let srs = gdal::spatial_ref::SpatialRef::from_wkt(wkt)
        .map_err(|e| format!("Failed to parse the CRS for {path}: {e}"))?;
    dataset
        .set_spatial_ref(&srs)
        .map_err(|e| format!("Failed to set the CRS on {path}: {e}"))?;
    if dataset.projection().is_empty() {
        return Err(format!("Failed to set the CRS on {path}: GDAL kept no CRS"));
    }
    Ok(())
}

/// Latitude and longitude [radians] of every cell centre.
///
/// The CRS must be set: a geographic CRS gives the coordinates directly (they must be
/// degrees of latitude in [-90, 90] and longitude in [-360, 360]); any other CRS is
/// transformed to WGS84 with GDAL. A raster without a CRS is an error: its coordinates are
/// in an unknown unit, and reading metres as degrees gives latitudes of millions of degrees.
pub fn compute_latlon_grid(
    rows: usize,
    cols: usize,
    geo: &GeoTransform,
) -> Result<(Grid, Grid), String> {
    use gdal::spatial_ref::SpatialRef;

    if geo.crs_wkt.trim().is_empty() {
        return Err(
            "the raster has no coordinate reference system, so latitudes cannot be derived \
             (assign one, e.g. with gdal_edit.py -a_srs EPSG:<code>)"
                .to_string(),
        );
    }

    let mut lat_grid = Grid::new(rows, cols, f32::NAN);
    let mut lon_grid = Grid::new(rows, cols, f32::NAN);

    let src_srs = SpatialRef::from_wkt(&geo.crs_wkt)
        .map_err(|e| format!("Failed to parse source CRS: {e}"))?;

    if src_srs.is_geographic() {
        // Pixel centres are already lon/lat in degrees.
        let (mut lat_min, mut lat_max) = (f64::INFINITY, f64::NEG_INFINITY);
        let (mut lon_min, mut lon_max) = (f64::INFINITY, f64::NEG_INFINITY);
        for r in 0..rows {
            for c in 0..cols {
                let lon = geo.x_origin + (c as f64 + 0.5) * geo.x_res;
                let lat = geo.y_origin - (r as f64 + 0.5) * geo.y_res;
                lat_min = lat_min.min(lat);
                lat_max = lat_max.max(lat);
                lon_min = lon_min.min(lon);
                lon_max = lon_max.max(lon);
                lat_grid.set(r, c, (lat as f32).to_radians());
                lon_grid.set(r, c, (lon as f32).to_radians());
            }
        }
        if rows * cols > 0
            && !(lat_min >= -90.0 && lat_max <= 90.0 && lon_min >= -360.0 && lon_max <= 360.0)
        {
            return Err(format!(
                "geographic CRS, but the cell centres span latitude {lat_min} to {lat_max} \
                 and longitude {lon_min} to {lon_max}, outside [-90, 90] and [-360, 360] \
                 degrees: the CRS does not match the coordinates"
            ));
        }
    } else {
        // Any other CRS: reproject the pixel centres to WGS84 with GDAL, in the traditional
        // GIS axis order at both ends (see to_wgs84).
        let transform = to_wgs84(src_srs)?;

        let n = rows * cols;
        let mut xs: Vec<f64> = Vec::with_capacity(n);
        let mut ys: Vec<f64> = Vec::with_capacity(n);

        for r in 0..rows {
            for c in 0..cols {
                xs.push(geo.x_origin + (c as f64 + 0.5) * geo.x_res);
                ys.push(geo.y_origin - (r as f64 + 0.5) * geo.y_res);
            }
        }

        transform
            .transform_coords(&mut xs, &mut ys, &mut [])
            .map_err(|e| format!("Coordinate transformation failed: {e}"))?;

        for r in 0..rows {
            for c in 0..cols {
                let idx = r * cols + c;
                let lon_deg = xs[idx];
                let lat_deg = ys[idx];
                lat_grid.set(r, c, (lat_deg as f32).to_radians());
                lon_grid.set(r, c, (lon_deg as f32).to_radians());
            }
        }
    }

    Ok((lat_grid, lon_grid))
}

/// The little of JSON that [`check_vertical_unit`] needs to read the axes of a PROJJSON CRS
/// description (PROJJSON schema v0.7: <https://proj.org/specifications/projjson.html>).
#[cfg(feature = "io")]
mod projjson {
    /// A parsed JSON value.
    #[derive(Debug, PartialEq)]
    pub enum Json {
        Null,
        Bool(bool),
        Num(f64),
        Str(String),
        Arr(Vec<Json>),
        Obj(Vec<(String, Json)>),
    }

    impl Json {
        fn get(&self, key: &str) -> Option<&Json> {
            match self {
                Json::Obj(kv) => kv.iter().find(|(k, _)| k == key).map(|(_, v)| v),
                _ => None,
            }
        }
    }

    /// Parse a complete JSON document.
    pub fn parse(text: &str) -> Result<Json, String> {
        let b = text.as_bytes();
        let mut i = 0;
        let v = value(b, &mut i, 0)?;
        skip_ws(b, &mut i);
        if i != b.len() {
            return Err(format!("trailing data at byte {i}"));
        }
        Ok(v)
    }

    fn skip_ws(b: &[u8], i: &mut usize) {
        while *i < b.len() && b[*i].is_ascii_whitespace() {
            *i += 1;
        }
    }

    fn expect(b: &[u8], i: &mut usize, c: u8) -> Result<(), String> {
        skip_ws(b, i);
        if b.get(*i) == Some(&c) {
            *i += 1;
            Ok(())
        } else {
            Err(format!("expected '{}' at byte {i}", c as char))
        }
    }

    fn value(b: &[u8], i: &mut usize, depth: usize) -> Result<Json, String> {
        if depth > 64 {
            return Err("nested too deeply".into());
        }
        skip_ws(b, i);
        match b.get(*i) {
            Some(b'{') => {
                *i += 1;
                let mut kv = Vec::new();
                skip_ws(b, i);
                if b.get(*i) == Some(&b'}') {
                    *i += 1;
                    return Ok(Json::Obj(kv));
                }
                loop {
                    skip_ws(b, i);
                    let k = string(b, i)?;
                    expect(b, i, b':')?;
                    kv.push((k, value(b, i, depth + 1)?));
                    skip_ws(b, i);
                    match b.get(*i) {
                        Some(b',') => *i += 1,
                        Some(b'}') => {
                            *i += 1;
                            return Ok(Json::Obj(kv));
                        }
                        _ => return Err(format!("expected ',' or '}}' at byte {i}")),
                    }
                }
            }
            Some(b'[') => {
                *i += 1;
                let mut items = Vec::new();
                skip_ws(b, i);
                if b.get(*i) == Some(&b']') {
                    *i += 1;
                    return Ok(Json::Arr(items));
                }
                loop {
                    items.push(value(b, i, depth + 1)?);
                    skip_ws(b, i);
                    match b.get(*i) {
                        Some(b',') => *i += 1,
                        Some(b']') => {
                            *i += 1;
                            return Ok(Json::Arr(items));
                        }
                        _ => return Err(format!("expected ',' or ']' at byte {i}")),
                    }
                }
            }
            Some(b'"') => string(b, i).map(Json::Str),
            Some(b't') if b[*i..].starts_with(b"true") => {
                *i += 4;
                Ok(Json::Bool(true))
            }
            Some(b'f') if b[*i..].starts_with(b"false") => {
                *i += 5;
                Ok(Json::Bool(false))
            }
            Some(b'n') if b[*i..].starts_with(b"null") => {
                *i += 4;
                Ok(Json::Null)
            }
            Some(c) if *c == b'-' || c.is_ascii_digit() => {
                let start = *i;
                while *i < b.len()
                    && matches!(b[*i], b'-' | b'+' | b'.' | b'e' | b'E' | b'0'..=b'9')
                {
                    *i += 1;
                }
                let t = std::str::from_utf8(&b[start..*i]).map_err(|e| e.to_string())?;
                t.parse::<f64>()
                    .map(Json::Num)
                    .map_err(|e| format!("number {t:?} at byte {start}: {e}"))
            }
            _ => Err(format!("unexpected input at byte {i}")),
        }
    }

    fn string(b: &[u8], i: &mut usize) -> Result<String, String> {
        if b.get(*i) != Some(&b'"') {
            return Err(format!("expected a string at byte {i}"));
        }
        *i += 1;
        let mut out = Vec::new();
        while let Some(&c) = b.get(*i) {
            *i += 1;
            match c {
                b'"' => return String::from_utf8(out).map_err(|e| e.to_string()),
                b'\\' => {
                    let e = *b.get(*i).ok_or("unterminated escape")?;
                    *i += 1;
                    match e {
                        b'"' | b'\\' | b'/' => out.push(e),
                        b'b' => out.push(8),
                        b'f' => out.push(12),
                        b'n' => out.push(b'\n'),
                        b'r' => out.push(b'\r'),
                        b't' => out.push(b'\t'),
                        b'u' => {
                            let hex = b.get(*i..*i + 4).ok_or("short \\u escape")?;
                            *i += 4;
                            let hex = std::str::from_utf8(hex).map_err(|e| e.to_string())?;
                            let cp = u32::from_str_radix(hex, 16).map_err(|e| e.to_string())?;
                            // Surrogate pairs do not occur in CRS descriptions; keep a
                            // replacement character rather than failing.
                            let ch = char::from_u32(cp).unwrap_or('\u{fffd}');
                            let mut buf = [0u8; 4];
                            out.extend_from_slice(ch.encode_utf8(&mut buf).as_bytes());
                        }
                        _ => return Err(format!("bad escape at byte {i}")),
                    }
                }
                _ => out.push(c),
            }
        }
        Err("unterminated string".into())
    }

    /// Append (unit name, metres per unit) of every vertical ("up" or "down") axis in
    /// `v`, searching the whole tree (compound components, base and source CRSs). A unit
    /// given by name only is the metre when the name is "metre"; any other bare name has no
    /// known factor (`None`).
    pub fn vertical_axis_units(v: &Json, out: &mut Vec<(String, Option<f64>)>) {
        match v {
            Json::Obj(kv) => {
                if let Some(Json::Arr(axes)) = v.get("axis") {
                    for a in axes {
                        let dir = match a.get("direction") {
                            Some(Json::Str(d)) => d.as_str(),
                            _ => "",
                        };
                        if dir != "up" && dir != "down" {
                            continue;
                        }
                        match a.get("unit") {
                            Some(Json::Str(u)) => {
                                let f = (u == "metre").then_some(1.0);
                                out.push((u.clone(), f));
                            }
                            Some(u @ Json::Obj(_)) => {
                                let name = match u.get("name") {
                                    Some(Json::Str(n)) => n.clone(),
                                    _ => "unnamed".to_string(),
                                };
                                let f = match u.get("conversion_factor") {
                                    Some(Json::Num(f)) => Some(*f),
                                    _ => None,
                                };
                                out.push((name, f));
                            }
                            // no unit given: PROJJSON's default for a linear axis is the metre
                            _ => out.push(("metre".to_string(), Some(1.0))),
                        }
                    }
                }
                for (_, child) in kv {
                    vertical_axis_units(child, out);
                }
            }
            Json::Arr(items) => items.iter().for_each(|c| vertical_axis_units(c, out)),
            _ => {}
        }
    }

    #[cfg(test)]
    mod tests {
        use super::*;

        #[test]
        fn parses_json_values() {
            let v = parse(r#" {"a": [1, -2.5e3, true, false, null], "b\u00e9\"": {}} "#).unwrap();
            assert_eq!(
                v,
                Json::Obj(vec![
                    (
                        "a".into(),
                        Json::Arr(vec![
                            Json::Num(1.0),
                            Json::Num(-2500.0),
                            Json::Bool(true),
                            Json::Bool(false),
                            Json::Null
                        ])
                    ),
                    ("b\u{e9}\"".into(), Json::Obj(vec![])),
                ])
            );
            for bad in ["", "{", "[1,]", "{\"a\" 1}", "\"x", "1 2", "tru"] {
                assert!(parse(bad).is_err(), "{bad:?}");
            }
        }

        #[test]
        fn finds_vertical_axes_only() {
            let v = parse(
                r#"{"components": [
                  {"coordinate_system": {"axis": [
                    {"direction": "east", "unit": "metre"},
                    {"direction": "north", "unit": "metre"}]}},
                  {"coordinate_system": {"axis": [
                    {"direction": "up", "unit": {"type": "LinearUnit",
                     "name": "US survey foot", "conversion_factor": 0.304800609601219}}]}}]}"#,
            )
            .unwrap();
            let mut out = Vec::new();
            vertical_axis_units(&v, &mut out);
            assert_eq!(
                out,
                vec![("US survey foot".to_string(), Some(0.304800609601219))]
            );
        }
    }
}
