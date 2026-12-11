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

/// The cell size in metres, `(east-west, north-south)`, for slope and horizons.
///
/// [`read_geotiff`] reports the cell size in the units of the raster's CRS, but Horn's
/// gradient ([`crate::terrain::slope_aspect`]) and the horizon march divide elevation
/// differences in metres by the cell size, so it must be in metres too (Horn 1981 p. 18:
/// the grid interval in the units of the elevations). Accepted: a projected CRS whose linear
/// unit is the metre. A geographic CRS (cell size in degrees), a projected CRS in another
/// unit (e.g. US survey feet) and a raster without a CRS are errors that say to reproject
/// the DEM; rsun does not convert them.
///
/// Web Mercator (EPSG:3857 and its aliases 900913, 3785, ESRI:102100 and 102113: the
/// "Popular Visualisation Pseudo Mercator" method) is refused too: its metres are ground
/// metres only on the equator and grow as 1/cos(latitude), so a 10 m cell at 40 N is 7.66 m
/// on the ground and slopes and horizon angles come out too low. rsun otherwise takes the
/// CRS's metres as ground metres; for any projection the scale factor at the DEM should be
/// close to 1 (UTM and State Plane are within 0.1 %).
#[cfg(feature = "io")]
pub fn cell_size_metres(geo: &GeoTransform) -> Result<(f64, f64), String> {
    use gdal::spatial_ref::SpatialRef;
    const REPROJECT: &str = "reproject the DEM to a projected CRS in metres first (e.g. \
                             gdalwarp -t_srs EPSG:<UTM zone>)";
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
    Ok((geo.x_res, geo.y_res))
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
    use gdal::spatial_ref::{CoordTransform, SpatialRef};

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
        // Any other CRS: reproject the pixel centres to WGS84 with GDAL.
        let mut wgs84 =
            SpatialRef::from_epsg(4326).map_err(|e| format!("Failed to create WGS84 SRS: {e}"))?;

        // GDAL >= 3.0 uses each CRS's authority axis order by default: (lat, lon) for
        // EPSG:4326, and (northing, easting) for projected CRSs such as EPSG:3035 or 2193.
        // The pixel centres are (x = easting, y = northing), as in every GDAL geotransform,
        // and the output is wanted as (lon, lat): both ends use the traditional GIS order.
        let mut src_srs = src_srs;
        src_srs
            .set_axis_mapping_strategy(gdal::spatial_ref::AxisMappingStrategy::TraditionalGisOrder);
        wgs84
            .set_axis_mapping_strategy(gdal::spatial_ref::AxisMappingStrategy::TraditionalGisOrder);

        let transform = CoordTransform::new(&src_srs, &wgs84)
            .map_err(|e| format!("Failed to create coordinate transform: {e}"))?;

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
