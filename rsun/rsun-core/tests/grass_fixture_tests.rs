// SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
//
// SPDX-License-Identifier: GPL-2.0-or-later

//! rsun-core against GRASS GIS 8.5.0 on the synthetic fixtures of `tests/fixtures/grass/`
//! (`grass_outputs.json`, written by `run_grass_fixtures.sh` in the workflow image).
//!
//! The fixtures are rebuilt here bit for bit from the generator's recipe
//! (`tests/fixtures/grass/make_fixtures.py`) and checked against the SHA-256 of their float32
//! cells recorded in the JSON, so rsun sees exactly the DEMs GRASS saw:
//!
//! * `plane_{N,E,S,W}`: 200 x 200 cells of 10 m, a 30-degree plane facing N, E, S or W;
//!   GRASS recorded r.slope.aspect slope and aspect at the centre cell and r.sun mode 1
//!   (`incidout`, `beam_rad`, `glob_rad`) there for days 80, 172, 355 at 09, 12 and 15 h
//!   solar time (Linke 1.9, albedo 0.2);
//! * `wall_{N,E,S,W}`: a plain at 1000 m with a 150 m wall, 3 cells thick, on one side;
//!   GRASS recorded the noon beam irradiance at five probes (centre and 6 cells inside each
//!   wall's inner face), shadowing on.
//!
//! A swapped or mirrored direction convention shows up here as a categorical flip (the
//! wrong plane lit, the wrong probe shaded), not as a tolerance question.
//!
//! `grass_fixture_report` prints every comparison without asserting (run with
//! `--nocapture`); the other tests assert.

mod common;

use common::json::{parse, J};
use rsun_core::horizon::pixel_horizons;
use rsun_core::types::{Grid, SolarParams};
use rsun_core::{irradiance_at, solar, terrain, Cell, Instant};
use std::f64::consts::PI;

const ROWS: usize = 200;
const COLS: usize = 200;
const RES: f64 = 10.0;

fn fixture() -> J {
    parse(std::path::Path::new(&common::data::tracked(
        "tests/fixtures/grass/grass_outputs.json",
    )))
}

fn meta_num(j: &J, k: &str) -> f64 {
    j.get("fixtures")
        .and_then(|f| f.get(k))
        .unwrap_or_else(|| panic!("fixtures.{k}"))
        .num()
}

/// The fixture DEM `name`, built as `make_fixtures.py` builds it (float64 arithmetic in the
/// same order, then rounded to float32).
fn build_dem(j: &J, name: &str) -> Grid {
    let x0 = meta_num(j, "west");
    let y_top = meta_num(j, "north");
    let t = meta_num(j, "slope_deg").to_radians().tan();
    let z_centre = meta_num(j, "z_plane_centre");
    let z_plain = meta_num(j, "z_plain");
    let wall_h = meta_num(j, "wall_height");
    let wall_cells = meta_num(j, "wall_cells") as usize;
    let xc = |c: usize| x0 + (c as f64 + 0.5) * RES;
    let yc = |r: usize| y_top - (r as f64 + 0.5) * RES;
    let (xo, yo) = (xc(100), yc(100));
    let mut g = Grid::new(ROWS, COLS, -9999.0);
    for r in 0..ROWS {
        for c in 0..COLS {
            let (x, y) = (xc(c), yc(r));
            let z = match name {
                "plane_N" => z_centre - t * (y - yo),
                "plane_S" => z_centre + t * (y - yo),
                "plane_E" => z_centre - t * (x - xo),
                "plane_W" => z_centre + t * (x - xo),
                "wall_N" => z_plain + if r < wall_cells { wall_h } else { 0.0 },
                "wall_S" => z_plain + if r >= ROWS - wall_cells { wall_h } else { 0.0 },
                "wall_W" => z_plain + if c < wall_cells { wall_h } else { 0.0 },
                "wall_E" => z_plain + if c >= COLS - wall_cells { wall_h } else { 0.0 },
                other => panic!("unknown fixture {other}"),
            };
            g.set(r, c, z as f32);
        }
    }
    g
}

fn names(j: &J, key: &str) -> Vec<String> {
    j.get("fixtures")
        .unwrap()
        .get(key)
        .unwrap()
        .arr()
        .iter()
        .map(|v| v.s().to_string())
        .collect()
}

fn opt_num(v: Option<&J>) -> Option<f64> {
    match v {
        Some(J::Num(x)) => Some(*x),
        _ => None,
    }
}

fn params(j: &J) -> SolarParams {
    let p = j.get("params").unwrap();
    SolarParams {
        day: 1,
        step: 0.5,
        linke: p.get("linke_value").unwrap().num(),
        albedo: p.get("albedo_value").unwrap().num(),
        solar_constant: 1367.0,
    }
}

/// GRASS r.slope.aspect aspect (degrees counter-clockwise from East, 360 = East) as a compass
/// angle (degrees clockwise from North).
fn grass_aspect_to_compass(a: f64) -> f64 {
    (90.0 - a).rem_euclid(360.0)
}

/// Smallest absolute difference of two angles in degrees.
fn angle_diff_deg(a: f64, b: f64) -> f64 {
    let d = (a - b).rem_euclid(360.0);
    d.min(360.0 - d)
}

/// One r.sun mode-1 record at a plane's centre.
struct ModeOne {
    key: String,
    day: u16,
    hour: f64,
    grass_incid_deg: Option<f64>,
    grass_beam: f64,
    grass_glob: f64,
    rsun: Instant,
}

impl ModeOne {
    /// rsun's incidence angle as GRASS writes `incidout`: the angle between the sun and the
    /// surface plane in degrees, or None when the surface faces away from the sun.
    fn rsun_incid_deg(&self) -> Option<f64> {
        (self.rsun.altitude > 0.0 && self.rsun.cos_incidence > 0.0)
            .then(|| self.rsun.cos_incidence.asin().to_degrees())
    }
}

/// rsun's centre-cell slope (rad), aspect (deg) and the mode-1 records of plane `name`.
fn plane_records(j: &J, name: &str) -> (f64, f64, Vec<ModeOne>) {
    let dem = build_dem(j, name);
    let (slope, aspect) = terrain::slope_aspect(&dem, RES, RES);
    let cell = Cell {
        elevation: dem.get(100, 100) as f64,
        slope: slope.get(100, 100) as f64,
        aspect_deg: aspect.get(100, 100) as f64,
        latitude: meta_num(j, "centre_lat_deg").to_radians(),
    };
    let p = params(j);
    let grass = j.get("planes").unwrap().get(name).unwrap();
    let mut out = Vec::new();
    for (key, rec) in grass.get("mode1").unwrap().obj() {
        // keys "d172_t0900"
        let (d, t) = key[1..].split_once("_t").unwrap();
        let day: u16 = d.parse().unwrap();
        let hour = t.parse::<f64>().unwrap() / 100.0;
        let decl = solar::declination(day);
        let g0 = solar::corrected_solar_constant(day, p.solar_constant);
        let rsun = irradiance_at(
            &cell,
            decl,
            g0,
            solar::hour_to_time_angle(hour),
            None,
            &SolarParams { day, ..p },
        );
        out.push(ModeOne {
            key: key.clone(),
            day,
            hour,
            grass_incid_deg: opt_num(rec.get("incid_deg")),
            grass_beam: rec.get("beam_Wm2").unwrap().num(),
            grass_glob: rec.get("glob_Wm2").unwrap().num(),
            rsun,
        });
    }
    (cell.slope, cell.aspect_deg, out)
}

/// Number of horizon directions used for the wall probes: at noon the sun is due south,
/// which is direction 18 of 36 exactly, so no angular interpolation enters the decision.
const WALL_DIRECTIONS: usize = 36;

/// One wall probe at solar noon.
struct WallProbe {
    wall: String,
    day: u16,
    probe: String,
    grass_beam: f64,
    rsun: Instant,
}

fn wall_records(j: &J, name: &str) -> Vec<WallProbe> {
    let dem = build_dem(j, name);
    let (slope, aspect) = terrain::slope_aspect(&dem, RES, RES);
    let azimuths: Vec<f64> = (0..WALL_DIRECTIONS)
        .map(|d| 2.0 * PI * d as f64 / WALL_DIRECTIONS as f64)
        .collect();
    let probes = j.get("fixtures").unwrap().get("probes").unwrap();
    let lat0 = meta_num(j, "centre_lat_deg").to_radians();
    let p = params(j);
    let mut out = Vec::new();
    let grass = j
        .get("walls")
        .unwrap()
        .get(name)
        .unwrap()
        .get("noon_beam_Wm2")
        .unwrap();
    for (dkey, by_probe) in grass.obj() {
        let day: u16 = dkey[1..].parse().unwrap();
        let decl = solar::declination(day);
        let g0 = solar::corrected_solar_constant(day, p.solar_constant);
        for (probe, beam) in by_probe.obj() {
            let pr = probes.get(probe).unwrap();
            let (r, c) = (
                pr.get("row").unwrap().num() as usize,
                pr.get("col").unwrap().num() as usize,
            );
            let horizon = pixel_horizons(&dem, r, c, RES, RES, &azimuths);
            let cell = Cell {
                elevation: dem.get(r, c) as f64,
                slope: slope.get(r, c) as f64,
                aspect_deg: aspect.get(r, c) as f64,
                // The probes lie on the centre row or column, at most 910 m from the centre;
                // the centre latitude is used for all of them (GRASS uses each cell's own:
                // the noon altitude then differs by < 0.01 deg, far from any decision).
                latitude: lat0,
            };
            let rsun = irradiance_at(
                &cell,
                decl,
                g0,
                0.0,
                Some(&horizon),
                &SolarParams { day, ..p },
            );
            out.push(WallProbe {
                wall: name.to_string(),
                day,
                probe: probe.clone(),
                grass_beam: beam.num(),
                rsun,
            });
        }
    }
    out
}

#[test]
fn grass_fixture_dems_match_their_recorded_digests() {
    let j = fixture();
    let digests = j.get("fixtures").unwrap().get("float32_sha256").unwrap();
    let mut n = 0;
    for name in names(&j, "planes").iter().chain(names(&j, "walls").iter()) {
        let dem = build_dem(&j, name);
        let bytes: Vec<u8> = dem.data.iter().flat_map(|v| v.to_le_bytes()).collect();
        assert_eq!(
            common::sha256::hex(&bytes),
            digests.get(name).unwrap().s(),
            "{name}: rebuilt DEM differs from the one GRASS read"
        );
        n += 1;
    }
    assert_eq!(n, 8);
}

#[test]
fn grass_fixture_report() {
    let j = fixture();
    let mut n_flip = 0;
    let mut n_inc = 0;
    let (mut max_inc, mut max_beam, mut max_glob) = (0.0_f64, 0.0_f64, 0.0_f64);
    println!("grass fixture report: GRASS {}", {
        let v = j.get("g_version_rge").unwrap().arr();
        v[0].s().to_string()
    });
    for name in names(&j, "planes") {
        let (slope, aspect, recs) = plane_records(&j, &name);
        let g = j.get("planes").unwrap().get(&name).unwrap();
        let g_aspect = grass_aspect_to_compass(g.get("aspect_deg_grass").unwrap().num());
        println!(
            "{name}: slope rsun {:.5} GRASS {:.5} deg; aspect (compass) rsun {:.4} GRASS {:.4} \
             deg (diff {:.4})",
            slope.to_degrees(),
            g.get("slope_deg").unwrap().num(),
            aspect,
            g_aspect,
            angle_diff_deg(aspect, g_aspect)
        );
        for m in &recs {
            let ri = m.rsun_incid_deg();
            let flip = ri.is_some() != m.grass_incid_deg.is_some();
            n_flip += flip as usize;
            if let (Some(a), Some(b)) = (ri, m.grass_incid_deg) {
                n_inc += 1;
                max_inc = max_inc.max((a - b).abs());
            }
            max_beam = max_beam.max((m.rsun.beam - m.grass_beam).abs());
            max_glob = max_glob.max((m.rsun.global() - m.grass_glob).abs());
            println!(
                "  {} d{} {:05.2}h incid rsun {:>9} GRASS {:>9}  beam rsun {:8.3} GRASS {:8.3}  \
                 glob rsun {:8.3} GRASS {:8.3}{}",
                m.key,
                m.day,
                m.hour,
                ri.map_or("-".into(), |v| format!("{v:.4}")),
                m.grass_incid_deg.map_or("-".into(), |v| format!("{v:.4}")),
                m.rsun.beam,
                m.grass_beam,
                m.rsun.global(),
                m.grass_glob,
                if flip { "  << lit/unlit differs" } else { "" }
            );
        }
    }
    println!(
        "planes: {n_flip} lit/unlit flips of 36; {n_inc} incidence angles compared, max |diff| \
         {max_inc:.5} deg; max |beam diff| {max_beam:.4} W m-2; max |glob diff| {max_glob:.4} \
         W m-2"
    );
    let mut n_dec = 0;
    let mut n_wrong = 0;
    for name in names(&j, "walls") {
        for w in wall_records(&j, &name) {
            n_dec += 1;
            let grass_shaded = w.grass_beam == 0.0;
            let rsun_shaded = w.rsun.beam == 0.0;
            if grass_shaded != rsun_shaded {
                n_wrong += 1;
            }
            if grass_shaded || rsun_shaded {
                println!(
                    "  {} d{} {:6}: GRASS beam {:8.3} rsun beam {:8.3} (shadowed {}){}",
                    w.wall,
                    w.day,
                    w.probe,
                    w.grass_beam,
                    w.rsun.beam,
                    w.rsun.shadowed,
                    if grass_shaded != rsun_shaded {
                        "  << shadow decision differs"
                    } else {
                        ""
                    }
                );
            }
        }
    }
    println!("walls: {n_wrong} of {n_dec} noon shadow decisions differ from GRASS");
}

/// Slope and compass aspect at each plane's centre against r.slope.aspect (SDR-021 A,
/// `terrain.aspect_compass`). Tolerance: GRASS stores both as FCELL degrees (relative
/// rounding 6e-8, i.e. 2e-5 deg at 360) and rsun stores f32 degrees too; the f32 DEM values
/// near 1500 m carry 1.2e-4 m of rounding, which moves a Horn gradient of tan 30 deg by
/// < 1e-5 relative (< 5e-4 deg). Bound: 1e-3 deg.
#[test]
fn grass_plane_slope_and_aspect_match_r_slope_aspect() {
    let j = fixture();
    let mut failures = Vec::new();
    for name in names(&j, "planes") {
        let (slope, aspect, _) = plane_records(&j, &name);
        let g = j.get("planes").unwrap().get(&name).unwrap();
        let g_slope = g.get("slope_deg").unwrap().num();
        let g_aspect = grass_aspect_to_compass(g.get("aspect_deg_grass").unwrap().num());
        let (ds, da) = (
            (slope.to_degrees() - g_slope).abs(),
            angle_diff_deg(aspect, g_aspect),
        );
        if ds > 1e-3 || da > 1e-3 {
            failures.push(format!(
                "{name}: slope rsun {:.5} GRASS {g_slope:.5}; aspect rsun {aspect:.4} GRASS \
                 {g_aspect:.4} (compass deg)",
                slope.to_degrees()
            ));
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

/// r.sun mode 1 at each plane's centre: lit/unlit decision, incidence angle (`incidout`),
/// beam and global irradiance (SDR-021 A: compass aspect, compass solar azimuth,
/// dot-product incidence). Bounds, from the stated causes: the GRASS values are FCELL
/// printed by r.what to 7 significant digits (<= 5e-4 W m-2 and 5e-6 deg of rounding);
/// slope and aspect enter both programs as f32 degrees (<= 2e-5 deg, which moves a beam of
/// ~1100 W m-2 by < 5e-4 W m-2). Bounds: 5e-4 deg for the incidence angle and 0.005 W m-2
/// for beam and global irradiance.
#[test]
fn grass_plane_mode1_incidence_beam_global_match_r_sun() {
    let j = fixture();
    let mut failures = Vec::new();
    let mut n = 0;
    for name in names(&j, "planes") {
        let (_, _, recs) = plane_records(&j, &name);
        for m in recs {
            n += 1;
            let ri = m.rsun_incid_deg();
            let bad_incid = match (ri, m.grass_incid_deg) {
                (Some(a), Some(b)) => (a - b).abs() > 5e-4,
                (None, None) => false,
                _ => true,
            };
            let bad_beam = (m.rsun.beam - m.grass_beam).abs() > 0.005;
            let bad_glob = (m.rsun.global() - m.grass_glob).abs() > 0.005;
            if bad_incid || bad_beam || bad_glob {
                failures.push(format!(
                    "{name} {}: incid rsun {ri:?} GRASS {:?}; beam rsun {:.4} GRASS {:.4}; glob \
                     rsun {:.4} GRASS {:.4}",
                    m.key,
                    m.grass_incid_deg,
                    m.rsun.beam,
                    m.grass_beam,
                    m.rsun.global(),
                    m.grass_glob
                ));
            }
        }
    }
    assert_eq!(n, 36);
    assert!(failures.is_empty(), "\n{}", failures.join("\n"));
}

/// The 60 noon shadow decisions at the wall probes (GRASS beam 0 <=> shaded), and the beam at
/// the lit probes of the centre row (same latitude as the centre, bound as above), with the
/// horizon looked up at the compass solar azimuth (SDR-021 A). Physical expectation, asserted
/// independently: at 32.5 N the noon sun is due south, so only a wall on the south side can
/// shade a probe, and only when the sun is lower than the wall (days 80 and 355, not 172).
#[test]
fn grass_wall_noon_shadows_match_r_sun() {
    let j = fixture();
    let mut failures = Vec::new();
    let mut n = 0;
    for name in names(&j, "walls") {
        for w in wall_records(&j, &name) {
            n += 1;
            let grass_shaded = w.grass_beam == 0.0;
            let rsun_shaded = w.rsun.beam == 0.0;
            let expected = w.wall == "wall_S" && w.probe == "near_S" && w.day != 172;
            if grass_shaded != rsun_shaded || rsun_shaded != expected {
                failures.push(format!(
                    "{} d{} {}: GRASS beam {:.3}, rsun beam {:.3} (shadowed {}), expected shaded \
                     {expected}",
                    w.wall, w.day, w.probe, w.grass_beam, w.rsun.beam, w.rsun.shadowed
                ));
            } else if !grass_shaded
                && ["centre", "near_E", "near_W"].contains(&w.probe.as_str())
                && (w.rsun.beam - w.grass_beam).abs() > 0.005
            {
                failures.push(format!(
                    "{} d{} {}: beam rsun {:.4} GRASS {:.4}",
                    w.wall, w.day, w.probe, w.rsun.beam, w.grass_beam
                ));
            }
        }
    }
    assert_eq!(n, 60);
    assert!(failures.is_empty(), "\n{}", failures.join("\n"));
}

/// Daily totals on the 30-degree planes against GRASS r.sun `-p` (no shadows), day 355,
/// step 0.5 h, Linke 3.0 (r.sun's default), albedo 0.2, 32.51 N, 1500 m: N 697.47,
/// E 3548.30, S 6304.54, W 3548.30 Wh m-2, as recorded with the S1 conventions run (GRASS
/// 8.3.2; INTERFACES.md records 8.3.2 and 8.5.0 as bit-identical for r.sun) in
/// `equations/decisions.toml` SDR-021, effect "30 deg planes at 32.51 N, day 355". These pin
/// the daily integration: the sample times (SDR-030 A) and the compass frame (SDR-021 A).
/// Bound: the values are printed to 0.01 Wh m-2 (rounding <= 0.005), and the instantaneous
/// agreement above (<= 0.005 W m-2 over <= 20 samples of 0.5 h) adds <= 0.05: 0.06 Wh m-2.
#[test]
fn grass_plane_daily_totals_match_r_sun_without_shadows() {
    let j = fixture();
    let lat = meta_num(&j, "centre_lat_deg").to_radians();
    let p = SolarParams {
        day: 355,
        step: 0.5,
        linke: 3.0,
        albedo: 0.2,
        solar_constant: 1367.0,
    };
    let decl = solar::declination(p.day);
    let g0 = solar::corrected_solar_constant(p.day, p.solar_constant);
    let mut failures = Vec::new();
    for (name, grass) in [
        ("plane_N", 697.47),
        ("plane_E", 3548.30),
        ("plane_S", 6304.54),
        ("plane_W", 3548.30),
    ] {
        let dem = build_dem(&j, name);
        let (slope, aspect) = terrain::slope_aspect(&dem, RES, RES);
        let cell = Cell {
            elevation: dem.get(100, 100) as f64,
            slope: slope.get(100, 100) as f64,
            aspect_deg: aspect.get(100, 100) as f64,
            latitude: lat,
        };
        let (glob, insol) = rsun_core::cell_day(&cell, decl, g0, None, &p);
        if (glob - grass).abs() > 0.06 {
            failures.push(format!(
                "{name}: rsun {glob:.3} Wh m-2 ({insol} h), GRASS {grass:.2}"
            ));
        }
    }
    assert!(failures.is_empty(), "\n{}", failures.join("\n"));
}
