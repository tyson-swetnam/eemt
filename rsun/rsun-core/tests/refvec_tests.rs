// SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
//
// SPDX-License-Identifier: GPL-2.0-or-later

//! rsun-core against the reference vectors in `equations/refvec/` (computed from the Lean
//! kernels by `lake exe refvec`), replacing the hand-copied constants of the former
//! `lean4_validation_tests.rs`.
//!
//! * Canonical rows: every registry row whose `code.rust.symbol` names rsun code is listed. A
//!   row with an adapter below is run on every case its inputs can represent. Status `pending`
//!   or `linked`: every case must match within the tolerance. Status `divergent`: at least one
//!   case must differ (a strict expected failure; a fix forces a registry update). Rows without
//!   an adapter are printed with the reason (the formula is inlined in `brad`, `drad`,
//!   `compute_day` or `compute_horizons`, so the row's own inputs cannot be fed); a `linked` row
//!   without an adapter fails.
//! * Legacy oracles: where the Lean project transcribes rsun itself (`*_legacy.json`,
//!   `Legacy.Rsun.*`, `rsun*`), rsun must match the transcription, which shows that the
//!   divergence verdicts above are about the formula, not about a mis-called adapter.
//! * Tolerances are the vector entry's own. Paths through rsun's `f32` grids use a stated
//!   bound instead, derived next to the adapter (never fitted to a result).
//!
//! Run with `cargo test -p rsun-core --test refvec_tests -- --nocapture` to see the per-row
//! summary. No GDAL and no `io` feature are needed. The JSON reader below is minimal and
//! local so that the test adds no dependency.

mod common;

use common::json::{parse, J};
use rsun_core::horizon::HorizonGrid;
use rsun_core::types::{Grid, SolarParams, MONTH_DAYS, MONTH_DAYS_LEAP};
use rsun_core::{radiation, solar, terrain};
use std::collections::BTreeMap;
use std::f64::consts::PI;
use std::path::{Path, PathBuf};

// ---------------------------------------------------------------------------------------------
// Vectors and registry
// ---------------------------------------------------------------------------------------------

fn equations_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../equations")
}

fn bits(v: &J) -> f64 {
    let b = v.get("bits").expect("bits").s();
    f64::from_bits(u64::from_str_radix(&b[2..], 16).expect("hex bits"))
}

#[derive(Clone, Debug)]
struct Case {
    name: String,
    ins: Vec<f64>,
    outs: BTreeMap<String, f64>,
}

#[derive(Clone, Debug)]
struct Entry {
    id: String,
    lean_decl: String,
    exact: bool,
    rel: f64,
    abs: f64,
    cases: Vec<Case>,
}

fn read_entries(file: &str) -> Vec<Entry> {
    let j = parse(&equations_dir().join("refvec").join(file));
    j.get("equations")
        .unwrap()
        .arr()
        .iter()
        .map(|e| {
            let inputs: Vec<String> = e
                .get("inputs")
                .unwrap()
                .arr()
                .iter()
                .map(|x| x.s().to_string())
                .collect();
            let tol = e.get("tolerance").unwrap();
            let cases = e
                .get("cases")
                .unwrap()
                .arr()
                .iter()
                .map(|c| Case {
                    name: c.get("name").unwrap().s().to_string(),
                    ins: inputs
                        .iter()
                        .map(|n| bits(c.get("in").unwrap().get(n).unwrap()))
                        .collect(),
                    outs: c
                        .get("out")
                        .unwrap()
                        .obj()
                        .iter()
                        .map(|(k, v)| (k.clone(), bits(v)))
                        .collect(),
                })
                .collect();
            Entry {
                id: e.get("id").unwrap().s().to_string(),
                lean_decl: e.get("lean_decl").unwrap().s().to_string(),
                exact: matches!(e.get("exact"), Some(J::Bool(true))),
                rel: tol.get("rel").unwrap().num(),
                abs: tol.get("abs").unwrap().num(),
                cases,
            }
        })
        .collect()
}

/// Canonical entries keyed by row id (index.json lists the canonical families).
fn canonical() -> BTreeMap<String, Entry> {
    let mut out = BTreeMap::new();
    for f in std::fs::read_dir(equations_dir().join("refvec")).unwrap() {
        let name = f.unwrap().file_name().into_string().unwrap();
        if name.ends_with(".json") && name != "index.json" && !name.ends_with("_legacy.json") {
            for e in read_entries(&name) {
                out.insert(e.id.clone(), e);
            }
        }
    }
    out
}

/// (row id, rust symbol, status) for every registry row that names rsun code.
fn rust_rows() -> Vec<(String, String, String)> {
    let j = parse(&equations_dir().join("generated/registry.json"));
    let mut out = Vec::new();
    for row in j.get("equations").unwrap().arr() {
        let Some(rust) = row.get("code").and_then(|c| c.get("rust")) else {
            continue;
        };
        let (Some(J::Str(sym)), Some(J::Str(st))) = (rust.get("symbol"), rust.get("status")) else {
            continue;
        };
        if st != "n/a" {
            out.push((
                row.get("id").unwrap().s().to_string(),
                sym.clone(),
                st.clone(),
            ));
        }
    }
    out
}

/// Rows whose rsun code this branch has fixed while the registry (owned by Area B, applied by
/// the integrator) still says `divergent`. For these rows "rsun matches every case" passes
/// with a note instead of failing; once the registry says `linked` they pass as usual. Each
/// entry names the decision that fixed it. A row listed here that still differs fails.
const FIXED_PENDING_REGISTRY: &[(&str, &str)] = &[
    (
        "terrain.aspect_compass",
        "SDR-021 A: terrain::slope_aspect returns atan2(-p, -q) (E/W mirror fixed)",
    ),
    (
        "radiation.cos_incidence",
        "SDR-021 A: compass-frame dot product, compute_day passes the compass aspect",
    ),
    (
        "terrain.aspect_kernel_frame",
        "SDR-021 A: the kernel takes the compass aspect, no 90-/450- conversion",
    ),
    (
        "solar.azimuth",
        "SDR-021 A: solar_position returns the compass azimuth (north component -L_y)",
    ),
    (
        "horizon.shadow_test",
        "SDR-021 A: shadow iff H > h (horizon::is_shadowed), was h <= H",
    ),
    (
        "horizon.height",
        "SDR-037 A: curvature drop L^2/(2R), cell-centre distances, nodata never obstructs",
    ),
    (
        "radiation.daily_sample_times",
        "SDR-030 A: half-step-centred samples and r.sun's do-while (was ceil(t_sr/Δt)Δt)",
    ),
];

/// Legacy oracles of rsun code that a decision has replaced: rsun must now *differ* from the
/// Lean transcription of its former behaviour on at least one case (the strict inverse of a
/// legacy check), which proves the old formula is gone.
const RETIRED_LEGACY: &[(&str, &str)] = &[
    (
        "terrain-horizon_legacy.json:EEMT.Legacy.Terrain.aspectRsunDeg",
        "SDR-021 A",
    ),
    (
        "terrain-horizon_legacy.json:EEMT.Legacy.Terrain.kernelAspectRsun",
        "SDR-021 A",
    ),
    (
        "radiation_legacy.json:EEMT.Radiation.Legacy.rsunPipelineCosIncidence",
        "SDR-021 A",
    ),
    (
        "solar_legacy.json:EEMT.Solar.Legacy.Rsun.solarAzimuth",
        "SDR-021 A",
    ),
];

fn pending_note(id: &str) -> Option<&'static str> {
    FIXED_PENDING_REGISTRY
        .iter()
        .find(|(r, _)| *r == id)
        .map(|(_, why)| *why)
}

fn agrees(got: f64, want: f64, rel: f64, abs: f64, exact: bool) -> bool {
    if exact {
        return got.to_bits() == want.to_bits() || got == want;
    }
    if got.is_nan() || want.is_nan() {
        return got.is_nan() && want.is_nan();
    }
    if got.is_infinite() || want.is_infinite() {
        return got == want;
    }
    (got - want).abs() <= abs + rel * want.abs()
}

// ---------------------------------------------------------------------------------------------
// Adapters
// ---------------------------------------------------------------------------------------------

/// Tolerance for a path through rsun's `f32` grids: (rel, abs, derivation).
type F32Tol = (f64, f64, &'static str);

/// Inputs in the entry's order -> named outputs, or None if the case cannot be represented.
type RunFn = fn(&[f64]) -> Option<Vec<(&'static str, f64)>>;

struct Adapter {
    /// Registry row id (canonical) or `file:lean_decl` (legacy oracle).
    target: &'static str,
    /// How rsun is called.
    how: &'static str,
    /// Inputs in the entry's order -> named outputs, or None if the case cannot be represented.
    run: RunFn,
    f32_tol: Option<F32Tol>,
}

/// `2π d / 365.25` exactly as rsun (`solar.rs`: `PI2 * (day as f64) / 365.25`) and the Lean
/// kernel `dayAngle` compute it; the integer day whose angle has the same bits, if any.
fn day_of_angle(a: f64) -> Option<u16> {
    let d = (a * 365.25 / (2.0 * PI)).round();
    if (1.0..=366.0).contains(&d) && 2.0 * PI * d / 365.25 == a {
        Some(d as u16)
    } else {
        None
    }
}

/// rsun `compute_day`'s inline aspect conversion (lib.rs:77-86 at 1bc6e9d): compass degrees
/// to the "r.sun internal" radians. Reproduced here because it is not a function in rsun.
fn rsun_aspect_internal(asp_deg: f64) -> f64 {
    if asp_deg == 0.0 {
        0.0
    } else if asp_deg < 90.0 {
        (90.0 - asp_deg).to_radians()
    } else {
        (450.0 - asp_deg).to_radians()
    }
}

/// rsun's centre-cell slope (rad) and aspect (deg) on the plane `z = p x + q y` (x east, y north),
/// cell size 1, through `terrain::slope_aspect` on an f32 3x3 grid.
fn plane_slope_aspect(p: f64, q: f64) -> (f64, f64) {
    let mut dem = Grid::new(3, 3, f32::NAN);
    for r in 0..3 {
        for c in 0..3 {
            let (dc, dr) = (c as f64 - 1.0, r as f64 - 1.0);
            dem.set(r, c, (p * dc - q * dr) as f32);
        }
    }
    let (s, a) = terrain::slope_aspect(&dem, 1.0, 1.0);
    (s.get(1, 1) as f64, a.get(1, 1) as f64)
}

// f32 bounds (a priori; 2^-24 = 5.96e-8 is the f32 unit roundoff):
// * plane through slope_aspect: each z rounds by <= 2^-24 (|p|+|q|); Horn's weighted sums
//   divide by 8, so each gradient component errs by <= 2^-24 (|p|+|q|) <= 2^-24 sqrt(2) g.
//   Slope atan(g) moves by <= 2 * 2^-24 (since g/(1+g^2) <= 1/2 times sqrt(2)*sqrt(2)), plus the
//   f32 store of a value <= pi/2 (2^-24 pi/2): total <= 2.1e-7 rad -> abs 3e-7.
//   Aspect: angle error <= |error vector| / g <= 2 * 2^-24 = 1.2e-7 rad, plus the f32 store of a
//   value <= 360 deg (2^-24 * 360 deg = 3.7e-7 rad): total <= 4.9e-7 rad -> abs 1e-6 rad
//   (5.8e-5 deg).
// * HorizonGrid stores angles as f32: |H| <= pi/2 rounds by <= 2^-24 pi/2 = 9.4e-8; the lerp
//   of two such values errs by the same bound -> abs 1e-7.
const PLANE_SLOPE: F32Tol = (0.0, 3e-7, "f32 plane through slope_aspect: <= 2.1e-7 rad");
const PLANE_ASPECT_RAD: F32Tol = (
    0.0,
    1e-6,
    "f32 plane, aspect stored in f32 degrees: <= 4.9e-7 rad",
);
const PLANE_ASPECT_DEG: F32Tol = (
    0.0,
    6e-5,
    "f32 plane, aspect stored in f32 degrees: <= 2.8e-5 deg",
);
const HORIZON_F32: F32Tol = (0.0, 1e-7, "HorizonGrid f32 angles: <= 9.4e-8 rad");

fn adapters() -> Vec<Adapter> {
    vec![
        // ----- canonical rows -----
        Adapter {
            target: "solar.declination",
            how: "solar::declination(d) for the cases whose day angle is 2π d/365.25 bit-exactly",
            run: |x| day_of_angle(x[0]).map(|d| vec![("declination_rad", solar::declination(d))]),
            f32_tol: None,
        },
        Adapter {
            target: "solar.eccentricity_factor",
            how: "solar::corrected_solar_constant(d, 1.0) for day-representable cases",
            run: |x| {
                day_of_angle(x[0]).map(|d| {
                    vec![(
                        "eccentricity_factor",
                        solar::corrected_solar_constant(d, 1.0),
                    )]
                })
            },
            f32_tol: None,
        },
        Adapter {
            target: "solar.extraterrestrial_normal_irradiance",
            how: "solar::corrected_solar_constant(d, I0) for day-representable cases",
            run: |x| {
                day_of_angle(x[1])
                    .map(|d| vec![("G0_W_m2", solar::corrected_solar_constant(d, x[0]))])
            },
            f32_tol: None,
        },
        Adapter {
            target: "solar.sunrise_sunset_times",
            how: "solar::sunrise_sunset(lat, decl)",
            run: |x| {
                let (r, s) = solar::sunrise_sunset(x[0], x[1]);
                Some(vec![("sunrise_h", r), ("sunset_h", s)])
            },
            f32_tol: None,
        },
        Adapter {
            target: "solar.hour_angle",
            how: "solar::hour_to_time_angle(t)",
            run: |x| Some(vec![("hour_angle_rad", solar::hour_to_time_angle(x[0]))]),
            f32_tol: None,
        },
        Adapter {
            target: "solar.altitude",
            how: "solar::solar_position(lat, decl, ω).0",
            run: |x| {
                Some(vec![(
                    "altitude_rad",
                    solar::solar_position(x[0], x[1], x[2]).0,
                )])
            },
            f32_tol: None,
        },
        Adapter {
            target: "radiation.cos_incidence",
            how: "radiation::cos_incidence(γ, A_N, lat, decl, T): compass aspect, as compute_day \
                  passes it",
            run: |x| {
                Some(vec![(
                    "s0",
                    radiation::cos_incidence(x[3], x[4], x[0], x[1], x[2]),
                )])
            },
            f32_tol: None,
        },
        Adapter {
            target: "terrain.aspect_kernel_frame",
            how: "radiation::cos_incidence(β, a, φ, δ, ω): the kernel's argument a is the compass \
                  aspect (n(β, a)·s(φ, δ, ω))",
            run: |x| {
                Some(vec![(
                    "cos_incidence",
                    radiation::cos_incidence(x[0], x[1], x[2], x[3], x[4]),
                )])
            },
            f32_tol: None,
        },
        Adapter {
            target: "horizon.height",
            how: "horizon::horizon_tan(z0, [(L1, z1), (L2, z2), (L3, z3)]) and its arctangent \
                  (the fold compute_horizons applies to the cells of a ray)",
            run: |x| {
                let t = rsun_core::horizon::horizon_tan(
                    x[0],
                    [(x[1], x[2]), (x[3], x[4]), (x[5], x[6])],
                );
                Some(vec![("tan_H", t), ("H_rad", t.atan())])
            },
            f32_tol: None,
        },
        Adapter {
            target: "radiation.daily_sample_times",
            how: "rsun_core::sample_times(Δt, t_sr, t_ss): first, last and count",
            run: |x| {
                let t = rsun_core::sample_times(x[0], x[1], x[2]);
                Some(vec![
                    ("t_first_h", t[0]),
                    ("t_last_h", *t.last().unwrap()),
                    ("n_samples", t.len() as f64),
                ])
            },
            f32_tol: None,
        },
        Adapter {
            target: "horizon.shadow_test",
            how: "horizon::is_shadowed(H, h) as 1/0",
            run: |x| {
                Some(vec![(
                    "shadow",
                    if rsun_core::horizon::is_shadowed(x[0], x[1]) {
                        1.0
                    } else {
                        0.0
                    },
                )])
            },
            f32_tol: None,
        },
        Adapter {
            target: "solar.azimuth",
            how:
                "solar::azimuth_from_vector(Lx, Ly), which solar_position calls with the east and \
                  north components",
            run: |x| {
                Some(vec![(
                    "azimuth_rad",
                    solar::azimuth_from_vector(x[0], x[1]),
                )])
            },
            f32_tol: None,
        },
        Adapter {
            target: "terrain.slope_from_gradient",
            how: "terrain::slope_aspect on the f32 plane z = p x + q y (cell 1 m); slope only",
            run: |x| Some(vec![("beta_rad", plane_slope_aspect(x[0], x[1]).0)]),
            f32_tol: Some(PLANE_SLOPE),
        },
        Adapter {
            target: "terrain.horn_dzdx",
            how: "terrain::horn_dzdx(z_NW, z_W, z_SW, z_NE, z_E, z_SE, dx), which slope_aspect \
                  calls",
            run: |x| {
                Some(vec![(
                    "p",
                    terrain::horn_dzdx(x[0], x[1], x[2], x[3], x[4], x[5], x[6]),
                )])
            },
            f32_tol: None,
        },
        Adapter {
            target: "terrain.horn_dzdy",
            how: "terrain::horn_dzdy(z_NW, z_N, z_NE, z_SW, z_S, z_SE, dy), which slope_aspect \
                  calls",
            run: |x| {
                Some(vec![(
                    "q",
                    terrain::horn_dzdy(x[0], x[1], x[2], x[3], x[4], x[5], x[6]),
                )])
            },
            f32_tol: None,
        },
        Adapter {
            target: "terrain.aspect_compass",
            how: "terrain::slope_aspect on the f32 plane z = p x + q y; aspect degrees -> radians",
            run: |x| {
                Some(vec![(
                    "c_rad",
                    plane_slope_aspect(x[0], x[1]).1.to_radians(),
                )])
            },
            f32_tol: Some(PLANE_ASPECT_RAD),
        },
        Adapter {
            target: "horizon.interpolate",
            how: "HorizonGrid (1 pixel, 4 directions, angles[0]=H0, angles[1]=H1) interpolate at \
                  azimuth t·π/2; output H_rad",
            run: |x| {
                let g = HorizonGrid {
                    angles: vec![x[0] as f32, x[1] as f32, 0.0, 0.0],
                    rows: 1,
                    cols: 1,
                    n_directions: 4,
                    azimuths: vec![0.0, PI / 2.0, PI, 1.5 * PI],
                };
                Some(vec![("H_rad", g.interpolate(0, 0, x[2] * (PI / 2.0)))])
            },
            f32_tol: Some(HORIZON_F32),
        },
        Adapter {
            target: "time.month_days_nonleap",
            how: "types::MONTH_DAYS[m-1]: last - first + 1",
            run: |x| {
                let (a, b) = MONTH_DAYS[x[0] as usize - 1];
                Some(vec![("days", (b - a + 1) as f64)])
            },
            f32_tol: None,
        },
        Adapter {
            target: "time.month_days_leap",
            how: "types::MONTH_DAYS_LEAP[m-1]: last - first + 1",
            run: |x| {
                let (a, b) = MONTH_DAYS_LEAP[x[0] as usize - 1];
                Some(vec![("days", (b - a + 1) as f64)])
            },
            f32_tol: None,
        },
        Adapter {
            target: "time.month_doy_range",
            how: "types::MONTH_DAYS (calendar 0) / MONTH_DAYS_LEAP (calendar 1); rsun has no \
                  Daymet calendar (code 2), those cases are not representable",
            run: |x| {
                let t = match x[0] as i64 {
                    0 => &MONTH_DAYS,
                    1 => &MONTH_DAYS_LEAP,
                    _ => return None,
                };
                let (a, b) = t[x[1] as usize - 1];
                Some(vec![("first_doy", a as f64), ("last_doy", b as f64)])
            },
            f32_tol: None,
        },
        // ----- legacy oracles: rsun must equal the Lean transcription of rsun -----
        Adapter {
            target: "solar_legacy.json:EEMT.Solar.Legacy.Rsun.declination",
            how: "solar::declination(day)",
            run: |x| {
                Some(vec![(
                    "declination_rsun_rad",
                    solar::declination(x[0] as u16),
                )])
            },
            f32_tol: None,
        },
        Adapter {
            target: "solar_legacy.json:EEMT.Solar.Legacy.Rsun.sunriseSunset",
            how: "solar::sunrise_sunset(lat, decl)",
            run: |x| {
                let (r, s) = solar::sunrise_sunset(x[0], x[1]);
                Some(vec![("sunrise_rsun_h", r), ("sunset_rsun_h", s)])
            },
            f32_tol: None,
        },
        Adapter {
            target: "solar_legacy.json:EEMT.Solar.Legacy.Rsun.solarAzimuth",
            how: "solar::solar_position(lat, decl, ω).1",
            run: |x| {
                Some(vec![(
                    "azimuth_rsun_rad",
                    solar::solar_position(x[0], x[1], x[2]).1,
                )])
            },
            f32_tol: None,
        },
        Adapter {
            target: "radiation_legacy.json:EEMT.Radiation.Legacy.rsunPipelineCosIncidence",
            how: "the former compute_day chain (lib.rs:77-86 conversion) into today's \
                  radiation::cos_incidence",
            run: |x| {
                let a = rsun_aspect_internal(x[4].to_degrees());
                Some(vec![(
                    "s0",
                    radiation::cos_incidence(x[3], a, x[0], x[1], x[2]),
                )])
            },
            f32_tol: None,
        },
        Adapter {
            target: "terrain-horizon_legacy.json:EEMT.Legacy.Terrain.aspectRsunDeg",
            how: "terrain::slope_aspect on the f32 plane z = p x + q y; aspect degrees",
            run: |x| Some(vec![("aspect_deg", plane_slope_aspect(x[0], x[1]).1)]),
            f32_tol: Some(PLANE_ASPECT_DEG),
        },
        Adapter {
            target: "terrain-horizon_legacy.json:EEMT.Legacy.Terrain.kernelAspectRsun",
            how: "slope_aspect on the f32 plane, then the lib.rs:77-86 conversion",
            run: |x| {
                Some(vec![(
                    "a_kernel_rad",
                    rsun_aspect_internal(plane_slope_aspect(x[0], x[1]).1),
                )])
            },
            f32_tol: Some(PLANE_ASPECT_RAD),
        },
    ]
}

/// Why a row with an rsun symbol has no adapter, by symbol.
fn no_adapter_reason(symbol: &str) -> &'static str {
    if symbol.contains("compute_day") {
        "formula inlined in compute_day (daily loop over a grid); its inputs cannot be fed alone"
    } else if symbol.contains("radiation::brad") {
        "formula inlined in brad (refraction, air mass, Rayleigh, transmittance and beam computed \
         together from the altitude); the row's own inputs cannot be fed alone"
    } else if symbol.contains("radiation::drad") {
        "formula inlined in drad (Linke coefficients, Fd, view factors, Kb, branches computed \
         together); the row's own inputs cannot be fed alone"
    } else if symbol.contains("compute_horizons") {
        "formula inside compute_horizons' ray march over a DEM"
    } else if symbol.contains("cos_incidence") {
        "Jenco intermediate inside radiation::cos_incidence (not returned)"
    } else if symbol.contains("solar_position") || symbol.contains("declination (inline") {
        "local inside solar.rs (not returned) or input frame not representable"
    } else if symbol.contains("private") || symbol.contains("sum_daily") {
        "private function of rsun-cli"
    } else {
        "no adapter written; see the row's legacy and lean.legacy_refvec entries"
    }
}

struct Outcome {
    cases: usize,
    skipped: usize,
    mismatches: Vec<String>,
}

fn evaluate(a: &Adapter, e: &Entry) -> Outcome {
    let (rel, abs) = match a.f32_tol {
        Some((r, ab, _)) => (r.max(e.rel), ab.max(e.abs)),
        None => (e.rel, e.abs),
    };
    let mut out = Outcome {
        cases: 0,
        skipped: 0,
        mismatches: Vec::new(),
    };
    for c in &e.cases {
        let Some(got) = (a.run)(&c.ins) else {
            out.skipped += 1;
            continue;
        };
        out.cases += 1;
        for (name, g) in got {
            let w = *c
                .outs
                .get(name)
                .unwrap_or_else(|| panic!("{}: no output {name}", e.id));
            if !agrees(g, w, rel, abs, e.exact && a.f32_tol.is_none()) {
                out.mismatches
                    .push(format!("{}/{name}: rsun {g:e}, vector {w:e}", c.name));
            }
        }
    }
    out
}

#[test]
fn refvec_canonical_rows() {
    let canon = canonical();
    let rows = rust_rows();
    let status: BTreeMap<&str, (&str, &str)> = rows
        .iter()
        .map(|(i, s, st)| (i.as_str(), (s.as_str(), st.as_str())))
        .collect();
    let mut failures = Vec::new();
    let (mut n_pass, mut n_div, mut n_fail) = (0, 0, 0);
    println!("refvec_tests: canonical rows with an adapter");
    for a in adapters().iter().filter(|a| !a.target.contains(':')) {
        let (sym, st) = *status
            .get(a.target)
            .unwrap_or_else(|| panic!("{}: adapter for a row with no rust symbol", a.target));
        let e = canon
            .get(a.target)
            .unwrap_or_else(|| panic!("{}: no vectors", a.target));
        let o = evaluate(a, e);
        assert!(o.cases > 0, "{}: no case representable", a.target);
        let verdict = match (st, o.mismatches.is_empty()) {
            ("divergent", false) if pending_note(a.target).is_some() => {
                n_fail += 1;
                failures.push(format!(
                    "{}: listed as fixed ({}) but {} of {} cases still differ:\n  {}",
                    a.target,
                    pending_note(a.target).unwrap(),
                    o.mismatches.len(),
                    o.cases,
                    o.mismatches.join("\n  ")
                ));
                "FAIL (listed as fixed, still differs)"
            }
            ("divergent", false) => {
                n_div += 1;
                "expected-divergent (differs, as registered)"
            }
            ("divergent", true) if pending_note(a.target).is_some() => {
                n_pass += 1;
                "pass (fixed in rsun; registry update to `linked` pending)"
            }
            ("divergent", true) => {
                n_fail += 1;
                failures.push(format!(
                    "{}: registered divergent but rsun now matches all {} cases: update the \
                     registry",
                    a.target, o.cases
                ));
                "FAIL (matches but registered divergent)"
            }
            (_, true) => {
                n_pass += 1;
                "pass"
            }
            (_, false) => {
                n_fail += 1;
                failures.push(format!(
                    "{} (status {st}): {} of {} cases differ:\n  {}",
                    a.target,
                    o.mismatches.len(),
                    o.cases,
                    o.mismatches.join("\n  ")
                ));
                "FAIL"
            }
        };
        println!(
            "  {:44} {:9} {:3} cases ({} not representable) {:2} differ  {} [{}; {}]",
            a.target,
            st,
            o.cases,
            o.skipped,
            o.mismatches.len(),
            verdict,
            sym,
            a.how
        );
        if let Some((_, _, why)) = a.f32_tol {
            println!("      tolerance: {why}");
        }
    }
    let adapted: Vec<&str> = adapters().iter().map(|a| a.target).collect();
    println!("refvec_tests: rows with an rsun symbol and no adapter");
    let mut n_none = 0;
    for (id, sym, st) in &rows {
        if adapted.contains(&id.as_str()) {
            continue;
        }
        n_none += 1;
        println!("  {id:44} {st:9} [{sym}] {}", no_adapter_reason(sym));
        if st == "linked" {
            failures.push(format!("{id}: status linked but no adapter"));
        }
    }
    println!(
        "refvec_tests: {n_pass} pass, {n_div} expected-divergent, {n_fail} fail, {n_none} rows \
         without adapter ({} rows with an rsun symbol)",
        rows.len()
    );
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

#[test]
fn refvec_rsun_legacy_oracles() {
    let mut failures = Vec::new();
    println!("refvec_tests: rsun against the Lean transcriptions of rsun");
    for a in adapters().iter().filter(|a| a.target.contains(':')) {
        let (file, decl) = a.target.split_once(':').unwrap();
        let e = read_entries(file)
            .into_iter()
            .find(|e| e.lean_decl == decl)
            .unwrap_or_else(|| panic!("{file}: no {decl}"));
        let o = evaluate(a, &e);
        assert!(o.cases > 0, "{}: no case representable", a.target);
        let retired = RETIRED_LEGACY.iter().find(|(t, _)| *t == a.target);
        println!(
            "  {:72} {:3} cases {:2} differ [{}]{}",
            a.target,
            o.cases,
            o.mismatches.len(),
            a.how,
            retired.map_or(String::new(), |(_, sdr)| format!(
                " (retired by {sdr}: must differ)"
            ))
        );
        match retired {
            None if !o.mismatches.is_empty() => {
                failures.push(format!("{}:\n  {}", a.target, o.mismatches.join("\n  ")));
            }
            Some((_, sdr)) if o.mismatches.is_empty() => failures.push(format!(
                "{}: retired by {sdr}, but rsun still equals the legacy transcription",
                a.target
            )),
            _ => {}
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

// ---------------------------------------------------------------------------------------------
// compute_day properties on a synthetic grid (kept from the former file; no Lean claim)
// ---------------------------------------------------------------------------------------------

fn flat_grids(elevation: f32, lat_deg: f32) -> (Grid, Grid, Grid, Grid, Grid) {
    let mut g: Vec<Grid> = (0..5).map(|_| Grid::new(3, 3, f32::NAN)).collect();
    for r in 0..3 {
        for c in 0..3 {
            g[0].set(r, c, elevation);
            g[1].set(r, c, 0.0);
            g[2].set(r, c, 0.0);
            g[3].set(r, c, lat_deg.to_radians());
            g[4].set(r, c, (-105.0_f32).to_radians());
        }
    }
    let lon = g.pop().unwrap();
    let lat = g.pop().unwrap();
    let asp = g.pop().unwrap();
    let slope = g.pop().unwrap();
    let dem = g.pop().unwrap();
    (dem, slope, asp, lat, lon)
}

fn params() -> SolarParams {
    SolarParams {
        day: 172,
        step: 0.5,
        linke: 1.9,
        albedo: 0.2,
        solar_constant: 1367.0,
    }
}

/// Daily global radiation on a flat 3x3 grid is finite and non-negative.
#[test]
fn compute_day_flat_global_nonneg() {
    let (dem, slope, asp, lat, lon) = flat_grids(2500.0, 40.0);
    let res = rsun_core::compute_day(&dem, &slope, &asp, &lat, &lon, None, &params());
    for r in 0..3 {
        for c in 0..3 {
            let v = res.glob_rad.get(r, c);
            assert!(v.is_finite() && v >= 0.0, "({r},{c}) glob_rad {v}");
        }
    }
}

/// Insolation time on a flat grid is at most the astronomical day length plus one step (the
/// sampling grid can count a step that starts before sunset).
#[test]
fn compute_day_insolation_at_most_day_length() {
    let (dem, slope, asp, lat, lon) = flat_grids(2500.0, 40.0);
    let p = params();
    let (rise, set) = solar::sunrise_sunset(40.0_f64.to_radians(), solar::declination(p.day));
    let res = rsun_core::compute_day(&dem, &slope, &asp, &lat, &lon, None, &p);
    for r in 0..3 {
        for c in 0..3 {
            let v = res.insol_time.get(r, c) as f64;
            assert!(
                v.is_finite() && v <= set - rise + p.step,
                "({r},{c}) insol {v}"
            );
        }
    }
}
