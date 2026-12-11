// SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
//
// SPDX-License-Identifier: GPL-2.0-or-later

// Solar radiation compute shader — GPU implementation of r.sun algorithm.
//
// Computes full-day global radiation and insolation time for each pixel.
// Ported from GRASS r.sun rsunlib.c (Hofierka & Suri 2002).
//
// Each thread handles one pixel. The time loop (sunrise→sunset) runs
// entirely within the thread — no inter-thread communication needed.

// Uniforms: parameters that are constant for the entire dispatch (the day enters through
// the declination and the corrected solar constant, computed on the host by rsun-core).
struct Params {
    n_pixels: u32,
    dispatch_x: u32,     // workgroups in x dimension (for 2D dispatch)
    step: f32,           // time step in decimal hours
    linke: f32,          // Linke turbidity factor
    albedo: f32,         // surface albedo
    declination: f32,    // solar declination in radians
    g_norm_extra: f32,   // corrected extraterrestrial irradiance [W m-2]
    _pad0: u32,          // the struct size is a multiple of 16 bytes
}

@group(0) @binding(0) var<uniform> params: Params;
@group(0) @binding(1) var<storage, read> dem: array<f32>;
@group(0) @binding(2) var<storage, read> slope: array<f32>;
@group(0) @binding(3) var<storage, read> aspect: array<f32>;
@group(0) @binding(4) var<storage, read> latitude: array<f32>;
@group(0) @binding(5) var<storage, read> validity: array<u32>;
@group(0) @binding(6) var<storage, read_write> glob_rad: array<f32>;
@group(0) @binding(7) var<storage, read_write> insol_time: array<f32>;

const PI: f32 = 3.14159265358979;
const PI2: f32 = 6.28318530717959;
const HOURANGLE: f32 = 0.26179938779915; // PI / 12
const RAD2DEG: f32 = 57.29577951308232;

// Beam radiation (port of GRASS brad())
fn brad(s0: f32, solar_alt: f32, elevation: f32, linke: f32, g_norm_extra: f32) -> vec2<f32> {
    if s0 <= 0.0 || solar_alt <= 0.0 {
        return vec2<f32>(0.0, 0.0);
    }

    let sin_solar_alt = sin(solar_alt);

    // Atmospheric refraction correction
    let temp1 = 0.1594 + solar_alt * (1.123 + 0.065656 * solar_alt);
    let temp2 = 1.0 + solar_alt * (28.9344 + 277.3971 * solar_alt);
    let drefract = 0.061359 * temp1 / temp2;
    let h0refract = solar_alt + drefract;

    // Elevation correction
    let elevation_corr = exp(-elevation / 8434.5);

    // Optical air mass
    let optical_air_mass = elevation_corr /
        (sin(h0refract) + 0.50572 * pow(h0refract * RAD2DEG + 6.07995, -1.6364));

    // Rayleigh optical thickness
    let air_mass_2_linke = 0.8662 * linke;
    var rayl: f32;
    if optical_air_mass <= 20.0 {
        rayl = 1.0 / (6.6296 + optical_air_mass *
            (1.7513 + optical_air_mass *
                (-0.1202 + optical_air_mass *
                    (0.0065 - optical_air_mass * 0.00013))));
    } else {
        rayl = 1.0 / (10.4 + 0.718 * optical_air_mass);
    }

    let beam_h = g_norm_extra * sin_solar_alt *
        exp(-rayl * optical_air_mass * air_mass_2_linke);

    let beam = beam_h * s0 / sin_solar_alt;

    return vec2<f32>(beam, beam_h);
}

// Diffuse + reflected radiation (port of GRASS drad())
fn drad(s0: f32, beam_h: f32, solar_alt: f32, solar_azimuth: f32,
        slp: f32, asp: f32, linke: f32, albedo: f32,
        g_norm_extra: f32) -> vec2<f32> {
    let sin_solar_alt = sin(solar_alt);
    let cos_slope = cos(slp);
    let sin_slope = sin(slp);

    // Diffuse transmission (Suri model)
    let tn = -0.015843 + linke * (0.030543 + 0.0003797 * linke);
    let a1b = 0.26463 + linke * (-0.061581 + 0.0031408 * linke);
    var a1: f32;
    if a1b * tn < 0.0022 {
        a1 = 0.0022 / tn;
    } else {
        a1 = a1b;
    }
    let a2 = 2.04020 + linke * (0.018945 - 0.011161 * linke);
    let a3 = -1.3025 + linke * (0.039231 + 0.0085079 * linke);

    let fd = a1 + a2 * sin_solar_alt + a3 * sin_solar_alt * sin_solar_alt;
    let dh = g_norm_extra * fd * tn;
    let gh = beam_h + dh;

    // Flat surface: slope exactly 0 (SDR-021 A)
    if slp == 0.0 {
        return vec2<f32>(dh, 0.0);
    }

    let kb = beam_h / (g_norm_extra * sin_solar_alt);
    let r_sky = (1.0 + cos_slope) / 2.0;

    var a_ln = solar_azimuth - asp;
    if a_ln > PI { a_ln -= PI2; }
    else if a_ln < -PI { a_ln += PI2; }

    let fg = sin_slope - slp * cos_slope - PI * sin(0.5 * slp) * sin(0.5 * slp);

    var fx: f32;
    if s0 <= 0.0 {
        fx = r_sky + fg * 0.252271;
    } else if solar_alt >= 0.1 {
        fx = ((0.00263 - kb * (0.712 + 0.6883 * kb)) * fg + r_sky) * (1.0 - kb)
            + kb * s0 / sin_solar_alt;
    } else {
        fx = ((0.00263 - 0.712 * kb - 0.6883 * kb * kb) * fg + r_sky) * (1.0 - kb)
            + kb * sin_slope * cos(a_ln) / (0.1 - 0.008 * solar_alt);
    }

    let diffuse = dh * fx;
    let reflected = albedo * gh * (1.0 - cos_slope) / 2.0;

    return vec2<f32>(diffuse, reflected);
}

// Cosine of incidence: dot product of the surface normal (slope, compass aspect) and the sun
// vector (SDR-021 A; rsun-core radiation::cos_incidence). No inverse trigonometry and no
// 12-hour-shift branch, so cardinal aspects are exact in f32 too.
fn cos_incidence(slp: f32, asp: f32, lat: f32, decl: f32, time_angle: f32) -> f32 {
    let sin_lat = sin(lat);
    let cos_lat = cos(lat);
    let sin_g = sin(slp);
    let cos_g = cos(slp);
    let sin_a = sin(asp);
    let cos_a = cos(asp);
    let sin_lat_eq = sin_lat * cos_g + cos_lat * sin_g * cos_a;
    let p = sin_g * sin_a;
    let q = cos_lat * cos_g - sin_lat * sin_g * cos_a;
    return sin_lat_eq * sin(decl) + cos(decl) * (q * cos(time_angle) - p * sin(time_angle));
}

// Solar altitude and compass azimuth (0 = North, clockwise) with geographic latitude and
// declination; lum_ly is the south component, so the north component is -lum_ly (SDR-021 A,
// as rsun-core solar::solar_position).
fn solar_position(lat: f32, decl: f32, time_angle: f32) -> vec2<f32> {
    let sin_lat = sin(lat);
    let cos_lat = cos(lat);
    let cos_decl = cos(decl);
    let sin_decl = sin(decl);

    let lum_c11 = sin_lat * cos_decl;
    let lum_c13 = -cos_lat * sin_decl;
    let lum_c22 = cos_decl;
    let lum_c31 = cos_lat * cos_decl;
    let lum_c33 = sin_lat * sin_decl;

    let cos_time = cos(time_angle);
    let sin_time = sin(time_angle);

    let lum_lx = -lum_c22 * sin_time;          // east
    let lum_ly = lum_c11 * cos_time + lum_c13; // south
    let sin_solar_alt = lum_c31 * cos_time + lum_c33;

    let solar_altitude = asin(clamp(sin_solar_alt, -1.0, 1.0));

    let north = -lum_ly;
    let pom = sqrt(lum_lx * lum_lx + north * north);
    var solar_azimuth: f32 = 0.0;
    if pom > 1e-4 {
        solar_azimuth = acos(clamp(north / pom, -1.0, 1.0));
        if lum_lx < 0.0 {
            solar_azimuth = PI2 - solar_azimuth;
        }
    }

    return vec2<f32>(solar_altitude, solar_azimuth);
}

// Sunrise/sunset computation
fn sunrise_sunset(lat: f32, decl: f32) -> vec2<f32> {
    let cos_lat = cos(lat);
    let cos_decl = cos(decl);
    let sin_lat = sin(lat);
    let sin_decl = sin(decl);

    let lum_c31 = cos_lat * cos_decl;
    let lum_c33 = sin_lat * sin_decl;

    if abs(lum_c31) < 1e-4 {
        if lum_c33 > 0.0 {
            return vec2<f32>(0.0, 24.0);
        } else {
            return vec2<f32>(12.0, 12.0);
        }
    }

    let pom = -lum_c33 / lum_c31;
    if abs(pom) <= 1.0 {
        let pom_deg = acos(pom) * RAD2DEG;
        let sunrise = (90.0 - pom_deg) / 15.0 + 6.0;
        let sunset = (pom_deg - 90.0) / 15.0 + 18.0;
        return vec2<f32>(sunrise, sunset);
    } else if pom < 0.0 {
        return vec2<f32>(0.0, 24.0);
    } else {
        return vec2<f32>(12.0, 12.0);
    }
}

@compute @workgroup_size(64)
fn main(@builtin(global_invocation_id) id: vec3<u32>) {
    // 2D dispatch: pixel_idx = id.y * (dispatch_x * 64) + id.x
    let pixel_idx = id.y * params.dispatch_x * 64u + id.x;
    if pixel_idx >= params.n_pixels {
        return;
    }

    // Skip nodata pixels (0 = DEM nodata, 2 = latitude nodata) — use bitcast to produce
    // NaN (WGSL forbids 0/0 literals)
    if validity[pixel_idx] != 1u {
        glob_rad[pixel_idx] = bitcast<f32>(0x7FC00000u); // quiet NaN
        insol_time[pixel_idx] = bitcast<f32>(0x7FC00000u);
        return;
    }

    let elevation = dem[pixel_idx];
    let slp = slope[pixel_idx];
    let lat = latitude[pixel_idx];
    let decl = params.declination;
    let step_hours = params.step;

    // Compass aspect (degrees clockwise from North) in radians: the shader works in the
    // compass frame throughout (SDR-021 A), no frame conversion and no special case for 0.
    let asp_rad = aspect[pixel_idx] * PI / 180.0;

    // Sunrise/sunset
    let sun_times = sunrise_sunset(lat, decl);
    let sunrise = sun_times.x;
    let sunset = sun_times.y;

    // Sample times (SDR-030 A, as rsun-core first_sample_time / sample_times and GRASS
    // main.c:1385-1392, 1405-1442): the centre of the step interval holding sunrise (or the
    // next one when sunrise is in its second half), then every step until the first sample
    // whose interval reaches past sunset; at least one sample (do-while). Sample k is at
    // t_first + k * step, computed from k (registry radiation.daily_sample_times: t_k = t_1 +
    // (k - 1) step): an f32 running sum t += step drifts from it at steps that are not
    // binary fractions (0.1 h, 1/60 h), and samples at the edges of the day or of the lit
    // period were gained or lost against the CPU (F-C-561).
    let sr_n = floor(sunrise / step_hours);
    var t_first: f32;
    if 0.5 * step_hours < sunrise - sr_n * step_hours {
        t_first = (sr_n + 1.5) * step_hours;
    } else {
        t_first = (sr_n + 0.5) * step_hours;
    }
    var k: u32 = 0u;

    var total_rad: f32 = 0.0;
    var total_insol: f32 = 0.0;
    // Time integration loop: sunrise to sunset
    loop {
        let t = t_first + f32(k) * step_hours;
        let time_angle = (t - 12.0) * HOURANGLE;
        let sun_pos = solar_position(lat, decl, time_angle);
        let solar_alt = sun_pos.x;
        let solar_az = sun_pos.y;

        if solar_alt > 0.0 {
            let s0 = cos_incidence(slp, asp_rad, lat, decl, time_angle);

            if s0 > 0.0 {
                // Direct beam radiation
                let beam_result = brad(s0, solar_alt, elevation, params.linke, params.g_norm_extra);
                let beam = beam_result.x;
                let beam_h = beam_result.y;

                total_rad += step_hours * beam;
                total_insol += step_hours;

                // Diffuse + reflected
                let diff_result = drad(s0, beam_h, solar_alt, solar_az,
                                       slp, asp_rad, params.linke, params.albedo,
                                       params.g_norm_extra);
                total_rad += step_hours * (diff_result.x + diff_result.y);
            } else {
                // In shadow: diffuse only
                let diff_result = drad(0.0, 0.0, solar_alt, solar_az,
                                       slp, asp_rad, params.linke, params.albedo,
                                       params.g_norm_extra);
                total_rad += step_hours * (diff_result.x + diff_result.y);
            }
        }

        if sunset < t + step_hours {
            break;
        }
        k += 1u;
    }

    glob_rad[pixel_idx] = total_rad;
    insol_time[pixel_idx] = total_insol;
}
