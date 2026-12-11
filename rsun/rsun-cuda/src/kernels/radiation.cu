// SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
//
// SPDX-License-Identifier: GPL-2.0-or-later

// CUDA kernel for full-day solar radiation computation with horizon shading.
//
// Port of rsun-core compute_day() + solar.rs + radiation.rs to CUDA.
// Each thread processes one pixel for one day.
//
// Grid: (n_pixels + 255) / 256 blocks
// Block: 256 threads

#define PI 3.14159265358979323846f
#define PI2 (2.0f * PI)
#define HOURANGLE (PI / 12.0f)
#define RAD2DEG (180.0f / PI)

// ---- Solar functions (from solar.rs; the declination and the corrected solar constant are
// day constants computed on the host by rsun-core in f64 and passed as kernel arguments) ----

__device__ void sunrise_sunset(float latitude, float decl, float* rise, float* set) {
    float sin_lat = sinf(latitude);
    float cos_lat = cosf(latitude);
    float cos_decl = cosf(decl);
    float sin_decl = sinf(decl);
    float lum_c31 = cos_lat * cos_decl;
    float lum_c33 = sin_lat * sin_decl;

    if (fabsf(lum_c31) < 1e-4f) {
        if (lum_c33 > 0.0f) { *rise = 0.0f; *set = 24.0f; }
        else { *rise = 12.0f; *set = 12.0f; }
        return;
    }

    float pom = -lum_c33 / lum_c31;
    if (fabsf(pom) <= 1.0f) {
        float pom_deg = acosf(pom) * RAD2DEG;
        *rise = (90.0f - pom_deg) / 15.0f + 6.0f;
        *set = (pom_deg - 90.0f) / 15.0f + 18.0f;
    } else if (pom < 0.0f) {
        *rise = 0.0f; *set = 24.0f;
    } else {
        *rise = 12.0f; *set = 12.0f;
    }
}

// Solar altitude and compass azimuth (0 = North, clockwise) with geographic latitude and
// declination; lum_ly is the south component, so the north component is -lum_ly (SDR-021 A,
// as rsun-core solar::solar_position).
__device__ void solar_position(float latitude, float decl, float time_angle,
                                float* solar_alt, float* solar_az) {
    float sin_lat = sinf(latitude);
    float cos_lat = cosf(latitude);
    float cos_decl = cosf(decl);
    float sin_decl = sinf(decl);

    float lum_c11 = sin_lat * cos_decl;
    float lum_c13 = -cos_lat * sin_decl;
    float lum_c22 = cos_decl;
    float lum_c31 = cos_lat * cos_decl;
    float lum_c33 = sin_lat * sin_decl;

    float cos_time = cosf(time_angle);
    float sin_time = sinf(time_angle);

    float lum_lx = -lum_c22 * sin_time;          // east
    float lum_ly = lum_c11 * cos_time + lum_c13; // south
    float sin_solar_alt = lum_c31 * cos_time + lum_c33;

    *solar_alt = asinf(fminf(fmaxf(sin_solar_alt, -1.0f), 1.0f));

    float north = -lum_ly;
    float pom = sqrtf(lum_lx * lum_lx + north * north);
    if (pom > 1e-4f) {
        float az = acosf(fminf(fmaxf(north / pom, -1.0f), 1.0f));
        if (lum_lx < 0.0f) az = PI2 - az;
        *solar_az = az;
    } else {
        *solar_az = 0.0f;
    }
}

// ---- Radiation functions (from radiation.rs) ----

__device__ void brad(float s0, float solar_alt, float elevation, float linke,
                     float cbh, float g_norm_extra,
                     float* beam_tilted, float* beam_h) {
    if (s0 <= 0.0f || solar_alt <= 0.0f) {
        *beam_tilted = 0.0f; *beam_h = 0.0f; return;
    }

    float sin_solar_alt = sinf(solar_alt);

    // Atmospheric refraction
    float temp1 = 0.1594f + solar_alt * (1.123f + 0.065656f * solar_alt);
    float temp2 = 1.0f + solar_alt * (28.9344f + 277.3971f * solar_alt);
    float drefract = 0.061359f * temp1 / temp2;
    float h0refract = solar_alt + drefract;

    // Elevation correction
    float elevation_corr = expf(-elevation / 8434.5f);

    // Optical air mass (Kasten & Young 1989)
    float optical_air_mass = elevation_corr /
        (sinf(h0refract) + 0.50572f * powf(h0refract * RAD2DEG + 6.07995f, -1.6364f));

    // Rayleigh optical thickness
    float air_mass_2_linke = 0.8662f * linke;
    float rayl;
    if (optical_air_mass <= 20.0f) {
        rayl = 1.0f / (6.6296f + optical_air_mass *
            (1.7513f + optical_air_mass *
                (-0.1202f + optical_air_mass * (0.0065f - optical_air_mass * 0.00013f))));
    } else {
        rayl = 1.0f / (10.4f + 0.718f * optical_air_mass);
    }

    *beam_h = cbh * g_norm_extra * sin_solar_alt *
              expf(-rayl * optical_air_mass * air_mass_2_linke);
    *beam_tilted = (*beam_h) * s0 / sin_solar_alt;
}

__device__ void drad(float s0, float beam_h_val, float solar_alt, float solar_azimuth,
                     float slope, float aspect, float linke, float albedo,
                     float cdh, float g_norm_extra,
                     float* diffuse, float* reflected) {
    float sin_solar_alt = sinf(solar_alt);
    float cos_slope = cosf(slope);
    float sin_slope = sinf(slope);

    // Diffuse transmission (Suri model)
    float tn = -0.015843f + linke * (0.030543f + 0.0003797f * linke);
    float a1b = 0.26463f + linke * (-0.061581f + 0.0031408f * linke);
    float a1 = (a1b * tn < 0.0022f) ? (0.0022f / tn) : a1b;
    float a2 = 2.04020f + linke * (0.018945f - 0.011161f * linke);
    float a3 = -1.3025f + linke * (0.039231f + 0.0085079f * linke);

    float fd = a1 + a2 * sin_solar_alt + a3 * sin_solar_alt * sin_solar_alt;
    float dh = cdh * g_norm_extra * fd * tn;
    float gh = beam_h_val + dh;

    if (slope == 0.0f) {  // flat: slope exactly 0 (SDR-021 A)
        *diffuse = dh; *reflected = 0.0f; return;
    }

    float kb = beam_h_val / (g_norm_extra * sin_solar_alt);
    float r_sky = (1.0f + cos_slope) / 2.0f;

    float a_ln = solar_azimuth - aspect;
    if (a_ln > PI) a_ln -= PI2;
    else if (a_ln < -PI) a_ln += PI2;

    float half_slope = 0.5f * slope;
    float fg = sin_slope - slope * cos_slope - PI * sinf(half_slope) * sinf(half_slope);

    float fx;
    if (s0 <= 0.0f) {
        fx = r_sky + fg * 0.252271f;
    } else if (solar_alt >= 0.1f) {
        fx = ((0.00263f - kb * (0.712f + 0.6883f * kb)) * fg + r_sky) * (1.0f - kb)
             + kb * s0 / sin_solar_alt;
    } else {
        fx = ((0.00263f - 0.712f * kb - 0.6883f * kb * kb) * fg + r_sky) * (1.0f - kb)
             + kb * sin_slope * cosf(a_ln) / (0.1f - 0.008f * solar_alt);
    }

    *diffuse = dh * fx;
    *reflected = albedo * gh * (1.0f - cos_slope) / 2.0f;
}

// Cosine of incidence: dot product of the surface normal (slope, compass aspect) and the sun
// vector (SDR-021 A; rsun-core radiation::cos_incidence). No inverse trigonometry and no
// 12-hour-shift branch, so cardinal aspects are exact in f32 too.
__device__ float cos_incidence(float slope, float aspect, float latitude,
                                float decl, float time_angle) {
    float sin_lat = sinf(latitude), cos_lat = cosf(latitude);
    float sin_g = sinf(slope), cos_g = cosf(slope);
    float sin_a = sinf(aspect), cos_a = cosf(aspect);
    float sin_lat_eq = sin_lat * cos_g + cos_lat * sin_g * cos_a;
    float p = sin_g * sin_a;
    float q = cos_lat * cos_g - sin_lat * sin_g * cos_a;
    return sin_lat_eq * sinf(decl) + cosf(decl) * (q * cosf(time_angle) - p * sinf(time_angle));
}

// ---- Horizon interpolation ----

__device__ float horizon_interpolate(const float* angles, int n_directions,
                                      float azimuth) {
    float az = fmodf(fmodf(azimuth, PI2) + PI2, PI2);
    float step = PI2 / (float)n_directions;
    float idx_f = az / step;
    int i0 = ((int)floorf(idx_f)) % n_directions;
    int i1 = (i0 + 1) % n_directions;
    float t = idx_f - floorf(idx_f);
    return angles[i0] + t * (angles[i1] - angles[i0]);
}

// ---- Main radiation kernel ----

extern "C" __global__ void compute_day_radiation(
    const float* __restrict__ dem,           // elevation [n_pixels]
    const float* __restrict__ slope_grid,    // slope in radians [n_pixels]
    const float* __restrict__ aspect_grid,   // compass aspect, degrees CW from N [n_pixels]
    const float* __restrict__ lat_grid,      // latitude in radians [n_pixels]
    const int*   __restrict__ validity,      // 1=valid, 0=nodata [n_pixels]
    const float* __restrict__ horizons,      // horizon angles [n_pixels * n_directions] (or NULL)
    float* __restrict__ glob_rad,            // output: global radiation Wh/m² [n_pixels]
    float* __restrict__ insol_time,          // output: insolation hours [n_pixels]
    int n_pixels,
    float step_h,        // time step in hours
    float linke,
    float albedo_val,
    int n_directions,     // horizon directions (0 = no horizon shading)
    float decl_rad,       // declination of the day (rsun_core::solar::declination)
    float g_norm_extra    // corrected solar constant (rsun_core::solar::corrected_solar_constant)
) {
    int pixel_idx = blockIdx.x * blockDim.x + threadIdx.x;
    if (pixel_idx >= n_pixels) return;

    if (!validity[pixel_idx]) {
        glob_rad[pixel_idx] = nanf("");
        insol_time[pixel_idx] = nanf("");
        return;
    }

    float lat = lat_grid[pixel_idx];
    float elev = dem[pixel_idx];
    float slope_rad = slope_grid[pixel_idx];

    // Compass aspect (degrees clockwise from North) in radians: the kernel works in the
    // compass frame throughout (SDR-021 A), no frame conversion and no special case for 0.
    float aspect_rad = aspect_grid[pixel_idx] * (PI / 180.0f);

    // Sunrise/sunset
    float sunrise_h, sunset_h;
    sunrise_sunset(lat, decl_rad, &sunrise_h, &sunset_h);

    // Sample times (SDR-030 A, as rsun-core first_sample_time / sample_times and GRASS
    // main.c:1385-1392, 1405-1442): the centre of the step interval holding sunrise (or the
    // next one when sunrise is in its second half), then every step until the first sample
    // whose interval reaches past sunset; at least one sample. Sample k is at
    // t_first + k * step, computed from k (registry radiation.daily_sample_times: t_k = t_1 +
    // (k - 1) step): an f32 running sum t += step drifts from it at steps that are not
    // binary fractions (0.1 h, 1/60 h), and samples at the edges of the day or of the lit
    // period were gained or lost against the CPU (F-C-561).
    float sr_n = floorf(sunrise_h / step_h);
    float t_first = (0.5f * step_h < sunrise_h - sr_n * step_h) ? (sr_n + 1.5f) * step_h
                                                                 : (sr_n + 0.5f) * step_h;

    // Pointer to this pixel's horizon angles (if available)
    const float* my_horizons = (n_directions > 0) ?
        &horizons[(long long)pixel_idx * n_directions] : NULL;  // 64-bit: n_pixels * n_dirs can pass 2^31

    float glob_acc = 0.0f;
    float insol_acc = 0.0f;

    for (int k = 0;; ++k) {
        float t = t_first + (float)k * step_h;
        float time_angle = (t - 12.0f) * HOURANGLE;
        float solar_alt, solar_az;
        solar_position(lat, decl_rad, time_angle, &solar_alt, &solar_az);

        if (solar_alt > 0.0f) {
            // Shadow check via horizon interpolation
            int shadowed = 0;
            if (my_horizons != NULL) {
                float horizon_alt = horizon_interpolate(my_horizons, n_directions, solar_az);
                // strictly below the horizon, as GRASS (rsunlib.c:361; SDR-021 A)
                shadowed = (horizon_alt > solar_alt) ? 1 : 0;
            }

            float s0 = cos_incidence(slope_rad, aspect_rad, lat, decl_rad, time_angle);

            float beam_contrib;
            if (!shadowed && s0 > 0.0f) {
                float beam_t, beam_h_val;
                brad(s0, solar_alt, elev, linke, 1.0f, g_norm_extra, &beam_t, &beam_h_val);

                float diff_t, refl_t;
                drad(s0, beam_h_val, solar_alt, solar_az, slope_rad, aspect_rad,
                     linke, albedo_val, 1.0f, g_norm_extra, &diff_t, &refl_t);

                beam_contrib = beam_t + diff_t + refl_t;
            } else {
                // Diffuse + reflected even when shadowed
                float diff_t, refl_t;
                drad(0.0f, 0.0f, solar_alt, solar_az, slope_rad, aspect_rad,
                     linke, albedo_val, 1.0f, g_norm_extra, &diff_t, &refl_t);
                beam_contrib = diff_t + refl_t;
            }

            glob_acc += beam_contrib * step_h;

            if (!shadowed && s0 > 0.0f) {
                insol_acc += step_h;
            }
        }

        if (sunset_h < t + step_h) break;
    }

    glob_rad[pixel_idx] = glob_acc;
    insol_time[pixel_idx] = insol_acc;
}
