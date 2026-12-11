// SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
//
// SPDX-License-Identifier: GPL-2.0-or-later

// CUDA kernel for horizon angle computation via ray-marching.
//
// Each thread processes one pixel for one azimuth direction; the host launches the kernel
// once per direction with a 1-D grid of (n_pixels + 255) / 256 blocks of 256 threads.
//
// Output layout: angles[pixel_idx * n_directions + dir_idx]
//
// The march is rsun-core's horizon::march_pixel (r.horizon semantics, SDR-037 A): step k of
// the direction is at (col + k dcol, row + k drow), with (dcol, drow) computed on the host in
// f64 and rounded to f32 (horizon::march_steps), the offset k d rounded to the nearest cell
// as horizon::cell_offset does (exact half-cell ties away from the pixel along columns,
// towards it along rows; the fused multiply-add residual decides whether an f32 product
// that rounded onto a half was a tie); a sampled cell contributes at the distance
// between the cell centres, with the Earth-curvature drop L^2 / (2R); nodata cells never
// obstruct; a nodata pixel gets 0.

#define EARTH_RADIUS_M 6371000.0f

// horizon::cell_offset in f32: the nearest whole-cell offset of k * d, ties away from the
// pixel when `away`, towards it otherwise. o = k d rounded; e = k d - o exactly (fmaf), so
// a rounded product that lands on a half is a tie only when e == 0.
__device__ __forceinline__ float cell_offset(float fk, float d, bool away) {
    float o = fk * d;
    float e = fmaf(fk, d, -o);
    float fl = floorf(o);
    float fr = o - fl;
    if (fr > 0.5f) return fl + 1.0f;
    if (fr < 0.5f) return fl;
    if (e != 0.0f) return e > 0.0f ? fl + 1.0f : fl;
    return ((o > 0.0f) == away) ? fl + 1.0f : fl;
}

extern "C" __global__ void compute_horizon(
    const float* __restrict__ dem,        // elevation [rows * cols]
    const int* __restrict__ validity,     // 1 = valid, 0 = nodata [rows * cols]
    float* __restrict__ angles,           // output horizon angles [n_pixels * n_directions]
    int rows,
    int cols,
    int n_directions,
    int direction_idx,
    float ew_res,
    float ns_res,
    float dcol,                           // columns per march step (east positive)
    float drow                            // rows per march step (south positive)
) {
    long long pixel_idx = (long long)blockIdx.x * blockDim.x + threadIdx.x;
    long long n_pixels = (long long)rows * cols;

    if (pixel_idx >= n_pixels) return;
    long long out_idx = pixel_idx * n_directions + direction_idx;

    if (!validity[pixel_idx]) {
        angles[out_idx] = 0.0f;
        return;
    }

    int row = (int)(pixel_idx / cols);
    int col = (int)(pixel_idx % cols);
    float z0 = dem[pixel_idx];

    float tan_max = 0.0f;
    for (int k = 1;; ++k) {
        float fk = (float)k;
        float c = (float)col + cell_offset(fk, dcol, true);
        float r = (float)row + cell_offset(fk, drow, false);
        // !(x >= 0) also ends the march on NaN (a NaN step never leaves the grid otherwise;
        // the host refuses such steps, F-C-560).
        if (!(r >= 0.0f) || r >= (float)rows || !(c >= 0.0f) || c >= (float)cols) break;
        int ri = (int)r, ci = (int)c;
        if (ri == row && ci == col) continue;
        long long idx = (long long)ri * cols + ci;
        if (!validity[idx]) continue;
        float dx = (c - (float)col) * ew_res;
        float dy = (r - (float)row) * ns_res;
        float l = sqrtf(dx * dx + dy * dy);
        float t = (dem[idx] - z0 - l * l / (2.0f * EARTH_RADIUS_M)) / l;
        if (tan_max < t) tan_max = t;
    }

    angles[out_idx] = atanf(tan_max);
}
