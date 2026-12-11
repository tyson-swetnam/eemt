# rsun — Rust Solar Radiation Toolkit

A Rust port of [GRASS GIS r.sun](https://grass.osgeo.org/grass-stable/manuals/r.sun.html), the ESRA clear-sky solar radiation model (Hofierka & Suri, 2002). Computes global solar radiation and sunshine duration on arbitrary terrain from a Digital Elevation Model (DEM).

## Overview

`rsun` implements the r.sun clear-sky model of GRASS `rsunlib.c` / `main.c` (beam, diffuse and
ground-reflected irradiance, daily sums, insolation time). It is checked against GRASS GIS
8.5.0 on synthetic fixtures and on `sol/examples/mcn_10m.tif` (see [Validation](#validation));
it is not a byte-for-byte copy of r.sun. Known differences: horizons are pre-computed in a
fixed number of directions and interpolated, which corresponds to r.sun with r.horizon maps,
not to r.sun's default line-of-sight test at the exact solar azimuth (the two GRASS modes
differ from each other by as much as rsun differs from the line of sight); rsun marches in
grid directions, r.horizon in true-north directions; and the GPU back ends compute in single
precision.

- **Parallel by default**: Rayon over all pixels
- **GPU back ends**: CUDA (`rsun-cuda`, NVRTC) and wgpu compute shaders (`rsun-gpu`, WGSL)
- **Multi-target**: CLI binary, Python wheel, WebAssembly module
- **No GRASS dependency**: reads and writes GeoTIFF through GDAL

## Architecture

Six-crate Cargo workspace:

```
rsun/
├── rsun-core/     CPU reference library (solar, radiation, horizon, terrain, I/O)
├── rsun-cli/      Command-line binary with compute/terrain/info subcommands
├── rsun-gpu/      wgpu compute shaders (WGSL): radiation without shading, horizons
├── rsun-cuda/     CUDA kernels (NVRTC at run time): radiation with shading, horizons
├── rsun-py/       Python bindings via PyO3 + maturin (numpy arrays)
└── rsun-wasm/     WebAssembly module for browser demos (CPU-only, <1M pixels)
```

### Conventions (SDR-021, SDR-030, SDR-037; the same in CPU, WGSL and CUDA)

- **One direction frame**: terrain aspect, solar azimuth and horizon directions are compass
  azimuths, 0 = North, clockwise. Aspect is `atan2(-p, -q)` with `p = dz/dx` (east) and
  `q = dz/dy` (north), Horn's gradient; flat cells are flagged by slope 0.
- **Incidence**: the dot product of the surface normal and the sun vector (no 12-hour-shift
  branch), with geographic latitude and declination.
- **Daily sums**: samples at the centres of the step intervals as r.sun does (first sample
  `(floor(t_sr/Δt) + 1/2) Δt`, or the next centre when sunrise is in the second half of the
  interval), each weighted by the step; the step is in decimal hours.
- **Shading**: a sample is shaded when the interpolated horizon is strictly above the sun.
  Horizons use r.horizon's sampling (SDR-037 A): the ray's positions rounded to the
  nearest cell (a position exactly between two cells goes away from the pixel east-west and
  towards it north-south, as r.horizon resolves it), the cell-centre distance of every
  sampled cell, the Earth-curvature drop `L²/(2R)`, nodata cells never obstruct, march to
  the grid edge. Unlike r.horizon, rsun does not turn its directions to true north and has
  no search-length limit.
- **Defaults**: step 0.5 h, Linke turbidity 1.9 (SDR-069), albedo 0.2, solar constant
  1367 W m⁻².

### Core Modules (`rsun-core/src/`)

| Module | Purpose |
|--------|---------|
| `lib.rs` | `irradiance_at` (one sample), `sample_times`, `cell_day`, `compute_day`, `check_inputs` |
| `solar.rs` | Declination, sunrise/sunset, solar altitude and compass azimuth |
| `radiation.rs` | Beam, diffuse, reflected irradiance; cosine of incidence |
| `horizon.rs` | Ray-marched horizons (r.horizon semantics), interpolation, shadow test |
| `terrain.rs` | Slope and compass aspect via Horn's method |
| `io.rs` | GeoTIFF read/write via GDAL, coordinate reprojection (behind `io` feature) |
| `types.rs` | `Grid`, `SolarParams` (with `validate`), `DayResult`, `GeoTransform` |

## Build Instructions

### Prerequisites

- Rust 1.85 or newer; `rust-toolchain.toml` pins the tested 1.100.0 (rustup installs it)
- GDAL development libraries, libclang and pkg-config (for the CLI, Python and `io` feature)
- For CUDA at run time: an NVIDIA driver (libcuda) and NVRTC 12.x (libnvrtc)

```bash
cargo build --release --bin rsun                 # CLI, with CUDA support compiled in
cargo build --release --bin rsun --no-default-features   # CLI without CUDA
cargo build -p rsun-core                         # core library only (no GDAL)
cd rsun-py && pip install maturin==1.16.0 && maturin develop --release   # Python (or see Testing)
cargo build -p rsun-wasm --target wasm32-unknown-unknown --profile wasm-release
```

## Usage

### CLI

```bash
# Single day; the step is in decimal hours (15 minutes = 0.25)
rsun compute --dem dem.tif --day 172 --step 0.25 \
    --glob-rad glob_rad_172.tif --insol-time insol_172.tif

# Full year with 36-direction terrain shading and complete-month sums
rsun compute --dem dem.tif --day all --horizons 36 --output-dir results/ --monthly-sums

# Choose the back end: auto (CUDA, else wgpu, else CPU), cpu, cuda[:N], wgpu[:N]
rsun compute --dem dem.tif --day 172 --gpu cpu --glob-rad output.tif

rsun terrain --dem dem.tif --slope-out slope.tif --aspect-out aspect.tif
rsun info
```

The back end used is printed and written to every output raster's `RSUN_BACKEND` metadata
item. Invalid parameters (step outside (0, 1] h on the CLI, Linke outside [1, 8], albedo
outside [0, 1], day outside 1..366) are errors.

The DEM must be a north-up GeoTIFF (no rotation, row 0 at the northern edge) in a projected
CRS whose unit is the metre, with elevations in metres: Horn's slope and the horizon march
divide elevation differences by the cell size. A geographic CRS (cell size in degrees), a
projected CRS in feet, Web Mercator (EPSG:3857 and its aliases: its metres grow as
1/cos(latitude), so they are not ground metres), any other projected CRS whose point scale
factor at the DEM's centre or corners differs from 1 by more than 1 % (World Mercator
EPSG:3395, other Mercator variants and Plate Carree away from the equator, UTM far outside
its zone; CONUS Albers EPSG:5070 passes between about 26 N and 48 N; the Daymet Lambert
conformal conic grid, standard parallels 25 N and 60 N, has a scale factor of 0.9615 at
35.8 N and is refused across most of North America), a raster without a CRS, and a south-up
or rotated raster are errors; reproject or warp the DEM first (e.g.
`gdalwarp -t_srs EPSG:<UTM zone>`). The 1 % limit is checked at the centre cell and the
four corner cells, so a DEM that spans many degrees of latitude in a conic or Albers CRS can
be refused although its centre is true to scale. The GRASS r.sun engine of the EEMT
pipeline reads cell sizes in CRS units and accepts these DEMs, so a DEM refused here runs
with `sol/sol/run-workflow --engine makeflow` but not with `--engine gpu`: warp it to UTM
for either engine. Elevations declared in another unit than the metre (a
vertical CRS in feet such as EPSG:26913+6360, `+vunits=us-ft`, or a band unit type such as
"US survey foot") are errors too: convert them to metres first. A DEM in feet that declares
no unit cannot be detected. The same holds for `rsun.compute_day_from_file` in Python
(`ValueError` / `OSError`).

### Python

```python
import numpy as np
import rsun

# From file (requires GDAL); cell size and latitude come from the GeoTIFF
result = rsun.compute_day_from_file("dem.tif", day=172, step=0.25)
print(result.backend, np.nanmean(result.glob_rad))

# From numpy arrays: the cell size is required (keyword-only)
dem = np.full((100, 100), 2500.0, dtype=np.float32)
lat = np.full_like(dem, np.radians(40.0))
lon = np.full_like(dem, np.radians(-105.0))
result = rsun.compute_day(dem, lat, lon, 172, ew_res=10.0, ns_res=10.0, step=0.25)

slope, aspect = rsun.compute_terrain(dem, ew_res=10.0, ns_res=10.0)
print(rsun.gpu_info())
```

Latitudes are radians: a finite latitude outside [-pi/2, pi/2] (for example one in degrees)
raises `ValueError`, and NaN marks a nodata cell. The functions release the GIL while they compute, so Python threads can run several days at
once. With `gpu=True` the process keeps one wgpu device, and its GPU computations run one at
a time (wgpu's error scopes belong to the device, not to the thread).

### WebAssembly (JavaScript)

```javascript
import init, { compute_day } from './rsun_wasm.js';
await init();
const dem = new Float32Array(2500).fill(2500.0);   // 50 x 50 cells of 10 m
// (dem, rows, cols, lat [rad], lon [rad], day, step [h], ew_res [m], ns_res [m]);
// throws an Error on invalid input
const result = compute_day(dem, 50, 50, 0.6981, -1.8326, 172, 0.5, 10.0, 10.0);
```

## Parameters

| Parameter | Default | Range | Description |
|-----------|---------|-------|-------------|
| `day` | — | 1–366 | Day of year |
| `step` | 0.5 | (0, 24] h; CLI (0, 1] h | Time step in decimal hours |
| `linke` | 1.9 | 1.0–8.0 | Linke turbidity factor (SDR-069) |
| `albedo` | 0.2 | 0.0–1.0 | Surface reflectance |
| `solar_constant` | 1367.0 | > 0 | Extraterrestrial irradiance [W/m²] |

## Validation

- `rsun-core/tests/grass_fixture_tests.rs` rebuilds the synthetic fixtures of
  `tests/fixtures/grass/` (30-degree planes facing N/E/S/W; plains with a 150 m wall on one
  side; SHA-256 checked) and compares with GRASS 8.5.0: r.slope.aspect slope and aspect,
  r.sun mode 1 incidence angle, beam and global irradiance at 09/12/15 h on days 80, 172 and
  355 (36 cases, within 0.005 W m⁻²), the 60 noon shadow decisions at the wall probes, and
  daily totals of r.sun `-p` on the planes (these totals are copied from the S1 run with
  GRASS 8.3.2 recorded in `equations/decisions.toml`, not read from the fixture JSON). The
  wall probes are at noon only, so cast
  shadows away from noon are compared with GRASS only through `mcn_10m` below.
- `rsun-core/tests/refvec_tests.rs` checks every rsun function that has a registry row against
  the reference vectors computed from the Lean kernels (`equations/refvec/`).
- `rsun-cli/tests/backend_parity.rs` (needs an NVIDIA GPU, `RSUN_GPU_TESTS=1`) compares CPU,
  WGSL and CUDA on the fixture planes and `sol/examples/mcn_10m.tif` for days 1, 80, 172,
  266 and 355: horizon angles and daily global irradiation and insolation time.
- `scripts/compare_horizons_grass.sh` compares the horizons with GRASS r.horizon (SDR-037 A,
  tolerance 1/300 rad). On `mcn_10m`, 36 directions, the share of cells differing by more
  than 1/300 rad (median difference 0 in every direction):

  | r.horizon run on | all 36 | 30° family (8) | cardinal (4) | other (24) |
  |---|---|---|---|---|
  | the DEM's CRS (UTM 13N; true north +0.95° from grid north) | 0.167 | 0.366 | 0.054 | 0.120 |
  | the same cells in a Mercator CRS (no meridian convergence) | 0.013 | 0.008 | 0.000 | 0.016 |

  So most of the difference in the DEM's own CRS is r.horizon's true-north rotation (which
  also decides the side of half-cell positions, hence the 30° family there). The residual
  without it was not separated further; r.horizon differs from rsun in accumulating its
  positions in floating point, in tilting its directions slightly towards east-west on the
  ellipsoid, and in stopping where terrain could no longer rise 0.5° above the horizon.
- `scripts/compare_radiation_grass.sh` compares daily totals with GRASS r.sun on `mcn_10m`
  (47,112 cells; days 1, 80, 172, 266, 355; step 0.25 h; Linke 1.9; albedo 0.2):

  | rsun | GRASS r.sun | means (rsun / GRASS), Wh m⁻² | rel. difference median, p99 | insolation > 0.26 h apart |
  |---|---|---|---|---|
  | no horizons | `-p` | equal within 0.01 | ≤ 4.1e-6, ≤ 3.4e-5 | 0 cells |
  | 36 horizons | r.horizon maps, 10° | d1 3103 / 3096, d172 9313 / 9313, d355 3036 / 3028 | ≤ 6.2e-6, 0.019-0.43 | 3.0-15.2 % |
  | 36 horizons | line of sight (default) | d1 3103 / 3164, d172 9313 / 9363, d355 3036 / 3094 | 1.5e-6 to 7.6e-3, 0.084-0.45 | 27.7-39.1 % |

  rsun agrees with GRASS's horizon-map mode (the residual follows the horizon differences
  above and r.sun's 1/150 rad storage of horizon maps), not with its default line-of-sight
  mode, which is 0.5-2 % brighter than both. GRASS's own two modes differ as much (means
  +0.5 to +2.2 %, insolation > 0.26 h apart on 29-36 % of the cells); matching the line of
  sight would need SDR-037 option C, which is not approved.
## Formal Verification

The equations rsun implements are defined as Lean 4 kernels in `lean4-verification/`; the
proofs, their audit (which theorems depend on `sorry`) and the reference vectors are
generated there (see `equations/`). rsun links to them through `refvec_tests.rs`, which
evaluates rsun on the vector inputs; a passing row means rsun computes the kernel's numbers,
not that a property of rsun was proved.

## Testing

```bash
cargo test -p rsun-core                    # unit, refvec and GRASS fixture tests
cargo test -p rsun-core --features io      # + GeoTIFF I/O (mcn_10m)
eval "$(scripts/fetch_gordon_gulch_dem.sh)"  # Gordon Gulch DEM (SHA-256 checked) ...
cargo test -p rsun-core --features io      # ... then its tests run instead of skipping
cargo test -p rsun-cli                     # CLI (with and without --no-default-features)
RSUN_GPU_TESTS=1 cargo test -p rsun-gpu -p rsun-cli   # on a GPU host
RSUN_GPU_TESTS=1 VK_ICD_FILENAMES=/usr/share/vulkan/icd.d/lvp_icd.x86_64.json \
    cargo test -p rsun-gpu                             # wgpu on Mesa lavapipe (CPU), as CI does
RSUN_GPU_TESTS=1 RSUN_CUDA_LARGE_TESTS=1 cargo test --release -p rsun-cuda \
    --test large_index_tests                           # > 2^31 horizon values; ~11 GB GPU memory
# Python, as the CI job does: build tools from the hashed lock, then the wheel and its tests
python -m venv .venv && .venv/bin/pip install --require-hashes --no-deps -r rsun-py/requirements-ci.txt
.venv/bin/maturin build --release --locked --auditwheel skip -m rsun-py/Cargo.toml -i .venv/bin/python -o dist
.venv/bin/pip install --no-deps dist/rsun-*.whl && (cd rsun-py/tests && ../../.venv/bin/python -m pytest .)
(cd .. && scripts/locks/refresh.sh pip)  # after editing rsun-py/requirements-ci.in: regenerates the lock and scripts/locks/inputs.sha256
# Against GRASS 8.5.0 (Docker; RSUN_RUST_IMAGE has the toolchain and GDAL):
scripts/compare_horizons_grass.sh /tmp/hz    # r.horizon, mcn_10m
scripts/compare_radiation_grass.sh /tmp/rad  # r.sun -p, horizon maps, line of sight
```

## References

- Hofierka, J. & Suri, M. (2002). The solar radiation model for Open Source GIS: implementation and applications. *Proceedings of the Open Source GIS - GRASS Users Conference*.
- Kasten, F. & Young, A.T. (1989). Revised optical air mass tables and approximation formula. *Applied Optics*, 28(22), 4735–4738.
- Jenco, M. (1992). Distribution of direct solar radiation on georelief and its modelling by means of complex digital model of terrain. *Geograficky Casopis*, 44, 342–355.

## License

GPL-2.0-or-later (consistent with GRASS GIS)
