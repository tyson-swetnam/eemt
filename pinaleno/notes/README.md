# Pinaleño Mountains EEMT Project

Effective Energy & Mass Transfer modeling for the Pinaleño + Santa Teresa Mountains
(Graham County, southeast Arizona).

## Study Area

- **Bounding box (WGS84):** 32.50–33.15 N, -110.40 to -109.75 W
- **Area:** ~62 km × 73 km (UTM 12N: 6147 × 7259 px @ 10 m)
- **Elevation:** 785–3264 m (Mt Graham summit at 3267 m USGS, 3263 m in DEM)
- **Sub-ranges:**
  - Pinaleño Mountains (Mt Graham, Heliograph Peak, sky islands)
  - Santa Teresa Mountains (NW extension)

## Data locations

Every script takes its paths from the environment; nothing is tied to one machine.
Set `PINALENO_ROOT` to the data root (or each `EEMT_*` variable, see
`scripts/_pinaleno_env.sh`):

| Asset | Path under `$PINALENO_ROOT` |
|---|---|
| 10 m DEM | `dem/pinaleno_dem_10m.tif` |
| 1 m lidar DEM (staged) | `lidar_1m/` |
| Daymet V4 R1 (`{var}_{year}.nc`; `elevation.nc` only if staged, see step 3) | `daymet/daily/` |
| r.sun outputs (pipeline layout) | `solar/10m/dem/` |
| EEMT outputs, one directory per year | `eemt/<year>/` |
| TWI | `eemt/inputs/twi.tif` |

## Why 10 m and not 1 m

1 m lidar at full mountain-range extent needs about 100 GB of free space. The 1 m
download script is staged (`scripts/download_dem_1m_lidar.sh`) and checks the free
space before it starts.

## Pipeline steps

Script paths are relative to `pinaleno/`.

1. `scripts/download_dem_10m.sh` — USGS 3DEP 1/3 arc-second mosaic → UTM 12N COG
   (stops if a tile fails).
2. `scripts/download_dem_1m_lidar.sh` — staged for a future 1 m run.
3. `scripts/download_pinaleno_daymet.py --dem $PINALENO_ROOT/dem/pinaleno_dem_10m.tif
   --out-dir $PINALENO_ROOT/daymet/daily --start-year 1980 --end-year 2024` — Daymet
   via `eemt_workflow.daymet` (window from the DEM boundary in the Daymet LCC, fixed
   1000 m grid, coordinates checked). The Pinaleno window (about 5800 cells) is more
   than the 121 cells the public single-pixel service serves, so the download uses the
   NASA Earthdata backend (needs `EARTHDATA_TOKEN` or a netrc entry), whose files
   carry **no `elevation.nc`**; the script says so before it starts.
   The year CLI's default reference elevation is the Daymet cell elevation
   (`--zref-source daymet`, SDR-046 A), read from `elevation.nc`. Without that file
   every year stops at once (exit 4) and names the two ways out: stage an
   `elevation.nc` covering the DEM, or run with `EEMT_ZREF_SOURCE=dem-block-mean`
   (the DEM averaged over each Daymet cell, SDR-046 option B: an explicit fallback,
   not the approved option). Which source the large windows should use is an open
   owner decision (finding F-C-545).
4. `scripts/run_pinaleno_solar.sh` — 365 daily r.sun runs at step 0.25 h (15 min),
   Linke 1.9: terrain (beam + diffuse, shadows) and flat surface, monthly sums for
   non-leap and Daymet leap years, provenance record (the repository's
   `scripts/run_seaz_solar.sh`).
5. `scripts/precompute_twi.sh` — wetness index (GRASS r.watershed MFD, specific
   catchment area, true slope tangent; `python -m eemt_workflow.twi`).
6. `scripts/run_pinaleno_eemt.sh` (or `pinaleno_dispatcher.sh` on a shared host) —
   EEMT for each year with `scripts/eemt_pinaleno_year.py` over
   `eemt_workflow.drivers` with the canonical `eemt_core` formulas. The runners use
   the monthly basis by default (SDR-015 C, the published basis); `EEMT_MODE=daily`
   selects the daily basis (results differ: on mcn_10m 2020 the annual mean
   EEMT_Trad is 4.62 monthly vs 7.47 daily MJ m-2 yr-1). Called directly, the year
   CLI defaults to `--mode daily`.
   `run_pinaleno_eemt_all.sh` and `run_pinaleno_eemt_streaming.sh` are the same
   runner under their former names. Both the runner and the dispatcher pass
   `EEMT_ZREF_SOURCE` (as `--zref-source`) and `EEMT_EXTRA_ARGS` to the year CLI.
   The year CLI also refuses (exit 4) a DEM that is not in a projected CRS in metres
   and Daymet or `elevation.nc` files that do not cover every valid DEM cell.

Each EEMT year writes `eemt/<year>/eemt/EEMT_{Trad,Topo}_{mon}_{year}.tif`,
`monthly_stats_<year>.csv`, `eemt_report_<year>.txt` and
`eemt_provenance_<year>.json`. A year directory made by other code or parameters is
refused, not mixed: start a new output root after any change of code or settings.
Outputs from before the 2026 validation (step = 15 h r.sun, legacy formulas) must not
be reused.
