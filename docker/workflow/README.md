# EEMT workflow image

`eemt:<version>` (version in [`docker/VERSION`](../VERSION)) runs the solar and full EEMT
pipelines of the `eemt` package (`eemt-workflow solar|eemt`, `src/eemt_workflow/`): GRASS
GIS, GDAL, CCTools (Makeflow, Work Queue) and Python, all from conda-forge, installed from a
lock file in which every package is pinned by URL and sha256.
This directory replaces `docker/ubuntu/24.04/` (image `eemt:ubuntu24.04`).

| Component | Version |
|---|---|
| Python | 3.14.10 |
| GRASS GIS | 8.5.0 (`GISBASE=/opt/eemt/env/lib/grass85`) |
| GDAL / PROJ / GEOS | 3.12.3 / 9.7.1 / 3.14.1 |
| CCTools (`ndcctools`) | 7.17.6 |
| numpy / netCDF4 | 2.5.4 / 1.7.4 |
| Runtime base | `ubuntu:26.04`, pinned by digest, no apt packages added |

GDAL is held at 3.12.3 and PROJ at 9.7.1 by the conda-forge `grass 8.5.0` build, which
requires `libgdal-core >=3.12.3,<3.13` and `proj >=9.7.1,<9.8`.

## Build

From the repository root:

```bash
docker/build.sh                     # -> eemt:<docker/VERSION>, no other tag
docker/build.sh --no-cache --pull   # clean rebuild
```

`docker/build.sh` only builds this image and only applies the `eemt:<version>` tag (set
`EEMT_IMAGE_NAME` to change the repository part). The build fails if:

- the installed packages are not exactly the `name-version-build` set of `conda-lock.yml`
  (`scripts/locks/assert-conda-env.sh`, run after the install and again in the runtime
  stage), or a package hash does not match (micromamba checks every sha256);
- the static `ENV` in the Dockerfile disagrees with `grass --config path`,
  `grass --config python_path` or the conda activation scripts (`GDAL_DATA`,
  `GDAL_DRIVER_PATH`, `PROJ_DATA`);
- a password file ends up in the image.

## Run

```bash
# Check the image (offline, any UID; uses a synthetic DEM unless --dem is given)
docker run --rm --network none --user "$(id -u):$(id -g)" \
  -v "$PWD/sol/examples:/in:ro" eemt:3.0.0 eemt-selftest --dem /in/mcn_10m.tif

# Solar workflow: per day r.sun glob_rad, insol_time, beam_rad, diff_rad and the
# flat-surface run, and their monthly sums (step in minutes, 1-60)
docker run --rm --user "$(id -u):$(id -g)" \
  -v "$PWD/sol/examples:/data/input:ro" -v "$PWD/test-output:/data/output" \
  eemt:3.0.0 eemt-workflow solar \
  --dem /data/input/mcn_10m.tif --output /data/output --step-minutes 15 --num-threads 2
```

`eemt-workflow` (from the installed `eemt` package, `src/eemt_workflow/cli.py`) writes
`_workflow/workflow.mf` into the output directory and runs Makeflow there, in local batch
mode unless `--batch-type wq` is given; its exit status is the job status (a rule that
failed fails the run even when Makeflow exits 0). `eemt-workflow --help` lists the
options; `eemt-task` is what the Makeflow rules run. The output layout is
`src/eemt_workflow/layout.py`. `docker-compose.yml` passes this image to the web
interface as `EEMT_WORKFLOW_IMAGE`, and the web app runs the same `eemt-workflow` command.

The EEMT workflow (`eemt-workflow eemt ... --start-year Y --end-year Y`) reads Daymet
from `--daymet-dir` (`{var}_{year}.nc` and `elevation.nc`, the Daymet cell elevations of
SDR-046 A) or, without it, fetches them per year from the Daymet single-pixel service
(no credentials, at most 121 cells). A DEM whose Daymet window is larger is refused before
anything runs: the Earthdata files carry no cell elevations.

### Any user ID

The image runs under any `--user UID:GID`, with or without a passwd entry:

- `HOME` (`/home/eemt`) and the working directory `/data` are mode 1777.
- The entrypoint sets `USER`/`LOGNAME` from the UID (Python's `getpass.getuser()` fails for
  an unknown UID otherwise) and, when `HOME` is not writable (read-only root filesystem),
  moves it to a new directory under `$TMPDIR` (default `/tmp`).
- The whole environment (PATH, `GISBASE`, GRASS Python path, `GDAL_DATA`, `PROJ_DATA`,
  `GDAL_DRIVER_PATH`, `PROJ_NETWORK=OFF`) is static `ENV`, so `docker exec`,
  `--entrypoint` and Kubernetes `command:` see the same environment as the entrypoint.

With `--read-only`, mount a writable `/tmp` (for example `--tmpfs /tmp`) and run work in a
writable directory: `makeflow` aborts, even for `--version`, when its working directory is
not writable.

### Layout

| Path | Contents |
|---|---|
| `/opt/eemt/env` | the conda environment (`conda-meta/` lists every package) |
| `/opt/eemt/bin` | `entrypoint.sh`, `eemt-selftest` |
| `/opt/eemt/env/bin/eemt-workflow`, `eemt-task` | console scripts of the `eemt` package (installed into the conda environment with `pip install --no-deps`) |
| `/opt/eemt/sol/sol/run-workflow`, `/opt/eemt/eemt/eemt/run-workflow` | compatibility shims over `eemt-workflow` |
| `/opt/eemt/share/eemt` | `conda-lock.yml`, `environment.yml`, `VERSION` used for the build |
| `/opt/eemt/share/licenses` | licence files of every conda package that ships them (GRASS and CCTools `COPYING` included) |
| `/opt/eemt/share/doc/eemt` | the repository's `LICENSE` and `LICENSES/` |

No sample data is copied in: mount a DEM at run time. No password file is baked in: for Work
Queue, create one with `eemt-workflow wq-password init PATH` (random secret, mode 0600; it
refuses to overwrite) and give it to the manager as `eemt-workflow ... --batch-type wq
--password-file PATH` and to every worker as `work_queue_worker --password=PATH`. Local batch
mode (the default) needs no password.

## What is not in the image

| Missing | Consequence |
|---|---|
| SAGA GIS | Not packaged on conda-forge. The SAGA script `eemt/eemt/twi.sh` is deleted; the EEMT pipeline's terrain rule calls `eemt_workflow.twi.compute_twi` (SDR-016 A). |
| `r.sun.mp` and other GRASS add-ons | Not installed and not used: the task scripts call core `r.sun` with `nprocs=` (OpenMP, `libgomp` linked). |
| QGIS, PDAL tools, Jupyter, pandas, xarray, rasterio | No pipeline code uses them. `libpdal-core` is present only as a GRASS dependency. |
| matplotlib, Pillow, ffmpeg | Needed only by the z-score animation (`scripts/eemt_zscore_animation.py`, `eemt_workflow.report_animation`: a GIF, MP4 only on request through ffmpeg), which runs in the notebook environment (`notebooks/conda-lock.yml`), not in this image. |
| Web-interface packages | The web interface has its own image (`docker/web-interface/`). The compose `distributed` profile runs `eemt-workflow --batch-type wq` as the manager and plain `work_queue_worker` processes as workers, both from this image. |

## Updating the lock

Edit `environment.yml`, then re-solve and rebuild:

```bash
scripts/locks/refresh.sh conda      # conda-lock 4.1.0 in the digest-pinned micromamba image
scripts/locks/check.sh locks
docker/build.sh
```

A lock whose input is unchanged is left as it is; `scripts/locks/refresh.sh --upgrade conda`
re-solves every conda environment against today's conda-forge. See `docker/README.md`
("Lock files") for the other locks and the SBOM rule.

The lock file name must end in `-lock.yml`: micromamba treats any other name as a plain
environment file and creates an empty environment without failing (the build's
`assert-conda-env.sh` step catches that).

## Makeflow notes (CCTools 7.17.6)

- `--wq-keepalive-interval` no longer exists; use `--keepalive-interval`.
- A loopback Work Queue run works with `makeflow --batch-type=wq --port=0 --port-file=FILE
  --password=PW` and `work_queue_worker --password=PW --workdir=OTHER_DIR --single-shot
  127.0.0.1 <port>`.
- Do not use `makeflow --batch-type=dryrun`: it writes each command to `<file>.sh`, then
  treats the rule as failed because its outputs do not exist and spins at full CPU, never
  exiting, until it is killed (also with `--retry-count=0`). To check a workflow file
  without running it, use `makeflow_analyze -k <file>` (exit status 0 = syntax OK).
