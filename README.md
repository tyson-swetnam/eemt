# EEMT Algorithm Suite

[![License](https://img.shields.io/badge/license-BSD%203--Clause-blue.svg)](LICENSE)
[![Docker](https://img.shields.io/badge/docker-supported-blue.svg)](docker/)
[![Documentation](https://img.shields.io/badge/docs-zensical-blue.svg)](https://tyson-swetnam.github.io/eemt/)
[![Version](https://img.shields.io/badge/version-3.0.0-green.svg)](docker/VERSION)

The **Effective Energy and Mass Transfer (EEMT) Algorithm Suite** computes the energy
that flows into the Critical Zone from effective precipitation and net primary production,
using topographic solar radiation (GRASS GIS `r.sun`) and Daymet climate data.

Every equation is a sourced row of the equation registry (`equations/registry.toml`),
implemented once in the Python core `eemt_core`, specified in Lean 4 and checked against
reference vectors. Science choices are recorded as approved decisions
(`equations/decisions.toml`).

## What ships

| Part | Where | What |
|---|---|---|
| `eemt-workflow` | `src/eemt_workflow/cli.py` | Generates a Makeflow workflow for the solar or the full EEMT pipeline and runs it; the exit code is the job status |
| `eemt-task` | `src/eemt_workflow/task_cli.py` | The task commands the Makeflow rules run (r.sun per day, monthly sums, TWI, Daymet fetch, EEMT per month) |
| `eemt_core` | `src/eemt_core/` | Pure-NumPy equations, one function per registry row |
| Workflow image | `docker/workflow/` | `eemt:3.0.0`: Python 3.14, GRASS GIS 8.5.0, GDAL 3.12.3, PROJ 9.7.1, CCTools 7.17.6 (Makeflow, Work Queue) from a hash-locked conda-forge environment |
| Web interface | `web-interface/` | FastAPI app (image `eemt-web:3.0.0`) that runs one workflow container per job (Docker or Kubernetes backend) |
| rsun | `rsun/` | Rust implementation of r.sun (CPU, WGSL, CUDA), GPL-2.0-or-later |
| Notebooks | `notebooks/` | Background, data sources, energetics and the Gordon Gulch report (environment `notebooks/conda-lock.yml`) |

## Quick start (Docker Compose)

```bash
git clone https://github.com/tyson-swetnam/eemt.git
cd eemt
docker/build.sh            # workflow image eemt:3.0.0
docker/build.sh web        # web image eemt-web:3.0.0
cp .env.example .env       # set EEMT_DATA_DIR (an absolute host path)
EEMT_UID=$(id -u) EEMT_GID=$(id -g) EEMT_DOCKER_GID=$(stat -c %g /var/run/docker.sock) \
  docker compose up        # web interface on http://127.0.0.1:5000
```

Compose profiles (`docker-compose.yml`):

| Profile | Services |
|---|---|
| default | `eemt-web` (port 5000 on 127.0.0.1; needs the Docker socket) |
| `docs` | `eemt-docs`, the documentation server (`docker/build.sh docs`) |
| `distributed` | `eemt-wq-manager` (`eemt-workflow ... --batch-type wq`) and `eemt-wq-worker` (CCTools `work_queue_worker`, scale with `--scale eemt-wq-worker=N`), both from the workflow image |

Upload, submit, cancel, delete and cleanup need `Authorization: Bearer <token>`: set
`EEMT_API_TOKEN`, or read the token the app writes once to `$EEMT_DATA_DIR/api-token`.

## Running a workflow in the image

```bash
# Self-test (offline, any UID)
docker run --rm --network none --user "$(id -u):$(id -g)" \
  -v "$PWD/sol/examples:/in:ro" eemt:3.0.0 eemt-selftest --dem /in/mcn_10m.tif

# Solar: 365 daily r.sun runs (global, insolation time, beam, diffuse, flat surface)
# and the monthly sums
docker run --rm --user "$(id -u):$(id -g)" \
  -v "$PWD/sol/examples:/data/input:ro" -v "$PWD/test-output:/data/output" \
  eemt:3.0.0 eemt-workflow solar \
  --dem /data/input/mcn_10m.tif --output /data/output --step-minutes 15 --num-threads 2

# Full EEMT for 2020 with staged Daymet files ({var}_{year}.nc and elevation.nc)
docker run --rm --user "$(id -u):$(id -g)" \
  -v "$PWD/sol/examples:/data/input:ro" -v "$PWD/tests/fixtures/daymet:/data/daymet:ro" \
  -v "$PWD/test-output-eemt:/data/output" \
  eemt:3.0.0 eemt-workflow eemt \
  --dem /data/input/mcn_10m.tif --output /data/output \
  --start-year 2020 --end-year 2020 --daymet-dir /data/daymet
```

Options (`eemt-workflow --help`):

```
eemt-workflow solar --dem PATH --output DIR [--step-minutes 15] [--linke 1.9]
                    [--albedo 0.2] [--num-threads N] [--job-id ID]
                    [--batch-type local|wq] [--password-file PATH] [--port N]
                    [--project-name NAME]
eemt-workflow eemt  (the same) --start-year Y --end-year Y [--daymet-dir DIR]
eemt-workflow wq-password init [PATH]
```

- `--step-minutes` (1-60, default 15) is the r.sun time step in minutes, converted once to
  the decimal hours `r.sun step=` takes. The old `--step` flag is refused.
- `--linke` (Linke turbidity, 1-8) defaults to 1.9; `--albedo` is in [0, 1].
- `--batch-type local` (the default) runs Makeflow on one machine and needs no password.
  Work Queue (`--batch-type wq`) needs `--password-file` naming a file you create with
  `eemt-workflow wq-password init PATH` (random secret, mode 0600); no password file ships
  with the repository or the images, and none is a default.
- `--project-name` is opt-in. With it, the Work Queue manager advertises itself (host,
  port, project and working directory) to the CCTools catalog servers (`$CATALOG_HOST`,
  by default catalog.cse.nd.edu and backup-catalog.cse.nd.edu) and the CLI warns so.
  Without it nothing is advertised; workers connect by host and port
  (`work_queue_worker --password=FILE <manager> 9123`). Every task checks that it runs
  the manager's code (`--expect-code`) and refuses otherwise.
- Without `--daymet-dir` the EEMT workflow downloads Daymet V4 R1 from the public
  single-pixel service (no credentials, windows up to 121 cells, including the cell
  elevations the lapse-rate adjustment needs). Larger DEMs need staged Daymet files and
  `elevation.nc` (`--daymet-dir`); the run is refused up front otherwise.
- Progress is printed as `::eemt-progress:: {"stage": ..., "done": n, "total": m}` lines.

Output layout: `global/daily/{total,hours,beam,diff}_sun_day_{d}.tif`,
`flat/daily/flat_total_sun_day_{d}.tif`, monthly sums in `global/monthly/` and
`flat/monthly/` (leap years: `*/monthly_leap/`), and for EEMT `eemt/EEMT_{Trad,Topo}_{mon}_{year}.tif`
plus `eemt-provenance.json` (`src/eemt_workflow/layout.py`).

`sol/sol/run-workflow` and `eemt/eemt/run-workflow` remain as compatibility shims over
`eemt-workflow`; `sol/sol/run-workflow --engine gpu` runs the Rust `rsun compute` instead
of GRASS.

## Web API

```bash
TOKEN=$(cat "$EEMT_DATA_DIR/api-token")
# 1. upload the DEM (request body; the file name is display-only)
curl -H "Authorization: Bearer $TOKEN" --data-binary @your_dem.tif \
  "http://127.0.0.1:5000/api/upload-file?filename=your_dem.tif"      # -> {"upload_id": ...}
# 2. submit a job that references the upload
curl -H "Authorization: Bearer $TOKEN" -X POST http://127.0.0.1:5000/api/submit-job \
  -F workflow_type=solar -F upload_id=<upload_id> -F step_minutes=15 -F num_threads=4
# 3. follow it
curl http://127.0.0.1:5000/api/jobs/<job_id>
```

## Development

Tests run in containers; nothing is installed on the host (see `CLAUDE.md`):

```bash
# pinned python:3.14.10-slim-trixie, hashed installs
pip install --require-hashes -r requirements-dev.txt -r tests/refvec/requirements.txt
ruff check src tests tools && ruff format --check src tests tools
PYTHONPATH=src python -m pytest -m "not grass and not docker and not kubernetes and not network and not gpu" \
  tests/core tests/workflow tests/refvec tests/eqreg tests/reports
python -m pytest -m grass tests                        # inside the workflow image
python3 -m tools.eqreg check                           # equation registry
scripts/locks/check.sh all                             # pins, locks and hashes
```

Continuous integration (`.github/workflows/`): `tests.yml` (Python tests; notebooks and
reports in the notebook environment), `containers.yml` (lock checks, image builds,
in-image tests, SBOMs), `integration.yml` (pipelines in the built workflow image),
`web.yml`, `kubernetes.yml` (Helm chart on kind), `rsun.yml`, `lean.yml`,
`science-signoff.yml`, `reuse.yml` and `ghpages.yml` (documentation site, built with
Zensical).

## Documentation

- Site: <https://tyson-swetnam.github.io/eemt/> (sources in `docs/`, built with Zensical)
- [Web interface](web-interface/README.md), [container images](docker/README.md),
  [workflow image](docker/workflow/README.md)
- [Algorithm background](EEMT.md)

## Citations

If you use EEMT in your research, please cite (entries as in
`docs/about/publications.md`):

- Rasmussen, C., Southard, R.J. and Horwath, W.R. (2005). Modeling energy inputs to
  predict pedogenic environments using regional environmental databases. *Soil Science
  Society of America Journal* 69(4), 1266-1274. doi:10.2136/sssaj2003.0283
- Rasmussen, C., Troch, P.A., Chorover, J., Brooks, P., Pelletier, J. and Huxman, T.E.
  (2011). An open system framework for integrating critical zone structure and function.
  *Biogeochemistry* 102(1-3), 15-29. doi:10.1007/s10533-010-9476-8
- Rasmussen, C., Pelletier, J.D., Troch, P.A., Swetnam, T.L. and Chorover, J. (2015).
  Quantifying topographic and vegetation effects on the transfer of energy and mass to
  the critical zone. *Vadose Zone Journal* 14. doi:10.2136/vzj2014.07.0102

## License

BSD 3-Clause ([LICENSE](LICENSE)); `rsun/` is GPL-2.0-or-later. Third-party licences are
in `LICENSES/`.

## Support

- [Issue tracker](https://github.com/cyverse-gis/eemt/issues)
- Email: [tswetnam@cyverse.org](mailto:tswetnam@cyverse.org)

---

*Part of the CyVerse geospatial analysis ecosystem*
