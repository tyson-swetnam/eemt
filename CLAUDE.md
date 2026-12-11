# CLAUDE.md

Guidance for Claude Code (claude.ai/code) in this repository.

## Project

**Effective Energy and Mass Transfer (EEMT)**: energy flux into the Critical Zone from
topographic solar radiation (GRASS GIS `r.sun`), Daymet climate, PET, water balance and
NPP. Canonical repository `https://github.com/tyson-swetnam/eemt` (branch `master`); site
`https://tyson-swetnam.github.io/eemt/`. Issue links stay on `cyverse-gis/eemt`.

The owner does not trust the legacy formulas. Every equation is a sourced, reviewed row of
the equation registry, implemented once in `eemt_core`, specified in Lean, and checked
against reference vectors. Do not copy a formula from legacy code.

## Layout

| Path | What |
|---|---|
| `src/eemt_core/` | Pure-NumPy equation core: one function per registry row, `@equation("<row id>")`, broadcasting, float dtype preserved, NaN in gives NaN out, no I/O. Families in `_solar`, `_climate`, `_pet`, `_water`, `_npp_eemt` (re-exported by `equations`), plus `terrain`, `units`, `calendar`, `aggregate`, `qc`, `biomass` |
| `src/eemt_workflow/` | I/O and orchestration: `cli.py` (`eemt-workflow`: parser, run logic, `wq-password`), `task_cli.py` (`eemt-task`), `makeflow.py` (rule generator), `layout.py` (the one table of output and input paths), `provenance.py`, `wq.py`, `tasks/` (GRASS task scripts), `drivers.py` (EEMT_TRAD/EEMT_TOPO per month or day), `twi.py`, `daymet.py`, `dem.py`, `raster.py`, `grids.py`, `stats.py`, `report.py` and `report_animation.py` (multi-year report) |
| `sol/`, `eemt/` | `run-workflow` compatibility shims over `eemt-workflow` (`sol/sol/run-workflow --engine gpu` runs `rsun compute`); `sol/examples/mcn_10m.tif` is the test DEM (USGS 3DEP) |
| `scripts/` | Year runners and reports over the drivers (`eemt_smoke_test.py`, `seaz_eemt_streaming.py`, `run_*.sh`, `eemt_multiyear_report.py`, `eemt_zscore_animation.py`, Daymet download scripts) |
| `notebooks/` | Teaching and analysis notebooks; environment `notebooks/conda-lock.yml` |
| `web-interface/` | FastAPI app (`app.py`), job store (`store.py`, SQLite), settings, Docker and Kubernetes backends (`containers/`), pages (`templates/`, `static/`) |
| `docker/workflow/` | Workflow image `eemt:<docker/VERSION>` (conda-forge lock, `conda-lock.yml`) |
| `docker/web-interface/` | Web image `eemt-web:<docker/VERSION>` |
| `docker/kubernetes/helm/eemt/` | Helm chart (web Deployment, workflow Jobs) |
| `docker/notebooks/` | CI-only test image of the notebook environment (not shipped) |
| `rsun/` | Rust r.sun reimplementation (CPU, WGSL, CUDA); GPL-2.0-or-later |
| `equations/` | `registry.toml` (equations), `decisions.toml` (science decisions SDR-nnn), `refvec/` (reference vectors), `audit/lean-audit.json`, generated `registry.json` and `FINDINGS.md` |
| `lean4-verification/` | Lean 4 project: `EEMTKernel` (Mathlib-free kernels, Float instance, vector cases), `EEMTVerify` (ℝ bridges, theorems, units), `refvec` executable, `scripts/Audit.lean` |
| `validation/findings.toml` | Findings ledger (`F-A/B/C/D-nnn`) |
| `tools/eqreg/` | Registry tooling: `python3 -m tools.eqreg check|build-index|render-findings|signoff` |
| `scripts/locks/`, `scripts/sbom/`, `sbom/` | Lock refresh and checks; SBOM generation (CycloneDX 1.7, SPDX 2.3) |
| `docs/`, `zensical.toml` | Documentation site (Zensical) |

## Images and toolchain

- Workflow image `eemt:3.0.0` (`docker/VERSION`): Ubuntu 26.04 runtime with a
  conda-forge environment from `docker/workflow/conda-lock.yml`: Python 3.14,
  GRASS GIS 8.5.0, GDAL 3.12.3, PROJ 9.7.1, CCTools 7.17.6 (Makeflow, Work Queue), and
  the `eemt` package (console scripts `eemt-workflow`, `eemt-task`); `eemt-selftest`
  (`/opt/eemt/bin`) checks the image.
  `GISBASE=/opt/eemt/env/lib/grass85`, `PROJ_NETWORK=OFF`.
- Web image `eemt-web:3.0.0`: `python:3.14.10-slim-trixie` (by digest), hashed
  `web-interface/requirements.txt`, the Docker CLI binary; runs as a non-root user.
- Build: `docker/build.sh [workflow|web|docs]` tags `<name>:<docker/VERSION>` only (no
  `latest`). Every base image, action and download is pinned by digest, SHA or checksum
  (`scripts/locks/check.sh all`).
- The web app and the Kubernetes backend select the workflow image with
  `EEMT_WORKFLOW_IMAGE` (default `eemt:<docker/VERSION>`).

## Workflow CLI (`eemt-workflow`)

```
eemt-workflow solar --dem PATH --output DIR [--step-minutes 15] [--linke 1.9]
                    [--albedo 0.2] [--num-threads N] [--job-id ID]
                    [--batch-type local|wq] [--password-file PATH] [--port N]
                    [--project-name NAME]
eemt-workflow eemt  (the same) --start-year Y --end-year Y [--daymet-dir DIR]
eemt-workflow wq-password init [PATH]
```

- `--step-minutes` in [1, 60] (default 15) is converted once to decimal hours for
  `r.sun step=` (`r.sun` takes hours: `step=15` is 15 hours). A bare `--step` is an error
  that names `--step-minutes`.
- `--linke` default **1.9** in [1, 8] (SDR-069); `--albedo` in [0, 1].
- `--batch-type local` (default) runs Makeflow locally and needs no password. Work Queue
  (`wq`) is opt-in and requires `--password-file` to a file the user created
  (`eemt-workflow wq-password init`, mode 0600; group/other-readable files are refused).
  No password file ships in the repository or in an image, and none is a default.
- `--project-name` is opt-in. With it, the Work Queue manager advertises itself (host,
  port, project and working directory) to the CCTools catalog servers (`$CATALOG_HOST`,
  by default catalog.cse.nd.edu and backup-catalog.cse.nd.edu) and the CLI warns so.
  Without it nothing is advertised; workers connect by host and port
  (`work_queue_worker --password=FILE <manager> 9123`). Every task checks that it runs
  the manager's code (`--expect-code`) and refuses otherwise.
- Progress: one line per event on stdout, `::eemt-progress:: {"stage": ..., "done": n,
  "total": m}`. The exit code is the job status; no log text is interpreted as status.
- In a container: `eemt-workflow <solar|eemt> ...` with the DEM at `/data/input/<file>`
  and output at `/data/output`.
- `eemt-workflow` writes `_workflow/workflow.mf` into the output directory and runs
  Makeflow there; the rules run `eemt-task` subcommands. Without `--daymet-dir` the EEMT
  workflow fetches Daymet per year; a DEM whose Daymet window exceeds the single-pixel
  service's 121 cells is refused up front (the Earthdata files carry no `elevation.nc`,
  SDR-046 A).

Paths come from `src/eemt_workflow/layout.py` only. Solar outputs:
`global/daily/{total,hours,beam,diff}_sun_day_{1..365}.tif`,
`flat/daily/flat_total_sun_day_{d}.tif`, monthly sums `global/monthly/{total,hours,beam,diff}_sun_{jan..dec}_sum.tif`
and `flat/monthly/flat_total_sun_{mon}_sum.tif` (leap years under `monthly_leap/`).
S_topo is beam + diffuse (SDR-009 A), S_flat the flat run. Daymet inputs are
`daymet/{var}_{year}.nc` (V4 R1, 365 steps; December 31 is dropped in leap years) and
`daymet/elevation.nc`; EEMT products `eemt/EEMT_{Trad,Topo}_{mon}_{year}.tif`. The
single-pixel Daymet service needs no credentials; gridded downloads need Earthdata
credentials (never read `~/.netrc`).

## Web app and compose

- `python web-interface/app.py` or the `eemt-web` compose service (`docker compose up`;
  port 5000 on 127.0.0.1).
- Compose profiles (`docker-compose.yml`): default `eemt-web`; `docs` adds `eemt-docs`;
  `distributed` adds `eemt-wq-manager` (`eemt-workflow ... --batch-type wq`) and
  `eemt-wq-worker` (`work_queue_worker`, scalable), reading a user-created password file
  (`EEMT_WQ_PASSWORD_FILE`) as a compose secret. Settings come from `EEMT_*` variables
  (`web-interface/settings.py`): `EEMT_DATA_DIR` (jobs.db, uploads, results, api-token),
  `EEMT_BACKEND=docker|kubernetes`, `EEMT_WORKFLOW_IMAGE`, `EEMT_API_TOKEN`,
  `EEMT_MAX_UPLOAD_MB`, `EEMT_HOST`/`EEMT_PORT`.
- Upload, submit, cancel, delete and cleanup need `Authorization: Bearer <token>`; without
  `EEMT_API_TOKEN` a random token is written once to `$EEMT_DATA_DIR/api-token`.
- Uploads are stored as `<upload id>.tif` (TIFF signature checked, size limited); the
  client file name is display-only. Jobs reference uploads by id.
- `docker` backend: one `docker run` of the workflow image per job (needs the Docker
  socket). `kubernetes` backend: one Kubernetes Job per job (Helm chart in
  `docker/kubernetes/helm/eemt`). Distributed runs use Makeflow Work Queue, not
  master/worker launchers.

## Science rules

- Registry first: an equation is a row of `equations/registry.toml` (id
  `<family>.<name>`; families solar, radiation, horizon, time, terrain, climate, pet,
  water, npp_eemt, biomass, support) with source, verification label (primary-read,
  secondary-read, recalled, unsourced), domain, terms, properties and code links.
- Decisions: `equations/decisions.toml`. Only the owner approves (`approved_by =
  "human:..."`). Implement the approved option exactly; never implement a proposed
  decision (SDR-070, the nodata policy, is proposed; SDR-025 is pending measurement).
- No formula outside `eemt_core`. A line of arithmetic that is an equation becomes a core
  function with `@equation("<row id>")`; a missing row is reported, not invented.
- A change to any number a pipeline, the CLI, the web app or rsun writes is a science
  change: its own commit with a regression test (fails before, passes after), before/after
  numbers on a real input (`sol/examples/mcn_10m.tif`, the 7x7 Daymet fixture, Gordon
  Gulch), and the trailers below. Refactors come first and are shown behaviour-preserving.
- Golden tests use fixed-pixel probes against an independent oracle, so they catch row
  flips, east-west mirrors and transposition.
- Caches: a runner that skips work because an output exists compares a provenance
  sidecar and refuses or recomputes on mismatch.

## Lean, vectors and the registry

From `lean4-verification/` (Lean v4.35.0, Mathlib v4.35.0; never build Mathlib from source):

```bash
lake exe cache get
lake build --wfail                       # any warning, including sorry, fails
lake env lean --run scripts/Audit.lean ../equations/audit/lean-audit.json EEMTKernel EEMTVerify \
  --registry ../equations/generated/registry.json      # ~9 GB RSS
lake exe refvec ../equations/generated/registry.json ../equations/refvec
python3 generate_report.py --readme      # README status section from the audit
```

- Kernels use decimal literals; each kernel `foo` has bridges `foo_real'` (rfl) and
  `foo_real` (norm_num). Properties are proved from `foo_real`. The audit rejects
  `sorryAx`, non-standard axioms, vacuous statements and (with `--registry`) theorems no
  registry row cites. No count is written by hand.
- Vectors are IEEE-754 bit patterns, sorted, without timestamps; two runs must be
  byte-identical. Tolerances and domains come from the row's `lean.refvec`.
- Registry tooling (repository root): `python3 -m tools.eqreg build-index` (writes
  `equations/generated/registry.json`), `check`, `render-findings` (writes
  `equations/FINDINGS.md`), `signoff --base <rev>` (science sign-off gate over commits).
- Python core vs vectors: `PYTHONPATH=src python -m pytest tests/refvec/test_python_core.py`.

## Tests and CI

Tests run in the pinned `python:3.14.10-slim-trixie` image with hashed installs
(`pip install --require-hashes -r requirements-dev.txt -r tests/refvec/requirements.txt`,
plus `-r web-interface/requirements.txt` for `tests/web`). Nothing is installed on the
host.

```bash
ruff check src tests tools && ruff format --check src tests tools
PYTHONPATH=src python -m pytest -p no:cacheprovider \
  -m "not grass and not docker and not kubernetes and not network and not gpu" \
  tests/core tests/workflow tests/refvec tests/eqreg tests/reports
python -m pytest tests/web            # FastAPI with a fake backend
python -m pytest tests/kubernetes     # fake API server; helm in a pinned container
python -m pytest -m grass tests       # inside the workflow image
python -m pytest -m "container and not fullyear" tests/integration   # built image, no source mount
python -m pytest tests/notebooks tests/reports tests/workflow/test_stats_describe.py
                                      # in the docker/notebooks image
scripts/locks/check.sh all            # pins, locks, hashes (offline)
scripts/locks/check.sh vulns          # osv-scanner on every lock (Docker + api.osv.dev)
```

Markers (`pyproject.toml`): property, workflow, web, grass, docker, kubernetes, network,
gpu, slow, container, fullyear. Workflows in `.github/workflows/`: `tests.yml` (the
selection above; job `notebooks` runs the notebook, report and stats tests in the
`docker/notebooks` image), `integration.yml` (pipelines in the built workflow image),
`web.yml`, `kubernetes.yml` (chart, kind v0.33.0), `containers.yml` (image builds,
in-image grass tests, SBOM), `lean.yml`, `science-signoff.yml`, `rsun.yml`, `reuse.yml`,
`ghpages.yml` (Zensical site).

Locks: edit an input (`*.in`, `environment*.yml`, `Cargo.toml`), then
`scripts/locks/refresh.sh <kind>`, and commit the lock with its line in
`scripts/locks/inputs.sha256`. `scripts/locks/check.sh vulns` is blocking in
`containers.yml`: a known vulnerability in any lock fails it. An advisory may be allowed
only in `scripts/locks/osv-scanner.toml`, each entry with a `reason` and an expiry date
(`effectiveUntil`); never silence it anywhere else. SBOMs: `scripts/sbom/generate.sh`,
`scripts/sbom/validate.sh`.

## Safety

- Never read credential files (`~/.netrc`, Work Queue password files,
  `~/.docker/config.json`, tokens) or print secrets.
- Containers: `--rm`, a unique name, `--user "$(id -u):$(id -g)"`; never prune or remove
  images or containers you did not create; pull images by digest.

## Commits

- Prefix: `FIX:`, `FEATURE:`, `REFACTOR:`, `UPDATE:`, `DOCS:`, `CLEANUP:`, `MODERNIZE:`.
  One logical change per commit; the body says what and why, the files, and the tests run
  with their results. Say whether an image must be rebuilt.
- Trailers in the last paragraph, with no blank line between them:
  `Finding: F-C-nnn[, ...]` (findings closed), `Science-output: yes|no`,
  `SDR: SDR-nnn` (required with `Science-output: yes`; the decision must be approved),
  then `Co-Authored-By: ...`.
- New files start with `SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam` and
  `SPDX-License-Identifier: BSD-3-Clause` (`GPL-2.0-or-later` under `rsun/`).
- Python: PEP 8, type hints, ruff. Bash: `set -euo pipefail`. Comments explain the
  scientific reason, not only the code.
