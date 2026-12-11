# EEMT Web Interface

A small FastAPI service for running the EEMT solar and EEMT workflows on an uploaded
DEM. Each job runs as one container of the workflow image (`eemt:<docker/VERSION>`,
or `EEMT_WORKFLOW_IMAGE`), started through the Docker command line or, with
`EEMT_BACKEND=kubernetes`, as one Kubernetes Job (see "Run on Kubernetes").

What it does and does not do:

- One job is one `docker run` of `eemt-workflow solar|eemt ...` (the contract in
  `src/eemt_workflow/cli.py`). Jobs start immediately; there is no queue or limit on
  concurrent jobs, so size `--cpus` (CPU threads) and `EEMT_JOB_MEMORY` for the host.
- A job's status comes only from the container's exit status: 0 is `completed`,
  anything else is `failed` with the code. `cancelled` is set by the cancel endpoint.
- Progress moves only when the workflow prints
  `::eemt-progress:: {"stage": ..., "done": n, "total": m}` lines; nothing else in the
  output is interpreted. The output is kept in `results/<job>/eemt-job.log`.
- No master/worker or Work Queue mode in the app itself: every job runs the
  workflow in local batch mode. Distributed runs use the workflow CLI's
  `--batch-type wq` directly (the Helm chart can run Work Queue workers for that).

## Run with Docker Compose

```bash
docker/build.sh workflow
docker/build.sh web --build-arg EEMT_DOCKER_GID="$(stat -c %g /var/run/docker.sock)"
cp .env.example .env        # set EEMT_DATA_DIR (absolute), EEMT_UID, EEMT_GID
mkdir -p "$EEMT_DATA_DIR"   # owned by EEMT_UID:EEMT_GID
docker-compose up -d eemt-web
```

The page is at <http://127.0.0.1:5000/> (published on the loopback address only).
The data directory is mounted at the same absolute path inside the web container,
because the app hands these paths to the Docker daemon when it starts workflow
containers.

## Run without Docker Compose

```bash
pip install --require-hashes -r web-interface/requirements.txt
EEMT_DATA_DIR="$HOME/eemt-data" python web-interface/app.py
```

The server binds 127.0.0.1:5000 unless `EEMT_HOST`/`EEMT_PORT` say otherwise. The
`docker` CLI must be on `PATH` and able to reach a daemon.

## Run on Kubernetes

The Helm chart in `docker/kubernetes/helm/eemt` runs this app with
`EEMT_BACKEND=kubernetes`. Each job is then a `batch/v1` Job in the release
namespace, named `eemt-job-<job id>`, that runs the same `eemt-workflow` command. The
web pod and the Job pods share one PersistentVolumeClaim: the web pod mounts it at
`EEMT_DATA_DIR`; a Job pod mounts the uploaded DEM read-only at
`/data/input/<file>` and its result directory at `/data/output` (`subPath`). The
status is the exit code of the Job pod's `workflow` container; a pod that cannot
start (image pull failure, bad configuration, not scheduled within the start
timeout) fails the job with the reason Kubernetes gives. Cancel deletes the Job
(`propagationPolicy: Background`). The web pod's service account needs `jobs`
(create, get, list, delete), `pods` (list) and `pods/log` (get) in its
namespace, which the chart grants. The workflow image cannot be checked in advance,
so the status page shows it as "not checked".

## Configuration

| Variable | Meaning | Default |
|---|---|---|
| `EEMT_DATA_DIR` | data directory: `jobs.db`, `uploads/`, `results/`, `api-token` | `~/.local/share/eemt-web` |
| `EEMT_DB_PATH` | job database | `$EEMT_DATA_DIR/jobs.db` |
| `EEMT_WORKFLOW_IMAGE` | workflow image | `eemt:3.0.0` |
| `EEMT_HOST`, `EEMT_PORT` | bind address and port | `127.0.0.1`, `5000` |
| `EEMT_API_TOKEN` | token for the destructive endpoints | generated, see below |
| `EEMT_MAX_UPLOAD_MB` | largest accepted upload (413 above) | `2048` |
| `EEMT_JOB_MEMORY` | `docker run --memory` of a job | `8g` |
| `EEMT_CONTAINER_USER` | `docker run --user` (or Kubernetes `runAsUser:runAsGroup`) of a job | the app's own `uid:gid` |
| `EEMT_BACKEND` | `docker` or `kubernetes` | `docker` |
| `EEMT_SUCCESS_RETENTION_DAYS`, `EEMT_FAILED_RETENTION_HOURS` | defaults of `cleanup_jobs.py` | `7`, `12` |

With `EEMT_BACKEND=kubernetes` (set by the Helm chart):

| Variable | Meaning | Default |
|---|---|---|
| `EEMT_K8S_PVC` | claim mounted at `EEMT_DATA_DIR`, mounted into every Job pod | required |
| `EEMT_K8S_NAMESPACE` | namespace of the Jobs | the service account's namespace |
| `EEMT_K8S_NODE_NAME` | pin Job pods to this node (a ReadWriteOnce claim) | unset: any node |
| `EEMT_K8S_MAX_CPUS` | CPU request and limit of a Job pod: `num_threads` capped at this | `4` |
| `EEMT_K8S_JOB_TTL_SECONDS` | `ttlSecondsAfterFinished` of a Job | `3600` |
| `EEMT_K8S_IMAGE_PULL_POLICY` | `imagePullPolicy` of the workflow container | `IfNotPresent` |
| `EEMT_K8S_START_TIMEOUT_SECONDS` | how long a Job pod may stay unstarted, from the Job's creation | `900` |
| `EEMT_K8S_IMAGE_PULL_SECRETS` | comma-separated image pull Secret names of Job pods | none |
| `EEMT_K8S_TOLERATIONS` | JSON list: `tolerations` of Job pods | none |
| `EEMT_K8S_NODE_SELECTOR` | JSON object: `nodeSelector` of Job pods | none |
| `EEMT_K8S_AFFINITY` | JSON object: `affinity` of Job pods (the node pin is added to each required node term) | none |
| `EEMT_K8S_FS_GROUP` | `fsGroup` of Job pods | unset |

`EEMT_JOB_MEMORY` is the Job pod's memory request and limit (`8g` becomes `8Gi`).

### API token

Upload, submit, cancel, delete and cleanup need `Authorization: Bearer <token>`.
The token is `EEMT_API_TOKEN`; when that is unset, the app writes a random token once
to `$EEMT_DATA_DIR/api-token` (mode 0600) and reuses it. The token is never logged.
Enter it in the "API token" field at the top of either page (kept in the browser's
session storage). Reading pages, job lists, logs and results needs no token.

## Parameters

| Field | Range | Default |
|---|---|---|
| `workflow_type` | `solar` or `eemt` | required |
| `upload_id` | id returned by the upload endpoint | required |
| `step_minutes` | r.sun time step, 1-60 minutes (converted once to hours) | 15 |
| `linke_value` | Linke turbidity, [1, 8] (SDR-069 A) | 1.9 |
| `albedo_value` | ground albedo, [0, 1] | 0.2 |
| `num_threads` | parallel tasks, 1-512 (`--cpus` is capped at the host's CPUs) | 4 |
| `start_year`, `end_year` | EEMT only: 1980 <= start <= end <= last full year | required for EEMT |

Out-of-range values are refused with 422 before a job is created. The old `step`
field is refused too, because older clients sent minutes that r.sun read as hours.

## HTTP API

| Method and path | Token | What it does |
|---|---|---|
| `GET /`, `GET /monitor` | | submission page, job monitor |
| `GET /health` | | 200 if the database and data directories are writable, else 503 |
| `GET /api/system/status` | | backend (Docker or Kubernetes) and workflow-image availability, server CPUs, active jobs |
| `POST /api/upload-file?filename=NAME` | yes | body = the GeoTIFF bytes; returns `upload_id` |
| `POST /api/submit-job` | yes | form fields as above; returns `job_id` |
| `GET /api/jobs[?status=&limit=]` | | job list (newest first) |
| `GET /api/jobs/{id}` | | one job, with parameters, exit code and error |
| `GET /api/jobs/{id}/logs?tail=N` | | last N lines of the job output, `text/plain` (default 50, at most 5000 lines and 1 MiB) |
| `GET /api/jobs/{id}/results` | | ZIP of the results of a completed job (built once per job, at most two builds at a time) |
| `POST /api/jobs/{id}/cancel` | yes | stop the job's container (delete its Kubernetes Job); status `cancelled`. 502 if the stop failed: the server keeps retrying it, and cancel may be sent again |
| `DELETE /api/jobs/{id}` | yes | delete a finished job, its results and an unused upload (409 while its container is not known to have stopped: a cancel whose stop failed, or a restart whose leftover container is not yet removed) |
| `POST /api/cleanup[?dry_run=false]` | yes | retention clean-up (dry run by default) |

Uploads are stored as `uploads/<upload id>.tif`; the file name sent by the client is
only displayed. The body must start with a TIFF or BigTIFF signature.

Example:

```bash
TOKEN="$(cat "$EEMT_DATA_DIR/api-token")"
UP=$(curl -s -H "Authorization: Bearer $TOKEN" --data-binary @sol/examples/mcn_10m.tif \
     "http://127.0.0.1:5000/api/upload-file?filename=mcn_10m.tif" | python -c 'import json,sys; print(json.load(sys.stdin)["upload_id"])')
curl -s -H "Authorization: Bearer $TOKEN" -F workflow_type=solar -F upload_id="$UP" \
     -F step_minutes=15 http://127.0.0.1:5000/api/submit-job
```

## Restarts

On start-up the app marks jobs that were pending or running as `failed`
("interrupted by a restart of the web service") and stops and removes the job
containers of this instance. If the backend cannot be listed, or a leftover
container cannot be stopped, this is retried in the background (1 s, doubling to
60 s) until it succeeds; until then those jobs cannot be deleted or cleaned up
(each job row records whether its container is known to be gone). Containers are
selected only by the labels
`org.eemt.managed-by=eemt-web` and `org.eemt.instance=<hash of the database path>`;
Kubernetes Jobs by `app.kubernetes.io/managed-by=eemt-web` and
`org.eemt/instance=<hash of the namespace, claim and database path>`.

## Cleanup

`cleanup_jobs.py` and `POST /api/cleanup` share one function and the app's database:

```bash
python web-interface/cleanup_jobs.py --data-dir "$EEMT_DATA_DIR"           # report only
python web-interface/cleanup_jobs.py --data-dir "$EEMT_DATA_DIR" --apply   # delete
```

Completed jobs older than the success retention lose their results and ZIP but keep
their row; failed and cancelled jobs older than the failed retention are removed
entirely; uploads go once no job still needs them. Result directories and ZIPs whose
job row is gone are removed after the failed retention, stale temporary ZIPs after a
day. Schedule it with the host's own scheduler; nothing in this directory installs a
cron job.

## Tests

`tests/web/` (FastAPI test client with a fake backend, a stub `docker` executable,
all state in temporary directories); CI: `.github/workflows/web.yml`. The
Kubernetes backend is tested in `tests/kubernetes/` against a fake API server, and
on a kind cluster by `.github/workflows/kubernetes.yml`.
