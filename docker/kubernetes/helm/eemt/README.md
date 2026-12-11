# EEMT Helm chart

Runs the EEMT web interface on Kubernetes. Each solar or EEMT workflow run submitted
through the web interface becomes one Kubernetes Job of the workflow image; the web
pod and the Job pods share one PersistentVolumeClaim. The chart and image versions
follow `docker/VERSION` (3.0.0).

What it installs (all in the release namespace):

| Object | Name | Purpose |
|---|---|---|
| Deployment | `<release>-eemt-web` | the web app (`eemt-web` image), one replica, `EEMT_BACKEND=kubernetes` |
| Service | `<release>-eemt-web` | ClusterIP, port 5000 |
| ServiceAccount | `<release>-eemt-web` | identity of the web pod only |
| Role, RoleBinding | `<release>-eemt-jobs` | `jobs`: create, get, list, delete; `pods`: list; `pods/log`: get |
| PersistentVolumeClaim | `<release>-eemt-data` | job database, uploads, results (kept on uninstall) |
| Deployment (optional) | `<release>-eemt-wq-worker` | Work Queue workers, off by default (see below) |

The release name `eemt` gives the names `eemt-web`, `eemt-jobs`, `eemt-data`.

## Images

The chart uses `eemt-web:<appVersion>` and `eemt:<appVersion>`, the tags
`docker/build.sh` gives. Nothing publishes them to a registry. Either load them into
the cluster's nodes (kind: `kind load docker-image eemt-web:3.0.0 eemt:3.0.0`), or
push them to a registry you control and set `image.registry` (for example
`--set image.registry=ghcr.io/example`; add `image.pullSecrets` if it is private:
the web pod and every workflow Job pod use them).

## Install

```bash
docker/build.sh workflow && docker/build.sh web
kubectl create namespace eemt
# Optional: your own API token (otherwise one is generated in the data volume).
kubectl -n eemt create secret generic eemt-api-token --from-literal=token="$(openssl rand -hex 32)"
helm install eemt docker/kubernetes/helm/eemt -n eemt --set apiToken.existingSecret=eemt-api-token
kubectl -n eemt rollout status deploy/eemt-web
kubectl -n eemt port-forward service/eemt-web 5000:5000   # http://127.0.0.1:5000/
```

`helm install` prints these commands again (NOTES), including how to read the token.

## Values

| Key | Default | Meaning |
|---|---|---|
| `image.registry` | `""` | registry prefix of both images |
| `image.pullPolicy` | `IfNotPresent` | for the web pod and the workflow Jobs |
| `image.pullSecrets` | `[]` | names of existing image pull Secrets (web pod and Job pods) |
| `image.web.repository`, `image.web.tag` | `eemt-web`, appVersion | web image |
| `image.workflow.repository`, `image.workflow.tag` | `eemt`, appVersion | workflow image (`EEMT_WORKFLOW_IMAGE`) |
| `apiToken.existingSecret`, `apiToken.key` | `""`, `token` | Secret holding the API token; empty: generated at `/data/api-token` |
| `podSecurityContext.runAsUser`, `.runAsGroup`, `.fsGroup` | 1000 | user and `fsGroup` of the web pod and of every Job pod |
| `web.maxUploadMB` | 2048 | largest DEM upload |
| `web.resources`, `web.nodeSelector` | see `values.yaml` | web pod resources and placement |
| `web.tolerations` | `[]` | tolerations of the web pod, also given to Job pods (with `ReadWriteOnce` they run on its node) |
| `service.type`, `service.port` | `ClusterIP`, 5000 | the web Service |
| `jobs.memory` | `8Gi` | memory request and limit of a Job pod |
| `jobs.maxCpus` | 4 | CPU request and limit of a Job pod: the job's thread count, capped here |
| `jobs.ttlSecondsAfterFinished` | 3600 | backstop; the web app deletes finished Jobs itself |
| `jobs.startTimeoutSeconds` | 900 | a Job pod not started by then (counted from the Job's creation) fails its job |
| `jobs.nodeSelector` | `{}` | `nodeSelector` of Job pods |
| `jobs.tolerations` | `[]` | tolerations of Job pods, added to `web.tolerations` |
| `jobs.affinity` | `{}` | `affinity` of Job pods; with `ReadWriteOnce` the node pin is added to each required node term |
| `persistence.existingClaim` | `""` | use this claim instead of creating one |
| `persistence.size`, `persistence.storageClass` | `20Gi`, `""` | new claim (`""`: default class, `-`: none) |
| `persistence.accessMode` | `ReadWriteOnce` | `ReadWriteOnce` or `ReadWriteMany` |
| `persistence.keep` | `true` | annotate the claim `helm.sh/resource-policy: keep` |

`values.schema.json` rejects unknown keys and out-of-range values.

### Storage

With `ReadWriteOnce` (the default, which kind, k3s local-path and cloud block
storage provide) the volume is attached to one node, so the web app pins every Job
pod to the web pod's node (`EEMT_K8S_NODE_NAME`). With a `ReadWriteMany` class (NFS,
CephFS, EFS, Azure Files) set `persistence.accessMode=ReadWriteMany` and Job pods may
run on any node. `ReadWriteOncePod` cannot work: Job pods mount the same claim.

## Work Queue workers (optional)

The web app's jobs run in local batch mode. For workflows you run yourself in Work
Queue mode (`eemt-workflow solar|eemt ... --batch-type wq --password-file FILE
--port 9123`, the manager), the chart can run workers that connect to that manager:

```bash
eemt-workflow wq-password init     # random secret, mode 0600, in $XDG_CONFIG_HOME/eemt/wq-password
kubectl -n eemt create secret generic eemt-wq-password \
  --from-file=password="${XDG_CONFIG_HOME:-$HOME/.config}/eemt/wq-password"
helm upgrade eemt docker/kubernetes/helm/eemt -n eemt --reuse-values \
  --set workQueue.workers.enabled=true \
  --set workQueue.workers.managerHost=manager.example.org \
  --set workQueue.workers.passwordSecret=eemt-wq-password
```

Each worker runs `work_queue_worker --password=/etc/eemt-wq/password --workdir=/work
--timeout=<idleTimeoutSeconds> --cores --memory --disk <host> <port>` in the workflow
image. It connects to that address only (no catalog server, no project name), and
advertises its own container limits (downward API), so `resources.limits` must set
`cpu`, `memory` and `ephemeral-storage`. Install fails without a manager address or
password Secret; there is no default password. Worker pods get no service-account
token. GPUs: add e.g. `nvidia.com/gpu: 1` under `workQueue.workers.resources.limits`.

| Key | Default | Meaning |
|---|---|---|
| `workQueue.workers.enabled` | `false` | run the worker Deployment |
| `workQueue.workers.replicas` | 1 | number of workers |
| `workQueue.workers.managerHost`, `.managerPort` | `""`, 9123 | manager address (required) |
| `workQueue.workers.passwordSecret`, `.passwordKey` | `""`, `password` | existing Secret with the password (required) |
| `workQueue.workers.idleTimeoutSeconds` | 86400 | worker exits after this long idle (then restarts) |
| `workQueue.workers.resources`, `.nodeSelector`, `.tolerations` | see `values.yaml` | worker pod resources and scheduling |

## How a job runs

The web pod creates `batch/v1` Job `eemt-job-<job id>` (labels
`app.kubernetes.io/part-of=eemt`, `app.kubernetes.io/managed-by=eemt-web`,
`org.eemt/job-id`), which runs `eemt-workflow solar|eemt ...` with the DEM mounted
read-only at `/data/input/<file>` and the job's result directory at `/data/output`
(`subPath` on the shared claim). The job status is the exit code of the Job pod's
`workflow` container; an image pull failure or a pod that cannot be scheduled fails
the job with Kubernetes' reason. Cancel deletes the Job (background propagation).
Job pods get no service-account token, run as non-root (`podSecurityContext`,
including its `fsGroup`), drop all capabilities and use the RuntimeDefault seccomp
profile. They pull the workflow image with `image.pullSecrets` and are scheduled
with `web.tolerations` plus `jobs.tolerations`, `jobs.nodeSelector` and
`jobs.affinity`; their CPU and memory are `jobs.maxCpus` (capped thread count) and
`jobs.memory`.

```bash
kubectl -n eemt get jobs,pods -l app.kubernetes.io/part-of=eemt,app.kubernetes.io/managed-by=eemt-web
```

## Clean-up of old jobs

The retention clean-up is the web image's `cleanup_jobs.py` on the same data
directory the web pod uses (`/data`); it reports only, unless `--apply` is given:

```bash
kubectl -n eemt exec deploy/eemt-web -- python /app/cleanup_jobs.py --data-dir /data
kubectl -n eemt exec deploy/eemt-web -- python /app/cleanup_jobs.py --data-dir /data --apply
```

`POST /api/cleanup` (with the token) runs the same function.

## Uninstall

```bash
helm uninstall eemt -n eemt
kubectl -n eemt delete pvc eemt-data      # only if the data should go too
```

`helm uninstall` leaves the data claim (`helm.sh/resource-policy: keep`); it never
deletes the namespace or anything the release did not create.

## Checks

`docker/kubernetes/check-chart.sh [OUT_DIR]` runs `helm lint --strict` and
`helm template` for several value sets, then kubeconform `-strict` against the
Kubernetes 1.37 schemas (`KUBE_VERSION` to change), all in digest-pinned
containers. `tests/kubernetes/` tests the rendered chart (with `helm` on `PATH`) and
the Job backend against a fake Kubernetes API. `.github/workflows/kubernetes.yml`
builds both images from the checkout, loads them into a throw-away kind v0.33.0
cluster (Kubernetes 1.37), installs the chart with a test token, submits a solar job
on a 16 x 16 synthetic DEM (`tests/kubernetes/make_dem.py`) through the web API,
and requires that the job completes, that its log is served, that its Kubernetes
Job is removed and that its results ZIP holds GeoTIFFs. A failed or cancelled job
fails the workflow after its record and log are printed.
