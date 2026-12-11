#!/usr/bin/env bash
# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
#
# Check the EEMT Helm chart without a cluster:
#   1. helm lint --strict and helm template for each value set below
#      (alpine/helm, digest-pinned, no network);
#   2. kubeconform -strict on every render (digest-pinned; it downloads the
#      Kubernetes JSON schemas for KUBE_VERSION, so this step needs the network).
# Each render is also kept in OUT_DIR (default: a temporary directory) for review.
#
# Usage: docker/kubernetes/check-chart.sh [OUT_DIR]
set -euo pipefail

HELM_IMAGE="alpine/helm:4.3.3@sha256:7a67b35df96f2ebc295072d4748a82853224c8ea70eed5aaddc107482d0589ba"
KUBECONFORM_IMAGE="ghcr.io/yannh/kubeconform:v0.8.0@sha256:faffaf43f95aa6425306e1ab8d6fcad72acb9049158f38e574c085ea1ec0f64e"
KUBE_VERSION="${KUBE_VERSION:-1.37.0}"  # kind v0.33.0 default node image

here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
if [[ -n "${1:-}" ]]; then
    out="$(mkdir -p "$1" && cd "$1" && pwd)"
else
    out="$(mktemp -d)"
    trap 'rm -rf "${out}"' EXIT
fi

# name|helm --set arguments (space-separated) for one render
sets=(
    "default|"
    "workers|workQueue.workers.enabled=true workQueue.workers.managerHost=manager.example.org workQueue.workers.passwordSecret=eemt-wq-password"
    "options|image.registry=registry.example.org/eemt image.pullSecrets={regcred} apiToken.existingSecret=eemt-api-token persistence.accessMode=ReadWriteMany persistence.storageClass=nfs persistence.keep=false service.type=NodePort web.nodeSelector.disk=ssd web.tolerations[0].key=gpu web.tolerations[0].operator=Exists jobs.nodeSelector.pool=batch jobs.tolerations[0].key=batch jobs.tolerations[0].operator=Exists"
    "existing-claim|persistence.existingClaim=shared-data fullnameOverride=science"
)

run=(docker run --rm --label eemt-work=1 --user "$(id -u):$(id -g)" -e HOME=/tmp)

script='set -eu
helm lint --strict /charts/eemt
'
for entry in "${sets[@]}"; do
    name="${entry%%|*}"
    args=""
    for s in ${entry#*|}; do args="${args} --set ${s}"; done
    script+="echo \"== render ${name}\"
helm lint --strict /charts/eemt${args} >/dev/null
helm template eemt /charts/eemt --namespace eemt${args} > /out/${name}.yaml
"
done

echo "== helm lint and helm template (${HELM_IMAGE%%@*})"
"${run[@]}" --name "eemt-chart-helm-$$" --network none \
    -v "${here}/helm:/charts:ro" -v "${out}:/out" \
    --entrypoint sh "${HELM_IMAGE}" -c "${script}"

echo "== kubeconform -strict, Kubernetes ${KUBE_VERSION} (${KUBECONFORM_IMAGE%%@*})"
renders=()
for entry in "${sets[@]}"; do renders+=("/out/${entry%%|*}.yaml"); done
"${run[@]}" --name "eemt-chart-kubeconform-$$" \
    -v "${out}:/out:ro" "${KUBECONFORM_IMAGE}" \
    -strict -summary -kubernetes-version "${KUBE_VERSION}" "${renders[@]}"
