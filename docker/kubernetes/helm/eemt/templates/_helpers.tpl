{{/*
Names, labels and image references of the EEMT chart.
*/}}

{{- define "eemt.name" -}}
{{- default .Chart.Name .Values.nameOverride | trunc 63 | trimSuffix "-" }}
{{- end }}

{{/*
Release-scoped base name. Object names append a suffix (-web, -data, ...), so it
is kept to 50 characters.
*/}}
{{- define "eemt.fullname" -}}
{{- if .Values.fullnameOverride }}
{{- .Values.fullnameOverride | trunc 50 | trimSuffix "-" }}
{{- else }}
{{- $name := default .Chart.Name .Values.nameOverride }}
{{- if contains $name .Release.Name }}
{{- .Release.Name | trunc 50 | trimSuffix "-" }}
{{- else }}
{{- printf "%s-%s" .Release.Name $name | trunc 50 | trimSuffix "-" }}
{{- end }}
{{- end }}
{{- end }}

{{- define "eemt.selectorLabels" -}}
app.kubernetes.io/name: {{ include "eemt.name" . }}
app.kubernetes.io/instance: {{ .Release.Name }}
{{- end }}

{{- define "eemt.labels" -}}
helm.sh/chart: {{ printf "%s-%s" .Chart.Name .Chart.Version | replace "+" "_" | trunc 63 | trimSuffix "-" }}
{{ include "eemt.selectorLabels" . }}
app.kubernetes.io/version: {{ .Chart.AppVersion | quote }}
app.kubernetes.io/managed-by: {{ .Release.Service }}
app.kubernetes.io/part-of: eemt
{{- end }}

{{/*
Image reference: [registry/]repository:tag, tag defaulting to the appVersion
(= docker/VERSION). Call with (dict "root" $ "image" .Values.image.web).
*/}}
{{- define "eemt.image" -}}
{{- $tag := default .root.Chart.AppVersion .image.tag }}
{{- with .root.Values.image.registry }}
{{- printf "%s/%s:%s" (trimSuffix "/" .) $.image.repository $tag }}
{{- else }}
{{- printf "%s:%s" .image.repository $tag }}
{{- end }}
{{- end }}

{{- define "eemt.claimName" -}}
{{- default (printf "%s-data" (include "eemt.fullname" .)) .Values.persistence.existingClaim }}
{{- end }}

{{- define "eemt.webServiceAccount" -}}
{{- printf "%s-web" (include "eemt.fullname" .) }}
{{- end }}

{{/* Where the web pod mounts the shared volume (EEMT_DATA_DIR). */}}
{{- define "eemt.dataDir" -}}
/data
{{- end }}
