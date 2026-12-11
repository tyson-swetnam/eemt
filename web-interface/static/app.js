// SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
//
// SPDX-License-Identifier: BSD-3-Clause

// EEMT submission page: upload a DEM, submit a job, follow it.
// Needs common.js (escapeHtml, num, apiFetch, ...). Server strings reach the page
// only through textContent or escapeHtml(); see common.js.

'use strict';

const state = {
    uploadId: '',      // id of the DEM upload that finished last
    uploadXhr: null,   // upload in flight, aborted when another file is chosen
    hideTimer: null,   // hides the upload progress after success
    followId: null,    // the job shown in the job panel while it is active
    jobTimer: null,    // single polling loop for that job
    logTimer: null,    // single polling loop for its log
    serverCpus: null,
    ready: false,
};

document.addEventListener('DOMContentLoaded', () => {
    setupTokenInput();
    setupWorkflowCards();
    document.getElementById('dem_file').addEventListener('change', handleFileUpload);
    document.getElementById('jobForm').addEventListener('submit', handleJobSubmission);
    checkSystemStatus();
    loadRecentJobs();
    setInterval(checkSystemStatus, 15000);
    setInterval(loadRecentJobs, 10000);
});

// --- workflow selection ---------------------------------------------------------

function selectedWorkflow() {
    const checked = document.querySelector('input[name="workflow_type"]:checked');
    return checked ? checked.value : 'solar';
}

function updateWorkflowSelection(workflow) {
    document.querySelectorAll('.workflow-card').forEach((card) => {
        card.classList.toggle('active', card.dataset.workflow === workflow);
    });
    const eemt = workflow === 'eemt';
    document.getElementById('eemt_params').style.display = eemt ? 'block' : 'none';
    document.getElementById('workflow_info_eemt').style.display = eemt ? 'block' : 'none';
    document.getElementById('workflow_info_solar').style.display = eemt ? 'none' : 'block';
}

function setupWorkflowCards() {
    document.querySelectorAll('.workflow-card').forEach((card) => {
        card.addEventListener('click', () => {
            const radio = document.getElementById('workflow_' + card.dataset.workflow);
            if (radio) {
                radio.checked = true;
                updateWorkflowSelection(radio.value);
            }
        });
    });
    document.querySelectorAll('input[name="workflow_type"]').forEach((radio) => {
        radio.addEventListener('change', () => {
            if (radio.checked) updateWorkflowSelection(radio.value);
        });
    });
    updateWorkflowSelection(selectedWorkflow());
}

// --- system status -------------------------------------------------------------

// valueHtml must itself be built from escaped templates.
function statusRow(icon, label, valueHtml) {
    return `<div class="d-flex justify-content-between align-items-center mb-2">
        <span><i class="bi ${escapeHtml(icon)}"></i> ${escapeHtml(label)}</span><span>`
        + valueHtml + '</span></div>';
}

async function checkSystemStatus() {
    const box = document.getElementById('system_status');
    const stamp = document.getElementById('status-update-time');
    try {
        const response = await fetch('/api/system/status');
        if (!response.ok) throw new Error(await responseError(response));
        const st = await response.json();
        state.ready = Boolean(st.ready);
        if (st.server_cpus && state.serverCpus === null) {
            state.serverCpus = num(st.server_cpus);
            const threads = document.getElementById('num_threads');
            threads.value = Math.min(4, state.serverCpus);
            document.getElementById('num_threads_help').textContent =
                'Parallel tasks on the server (it has ' + state.serverCpus + ' CPUs)';
        }
        const ok = '<i class="bi bi-check-circle-fill text-success"></i> ';
        const bad = '<i class="bi bi-x-circle-fill text-danger"></i> ';
        // image_exists is null when the backend cannot check it (Kubernetes pulls
        // the image when a job starts; a pull failure fails that job).
        const unknown = '<i class="bi bi-question-circle text-secondary"></i> ';
        const image = st.image_exists === null ? unknown : (st.image_exists ? ok : bad);
        const backend = st.backend === 'kubernetes' ? 'Kubernetes' : 'Docker';
        const rows = [
            statusRow('bi-box', backend, st.docker_available ? ok + 'available' : bad + 'unavailable'),
            statusRow('bi-layers', 'Workflow image',
                image + `<code>${escapeHtml(st.image_name)}</code>`),
            statusRow('bi-cpu', 'Server CPUs', `${num(st.server_cpus)}`),
            statusRow('bi-activity', 'Active jobs', `${num(st.active_jobs)}`),
        ];
        if (!state.ready && st.detail) {
            rows.push(`<div class="alert alert-warning small p-2 mb-0">${escapeHtml(st.detail)}</div>`);
        }
        box.innerHTML = rows.join('');
        document.getElementById('active_workflows').style.display =
            num(st.active_jobs) > 0 ? 'block' : 'none';
        if (num(st.active_jobs) > 0) updateActiveWorkflows();
    } catch (error) {
        state.ready = false;
        box.textContent = 'System check failed: ' + error.message;
    }
    // Re-evaluated on every poll: a later "ready" re-enables submission.
    const submitBtn = document.getElementById('submitBtn');
    if (!submitBtn.dataset.busy) submitBtn.disabled = !state.ready;
    stamp.textContent = new Date().toLocaleTimeString();
}

async function updateActiveWorkflows() {
    const list = document.getElementById('active_workflows_list');
    try {
        const response = await fetch('/api/jobs?status=running');
        if (!response.ok) return;
        const jobs = await response.json();
        list.innerHTML = jobs.map((job) => `
            <div class="workflow-item">
                <div class="d-flex justify-content-between align-items-center">
                    <div><strong>${escapeHtml(job.workflow_type.toUpperCase())}</strong>
                        <span class="text-muted small ms-2">${escapeHtml(job.id.slice(0, 8))}</span></div>
                    <span class="badge bg-info">${num(job.progress)}%</span>
                </div>
                <div class="text-muted small mt-1">${escapeHtml(job.dem_name)}
                    &bull; started ${escapeHtml(relativeTime(job.started_at))}</div>
            </div>`).join('');
    } catch (error) {
        list.textContent = 'Could not load active workflows';
    }
}

function relativeTime(iso) {
    if (!iso) return 'not yet';
    const seconds = Math.floor((Date.now() - new Date(iso).getTime()) / 1000);
    if (!Number.isFinite(seconds) || seconds < 60) return 'just now';
    if (seconds < 3600) return Math.floor(seconds / 60) + 'm ago';
    if (seconds < 86400) return Math.floor(seconds / 3600) + 'h ago';
    return Math.floor(seconds / 86400) + 'd ago';
}

// --- upload ----------------------------------------------------------------------

function formatSize(bytes) {
    if (bytes < 1024) return bytes.toFixed(0) + ' B';
    if (bytes < 1024 * 1024) return (bytes / 1024).toFixed(1) + ' KB';
    return (bytes / (1024 * 1024)).toFixed(1) + ' MB';
}

function setUploadStatus(text, cls) {
    const el = document.getElementById('upload_status');
    el.textContent = text;
    el.className = 'text-center ' + cls;
}

function showUploadProgress(visible) {
    document.getElementById('upload_progress_container').style.display = visible ? 'block' : 'none';
    document.getElementById('upload_details').style.display = visible ? 'block' : 'none';
}

function handleFileUpload(event) {
    const file = event.target.files[0];
    // A new choice invalidates the previous upload, finished or not.
    if (state.uploadXhr) state.uploadXhr.abort();
    clearTimeout(state.hideTimer);
    state.uploadId = '';
    if (!file) {
        setUploadStatus('No file selected', 'text-muted');
        showUploadProgress(false);
        return;
    }
    const name = file.name.toLowerCase();
    if (!name.endsWith('.tif') && !name.endsWith('.tiff')) {
        setUploadStatus('Not a GeoTIFF (.tif or .tiff)', 'text-danger');
        showUploadProgress(false);
        event.target.value = '';
        return;
    }
    const bar = document.getElementById('upload_progress_bar');
    const barText = bar.querySelector('.progress-text');
    const speed = document.getElementById('upload_speed');
    const started = Date.now();
    setUploadStatus('Uploading ' + file.name, 'text-info');
    document.getElementById('upload_size').textContent = formatSize(file.size);
    speed.textContent = '';
    bar.style.width = '0%';
    barText.textContent = '0%';
    showUploadProgress(true);

    const xhr = new XMLHttpRequest();
    state.uploadXhr = xhr;
    xhr.upload.onprogress = (e) => {
        if (!e.lengthComputable) return;
        const pct = Math.round((e.loaded / e.total) * 100);
        bar.style.width = pct + '%';
        barText.textContent = pct + '%';
        const secs = (Date.now() - started) / 1000;
        if (secs > 0) speed.textContent = formatSize(e.loaded / secs) + '/s';
    };
    xhr.onload = () => {
        if (state.uploadXhr !== xhr) return; // superseded
        state.uploadXhr = null;
        let body = null;
        try {
            body = JSON.parse(xhr.responseText);
        } catch (e) {
            body = null;
        }
        if (xhr.status === 200 && body && body.upload_id) {
            state.uploadId = body.upload_id;
            setUploadStatus('Uploaded ' + file.name, 'text-success');
            bar.style.width = '100%';
            barText.textContent = '100%';
            state.hideTimer = setTimeout(() => showUploadProgress(false), 3000);
        } else {
            let detail = body && body.detail ? body.detail : xhr.statusText || 'error';
            if (xhr.status === 401) detail = 'API token missing or wrong';
            setUploadStatus('Upload failed (' + xhr.status + '): ' + detail, 'text-danger');
            showUploadProgress(false);
        }
    };
    const failed = (why) => () => {
        if (state.uploadXhr !== xhr) return;
        state.uploadXhr = null;
        setUploadStatus('Upload ' + why, 'text-danger');
        showUploadProgress(false);
    };
    xhr.onerror = failed('failed: network error');
    xhr.ontimeout = failed('timed out');
    xhr.onabort = () => {};
    xhr.open('POST', '/api/upload-file?filename=' + encodeURIComponent(file.name), true);
    const headers = authHeaders({ 'Content-Type': 'application/octet-stream' });
    Object.entries(headers).forEach(([k, v]) => xhr.setRequestHeader(k, v));
    xhr.send(file);
}

// --- submission ------------------------------------------------------------------

function showFormMessage(text, type) {
    const box = document.getElementById('form_messages');
    box.replaceChildren();
    if (!text) return;
    const div = document.createElement('div');
    div.className = 'alert alert-' + type + ' mb-0';
    div.textContent = text;
    box.append(div);
}

// Read a number field; returns null when empty or not a finite number.
function numberField(id) {
    const raw = document.getElementById(id).value.trim();
    if (raw === '') return null;
    const n = Number(raw);
    return Number.isFinite(n) ? n : null;
}

function collectForm() {
    const workflow = selectedWorkflow();
    const problems = [];
    if (state.uploadXhr) problems.push('wait for the upload to finish');
    else if (!state.uploadId) problems.push('choose a DEM file (it uploads on selection)');
    const step = numberField('step_minutes');
    const threads = numberField('num_threads');
    const linke = numberField('linke_value');
    const albedo = numberField('albedo_value');
    if (step === null || step < 1 || step > 60) problems.push('time step must be 1-60 minutes');
    if (threads === null || !Number.isInteger(threads) || threads < 1 || threads > 512) {
        problems.push('CPU threads must be a whole number 1-512');
    }
    if (linke === null || linke <= 0 || linke > 8) problems.push('Linke turbidity must be in (0, 8]');
    if (albedo === null || albedo < 0 || albedo > 1) problems.push('albedo must be in [0, 1]');
    const fields = {
        workflow_type: workflow,
        upload_id: state.uploadId,
        step_minutes: String(step),
        num_threads: String(threads),
        linke_value: String(linke),
        albedo_value: String(albedo),
    };
    if (workflow === 'eemt') {
        // Years are checked only for EEMT jobs; the hidden fields never block Solar.
        const start = numberField('start_year');
        const end = numberField('end_year');
        const last = new Date().getFullYear() - 1;
        if (start === null || end === null || !Number.isInteger(start) || !Number.isInteger(end)
            || start < 1980 || end > last || end < start) {
            problems.push('years must satisfy 1980 <= start <= end <= ' + last);
        }
        fields.start_year = String(start);
        fields.end_year = String(end);
    }
    return { problems, fields };
}

async function handleJobSubmission(event) {
    event.preventDefault();
    const { problems, fields } = collectForm();
    if (problems.length) {
        showFormMessage('Cannot submit: ' + problems.join('; '), 'danger');
        return;
    }
    showFormMessage('', 'info');
    const submitBtn = document.getElementById('submitBtn');
    submitBtn.dataset.busy = '1';
    submitBtn.disabled = true;
    try {
        const body = new FormData();
        Object.entries(fields).forEach(([k, v]) => body.append(k, v));
        const response = await apiFetch('/api/submit-job', { method: 'POST', body });
        if (!response.ok) throw new Error(await responseError(response));
        const result = await response.json();
        followJob(result.job_id);
        showFormMessage('Job submitted: ' + result.job_id, 'success');
        loadRecentJobs();
    } catch (error) {
        showFormMessage('Submission failed: ' + error.message, 'danger');
    } finally {
        delete submitBtn.dataset.busy;
        submitBtn.disabled = !state.ready;
    }
}

// --- following one job -------------------------------------------------------------

function stopFollowing() {
    state.followId = null;
    clearTimeout(state.jobTimer);
    clearTimeout(state.logTimer);
    state.jobTimer = null;
    state.logTimer = null;
}

function followJob(jobId) {
    stopFollowing(); // one job at a time: no competing loops on the same panel
    state.followId = jobId;
    const panel = document.getElementById('job_panel');
    panel.style.display = 'block';
    panel.dataset.jobId = jobId;
    document.getElementById('job_id_display').textContent = jobId;
    document.getElementById('job_log').textContent = '';
    const bar = document.getElementById('progress_bar');
    bar.className = 'progress-bar progress-bar-striped progress-bar-animated';
    setJobProgress(0);
    setJobStatus('Submitted, waiting to start...', 'info');
    pollJob(jobId);
    pollLog(jobId);
}

function setJobProgress(pct) {
    const p = Math.max(0, Math.min(100, num(pct)));
    document.getElementById('progress_bar').style.width = p + '%';
    document.getElementById('progress_text').textContent = p + '%';
}

function setJobStatus(text, type) {
    document.getElementById('job_status_details').className = 'alert alert-' + type + ' mb-2';
    document.getElementById('job_status_text').textContent = text;
}

async function pollJob(jobId) {
    if (state.followId !== jobId) return;
    let job = null;
    try {
        const response = await fetch('/api/jobs/' + encodeURIComponent(jobId));
        if (response.ok) job = await response.json();
    } catch (error) {
        job = null;
    }
    if (!job) {
        state.jobTimer = setTimeout(() => pollJob(jobId), 5000);
        return;
    }
    const bar = document.getElementById('progress_bar');
    setJobProgress(job.progress);
    if (job.status === 'pending' || job.status === 'running') {
        setJobStatus(job.status === 'pending' ? 'Waiting to start...'
            : 'Running (' + num(job.progress) + '% of the reported tasks)', 'info');
        state.jobTimer = setTimeout(() => pollJob(jobId), 2000);
        return;
    }
    bar.classList.remove('progress-bar-animated', 'progress-bar-striped');
    if (job.status === 'completed') {
        bar.classList.add('bg-success');
        setJobStatus('Completed. Download the results from the monitor.', 'success');
    } else if (job.status === 'cancelled') {
        bar.classList.add('bg-secondary');
        setJobStatus('Cancelled.', 'secondary');
    } else {
        bar.classList.add('bg-danger');
        setJobStatus('Failed: ' + (job.error_message || 'unknown error'), 'danger');
    }
    stopFollowing();
    fetchLog(jobId); // final output
    loadRecentJobs();
}

async function fetchLog(jobId) {
    try {
        const response = await fetch('/api/jobs/' + encodeURIComponent(jobId) + '/logs?tail=200');
        if (!response.ok) return;
        const text = await response.text();
        const log = document.getElementById('job_log');
        if (document.getElementById('job_panel').dataset.jobId === jobId) {
            log.textContent = text || '(no output yet)';
            log.scrollTop = log.scrollHeight;
        }
    } catch (error) {
        // keep the last output on a transient error
    }
}

async function pollLog(jobId) {
    if (state.followId !== jobId) return;
    await fetchLog(jobId);
    if (state.followId === jobId) {
        state.logTimer = setTimeout(() => pollLog(jobId), 3000);
    }
}

// --- recent jobs ---------------------------------------------------------------------

async function loadRecentJobs() {
    const container = document.getElementById('recent_jobs');
    try {
        const response = await fetch('/api/jobs?limit=5');
        if (!response.ok) return;
        const jobs = await response.json();
        if (jobs.length === 0) {
            container.innerHTML = '<div class="text-center text-muted"><p>No jobs submitted yet</p></div>';
            return;
        }
        container.innerHTML = jobs.map((job) => `
            <div class="d-flex justify-content-between align-items-center border-bottom py-2">
                <div class="flex-grow-1">
                    <strong>${escapeHtml(job.workflow_type.toUpperCase())}</strong>
                    <span class="text-muted small ms-2">${escapeHtml(job.id.slice(0, 8))}</span>
                    <div class="small text-muted mt-1">${escapeHtml(job.dem_name)}
                        &bull; ${escapeHtml(formatTime(job.created_at))}</div>
                </div>
                <span class="badge ${escapeHtml(statusBadgeClass(job.status))}">${escapeHtml(job.status)}</span>
            </div>`).join('');
    } catch (error) {
        container.textContent = 'Could not load recent jobs';
    }
}
