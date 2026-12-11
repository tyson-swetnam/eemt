// SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
//
// SPDX-License-Identifier: BSD-3-Clause

// EEMT job monitor. Needs common.js. Row buttons carry data-action/data-job
// attributes and are handled by one delegated listener (no inline handlers).

'use strict';

let autoRefreshTimer = null;
let pendingDelete = null;

document.addEventListener('DOMContentLoaded', () => {
    setupTokenInput();
    document.getElementById('refresh_btn').addEventListener('click', refreshJobs);
    document.getElementById('auto_refresh').addEventListener('change', toggleAutoRefresh);
    document.getElementById('jobs_table_body').addEventListener('click', onRowAction);
    document.getElementById('download_btn_container').addEventListener('click', onRowAction);
    document.getElementById('confirm_delete').addEventListener('click', confirmDelete);
    toggleAutoRefresh();
    refreshJobs();
});

function toggleAutoRefresh() {
    clearInterval(autoRefreshTimer);
    autoRefreshTimer = null;
    if (document.getElementById('auto_refresh').checked) {
        autoRefreshTimer = setInterval(refreshJobs, 5000);
    }
}

async function refreshJobs() {
    try {
        const response = await fetch('/api/jobs');
        if (!response.ok) throw new Error(await responseError(response));
        const jobs = await response.json();
        updateSummary(jobs);
        updateTable(jobs);
        document.getElementById('last_updated').textContent = new Date().toLocaleTimeString();
    } catch (error) {
        showToast('Failed to load jobs: ' + error.message, 'danger');
    }
}

function updateSummary(jobs) {
    const counts = { pending: 0, running: 0, completed: 0, failed: 0 };
    jobs.forEach((job) => {
        const key = job.status === 'cancelled' ? 'failed' : job.status;
        if (key in counts) counts[key] += 1;
    });
    Object.entries(counts).forEach(([key, n]) => {
        document.getElementById(key + '_count').textContent = String(n);
    });
}

function actionButton(action, jobId, cls, icon, title) {
    return `<button type="button" class="btn ${escapeHtml(cls)}" data-action="${escapeHtml(action)}"
        data-job="${escapeHtml(jobId)}" title="${escapeHtml(title)}"><i class="bi ${escapeHtml(icon)}"></i></button>`;
}

function downloadLink(jobId, cls, label) {
    const url = '/api/jobs/' + encodeURIComponent(jobId) + '/results';
    return `<a class="btn ${escapeHtml(cls)}" href="${escapeHtml(url)}" download
        title="Download results">${escapeHtml(label)}<i class="bi bi-download"></i></a>`;
}

function progressCell(job) {
    if (job.status === 'running') {
        return `<div class="d-flex align-items-center">
            <div class="progress me-2" style="width: 60px; height: 6px;">
                <div class="progress-bar" style="width: ${num(job.progress)}%"></div>
            </div><small>${num(job.progress)}%</small></div>`;
    }
    return `<span class="text-muted">${escapeHtml(job.status === 'completed' ? '100%' : '-')}</span>`;
}

function jobRow(job) {
    const active = job.status === 'pending' || job.status === 'running';
    const buttons = [actionButton('details', job.id, 'btn-outline-primary', 'bi-eye', 'View details')];
    if (job.status === 'completed') buttons.push(downloadLink(job.id, 'btn-outline-success', ''));
    buttons.push(active
        ? actionButton('cancel', job.id, 'btn-outline-warning', 'bi-stop-circle', 'Cancel job')
        : actionButton('delete', job.id, 'btn-outline-danger', 'bi-trash', 'Delete job'));
    return `<tr class="job-row">
        <td><code class="small">${escapeHtml(job.id.slice(0, 8))}</code>`
        + actionButton('copy', job.id, 'btn-sm btn-outline-secondary ms-1', 'bi-clipboard', 'Copy full ID')
        + `</td>
        <td><span class="badge bg-primary">${escapeHtml(job.workflow_type.toUpperCase())}</span></td>
        <td><span class="text-truncate d-inline-block" style="max-width: 180px;"
            title="${escapeHtml(job.dem_name)}">${escapeHtml(job.dem_name)}</span></td>
        <td><span class="badge ${escapeHtml(statusBadgeClass(job.status))}">${escapeHtml(job.status)}</span></td>
        <td>` + progressCell(job) + `</td>
        <td><small>${escapeHtml(formatTime(job.created_at))}</small></td>
        <td><div class="btn-group btn-group-sm">` + buttons.join('') + '</div></td></tr>';
}

function updateTable(jobs) {
    const tbody = document.getElementById('jobs_table_body');
    if (jobs.length === 0) {
        tbody.innerHTML = '<tr><td colspan="7" class="text-center text-muted">No jobs found</td></tr>';
        return;
    }
    tbody.innerHTML = jobs.map(jobRow).join('');
}

async function onRowAction(event) {
    const button = event.target.closest('button[data-action]');
    if (!button) return;
    const jobId = button.dataset.job;
    switch (button.dataset.action) {
    case 'details':
        showJobDetails(jobId);
        break;
    case 'cancel':
        cancelJob(jobId);
        break;
    case 'delete':
        pendingDelete = jobId;
        bootstrap.Modal.getOrCreateInstance(document.getElementById('deleteModal')).show();
        break;
    case 'copy':
        try {
            await copyText(jobId);
            showToast('Job ID copied', 'success');
        } catch (error) {
            showToast('Could not copy: ' + jobId, 'warning');
        }
        break;
    default:
        break;
    }
}

function detailRow(label, value) {
    return `<tr><td><strong>${escapeHtml(label)}</strong></td><td>${escapeHtml(value)}</td></tr>`;
}

async function showJobDetails(jobId) {
    try {
        const response = await fetch('/api/jobs/' + encodeURIComponent(jobId));
        if (!response.ok) throw new Error(await responseError(response));
        const job = await response.json();
        const p = job.parameters || {};
        const info = [
            detailRow('Job ID', job.id),
            detailRow('Type', job.workflow_type),
            detailRow('DEM file', job.dem_name),
            detailRow('Status', job.status),
            detailRow('Exit status', job.exit_code ?? '-'),
            detailRow('Progress', num(job.progress) + '%'),
            detailRow('Created', formatTime(job.created_at)),
            detailRow('Started', formatTime(job.started_at)),
            detailRow('Finished', formatTime(job.completed_at)),
        ];
        const params = [
            detailRow('Time step', (p.step_minutes ?? p.step) + ' minutes'),
            detailRow('Linke turbidity', p.linke_value),
            detailRow('Surface albedo', p.albedo_value),
            detailRow('CPU threads', p.num_threads),
        ];
        if (job.workflow_type === 'eemt') {
            params.push(detailRow('Years', p.start_year + '-' + p.end_year));
        }
        let html = '<div class="row"><div class="col-md-6"><h6>Job</h6><table class="table table-sm">'
            + info.join('') + '</table></div><div class="col-md-6"><h6>Parameters</h6>'
            + '<table class="table table-sm">' + params.join('') + '</table></div></div>';
        if (job.error_message) {
            html += `<div class="alert alert-danger mt-3"><h6>Error</h6>
                <pre class="mb-0">${escapeHtml(job.error_message)}</pre></div>`;
        }
        document.getElementById('job_details_content').innerHTML = html;
        const download = document.getElementById('download_btn_container');
        download.innerHTML = job.status === 'completed'
            ? downloadLink(job.id, 'btn-success', 'Download results ')
            : '';
        bootstrap.Modal.getOrCreateInstance(document.getElementById('jobDetailsModal')).show();
    } catch (error) {
        showToast('Failed to load job details: ' + error.message, 'danger');
    }
}

async function cancelJob(jobId) {
    if (!window.confirm('Cancel this job? Its container is stopped.')) return;
    try {
        const response = await apiFetch('/api/jobs/' + encodeURIComponent(jobId) + '/cancel', {
            method: 'POST',
        });
        if (!response.ok) throw new Error(await responseError(response));
        showToast('Job cancelled', 'success');
        refreshJobs();
    } catch (error) {
        showToast('Failed to cancel: ' + error.message, 'danger');
    }
}

async function confirmDelete() {
    const jobId = pendingDelete;
    pendingDelete = null;
    const modal = bootstrap.Modal.getOrCreateInstance(document.getElementById('deleteModal'));
    if (!jobId) {
        modal.hide();
        return;
    }
    try {
        const response = await apiFetch('/api/jobs/' + encodeURIComponent(jobId), {
            method: 'DELETE',
        });
        if (!response.ok) throw new Error(await responseError(response));
        showToast('Job deleted', 'success');
        modal.hide();
        refreshJobs();
    } catch (error) {
        showToast('Failed to delete: ' + error.message, 'danger');
    }
}
