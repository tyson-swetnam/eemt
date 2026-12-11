// SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
//
// SPDX-License-Identifier: BSD-3-Clause

// Helpers shared by the submission page (app.js) and the monitor (monitor.js).
//
// Output rule (checked by tests/web/test_frontend.py): every value interpolated
// into an HTML template goes through escapeHtml() or num(); server strings are
// otherwise only ever assigned with textContent. Event handlers are attached in
// JavaScript (data-action attributes), never written into HTML.

'use strict';

const TOKEN_KEY = 'eemt-api-token';

function escapeHtml(value) {
    return String(value ?? '')
        .replaceAll('&', '&amp;')
        .replaceAll('<', '&lt;')
        .replaceAll('>', '&gt;')
        .replaceAll('"', '&quot;')
        .replaceAll("'", '&#39;');
}

// A finite number for interpolation into HTML/CSS (anything else becomes 0).
function num(value) {
    const n = Number(value);
    return Number.isFinite(n) ? n : 0;
}

function getToken() {
    try {
        return sessionStorage.getItem(TOKEN_KEY) || '';
    } catch (e) {
        return '';
    }
}

function setToken(token) {
    try {
        if (token) {
            sessionStorage.setItem(TOKEN_KEY, token);
        } else {
            sessionStorage.removeItem(TOKEN_KEY);
        }
    } catch (e) {
        // Storage unavailable (private mode): the token lives in the input only.
    }
}

// Wire the "API token" input in the page header to session storage.
function setupTokenInput() {
    const input = document.getElementById('api_token');
    if (!input) return;
    input.value = getToken();
    input.addEventListener('change', () => setToken(input.value.trim()));
}

function currentToken() {
    const input = document.getElementById('api_token');
    const typed = input ? input.value.trim() : '';
    return typed || getToken();
}

function authHeaders(extra = {}) {
    const token = currentToken();
    return token ? { ...extra, Authorization: 'Bearer ' + token } : { ...extra };
}

// fetch() with the API token; destructive endpoints answer 401 without it.
function apiFetch(url, options = {}) {
    return fetch(url, { ...options, headers: authHeaders(options.headers || {}) });
}

// Error text from a response whose body may be JSON ({detail}) or not.
async function responseError(response) {
    const text = await response.text();
    let detail = text;
    try {
        const body = JSON.parse(text);
        detail = body.detail ?? text;
    } catch (e) {
        // not JSON: keep the text
    }
    if (Array.isArray(detail)) {
        detail = detail.map((d) => (typeof d === 'string' ? d : d.msg || JSON.stringify(d))).join('; ');
    }
    if (response.status === 401) {
        detail = 'API token missing or wrong (enter it at the top of the page)';
    }
    return response.status + ': ' + String(detail).slice(0, 300);
}

function formatTime(iso) {
    if (!iso) return '-';
    const d = new Date(iso);
    return Number.isNaN(d.getTime()) ? '-' : d.toLocaleString();
}

const STATUS_BADGE = {
    pending: 'bg-warning text-dark',
    running: 'bg-info text-dark',
    completed: 'bg-success',
    failed: 'bg-danger',
    cancelled: 'bg-secondary',
};

function statusBadgeClass(status) {
    return STATUS_BADGE[status] || 'bg-secondary';
}

// Copy text; falls back to a selection copy where navigator.clipboard is
// missing (plain HTTP from a non-localhost address).
async function copyText(text) {
    if (navigator.clipboard && window.isSecureContext) {
        await navigator.clipboard.writeText(text);
        return;
    }
    const area = document.createElement('textarea');
    area.value = text;
    area.setAttribute('readonly', '');
    area.style.position = 'fixed';
    area.style.opacity = '0';
    document.body.appendChild(area);
    area.select();
    const ok = document.execCommand('copy');
    area.remove();
    if (!ok) throw new Error('copy not supported');
}

function showToast(message, type = 'info') {
    let container = document.getElementById('toast-container');
    if (!container) {
        container = document.createElement('div');
        container.id = 'toast-container';
        container.className = 'toast-container position-fixed bottom-0 end-0 p-3';
        container.style.zIndex = '1080';
        document.body.appendChild(container);
    }
    const toast = document.createElement('div');
    toast.className = `toast align-items-center text-white bg-${escapeHtml(type)} border-0 show`;
    toast.setAttribute('role', 'alert');
    const row = document.createElement('div');
    row.className = 'd-flex';
    const body = document.createElement('div');
    body.className = 'toast-body';
    body.textContent = message;
    const close = document.createElement('button');
    close.type = 'button';
    close.className = 'btn-close btn-close-white me-2 m-auto';
    close.addEventListener('click', () => toast.remove());
    row.append(body, close);
    toast.append(row);
    container.append(toast);
    setTimeout(() => toast.remove(), 5000);
}
