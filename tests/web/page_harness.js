// SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
//
// SPDX-License-Identifier: BSD-3-Clause

// Loads common.js and app.js into a vm context with a minimal fake document and
// prints the JSON result of one scenario (tests/web/test_frontend_node.py).
// usage: node page_harness.js <fields-json> <scenario> <static-dir>

const fs = require('fs');
const vm = require('vm');
const fields = JSON.parse(process.argv[2]);
const scenario = process.argv[3];
const el = (id) => ({
    id, value: fields[id] ?? '', textContent: '', className: '', style: {}, dataset: {},
    classList: { add() {}, remove() {}, toggle() {} },
    addEventListener() {}, replaceChildren() {}, append() {}, querySelector: () => el('x'),
});
const elements = {};
const document = {
    getElementById: (id) => (elements[id] ??= el(id)),
    querySelector: (sel) => (sel.includes(':checked') ? { value: fields.workflow } : null),
    querySelectorAll: () => [],
    addEventListener() {},
    createElement: () => el('new'),
    body: el('body'),
};
const ctx = vm.createContext({
    document, console, setTimeout, clearTimeout, setInterval, clearInterval,
    sessionStorage: { getItem: () => null, setItem() {}, removeItem() {} },
    window: {}, navigator: {}, Date, Number, String, JSON, Math, Array, Object,
});
const src = ['common.js', 'app.js'].map((f) => fs.readFileSync(process.argv[4] + '/' + f, 'utf8'));
const tail = {
    escape: "JSON.stringify([escapeHtml(`<a href=\"x\">'&`), num('1e2'), num('x'), num(null)])",
    form: "state.uploadId = fields.upload || ''; JSON.stringify(collectForm())",
};
vm.runInContext('const fields = ' + JSON.stringify(fields) + ';\n' + src.join('\n'), ctx, { filename: 'page.js' });
process.stdout.write(vm.runInContext(tail[scenario], ctx));
