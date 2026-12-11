# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""Static checks of the pages and their JavaScript.

There is no JavaScript engine in the test environment, so the browser code is
checked by reading it:

* the escaping lint (F-C-342, F-C-277): every ``${...}`` in a JS file is
  ``escapeHtml(...)``, ``num(...)``; every value joined with ``+`` to an HTML
  fragment, every element of an array joined into HTML and every ``innerHTML``
  assignment is a literal, an escaping call, a call of an HTML builder (whose own
  templates are checked) or a reviewed expression; no inline event handlers and no
  other HTML sinks; Jinja autoescaping is never switched off;
* structural pins for the frontend defects that were fixed by rewriting the two
  scripts (each assertion names its finding). These catch a regression to the old
  code; they do not execute it.
"""

from __future__ import annotations

import re

import pytest
from web_helpers import WEB

pytestmark = pytest.mark.web

STATIC = WEB / "static"
TEMPLATES = WEB / "templates"
JS = sorted(STATIC.glob("*.js"))
SAFE_INTERPOLATION = re.compile(r"\$\{\s*(escapeHtml|num)\(")


def js(name: str) -> str:
    return (STATIC / name).read_text()


def strip_comments(source: str) -> str:
    source = re.sub(r"/\*.*?\*/", "", source, flags=re.S)
    return re.sub(r"(?m)^\s*//.*$", "", source)


@pytest.mark.parametrize("path", JS, ids=lambda p: p.name)
def test_every_interpolation_is_escaped(path) -> None:
    source = strip_comments(path.read_text())
    bad = []
    for m in re.finditer(r"\$\{", source):
        if not SAFE_INTERPOLATION.match(source, m.start()):
            line = source.count("\n", 0, m.start()) + 1
            bad.append(f"{path.name}:{line}: {source[m.start() : m.start() + 40]!r}")
    assert not bad, "unescaped interpolation:\n" + "\n".join(bad)


# --- concatenation lint ---------------------------------------------------------
#
# Functions that return HTML built only from literals and escaped interpolations
# (their bodies are covered by the checks here); their calls are safe operands.
HTML_BUILDERS = {
    "actionButton",
    "detailRow",
    "downloadLink",
    "jobRow",
    "progressCell",
    "statusRow",
}
# Arrays that are joined into HTML: every element must be a builder call or a
# template literal (checked by test_html_arrays_hold_only_builder_output).
HTML_ARRAYS = {"buttons", "info", "params", "rows"}
# Other operands reviewed by hand: statusRow's valueHtml parameter and the `image`
# icon constant in app.js are assembled from string literals and escaped templates.
REVIEWED_OPERANDS = {"valueHtml", "image"}

_OPEN = {"(": ")", "[": "]", "{": "}"}
_CLOSE = set(_OPEN.values())


def tokenize(source: str) -> list[str]:
    """JS tokens: whole string/template literals, identifiers/numbers, punctuators.

    Enough of JavaScript for these files: comments are stripped first, a template
    literal's ``${...}`` parts stay inside its token, and regex literals are not
    used in them.
    """
    tokens: list[str] = []
    i, n = 0, len(source)
    while i < n:
        c = source[i]
        if c.isspace():
            i += 1
        elif c in "'\"":
            j = i + 1
            while source[j] != c:
                j += 2 if source[j] == "\\" else 1
            tokens.append(source[i : j + 1])
            i = j + 1
        elif c == "`":
            j, depth = i + 1, 0
            while depth or source[j] != "`":
                if source[j] == "\\":
                    j += 2
                    continue
                if source.startswith("${", j):
                    depth += 1
                    j += 2
                    continue
                if depth and source[j] == "}":
                    depth -= 1
                j += 1
            tokens.append(source[i : j + 1])
            i = j + 1
        elif c.isalnum() or c in "_$":
            j = i
            while j < n and (source[j].isalnum() or source[j] in "_$."):
                j += 1
            tokens.append(source[i:j])
            i = j
        else:
            for op in ("===", "!==", "=>", "+=", "++", "&&", "||", "??", "?."):
                if source.startswith(op, i):
                    tokens.append(op)
                    i += len(op)
                    break
            else:
                tokens.append(c)
                i += 1
    return tokens


def is_literal(token: str) -> bool:
    return token[:1] in ("'", '"', "`")


def is_html_literal(token: str) -> bool:
    """A literal with a tag in it (``'1 <= x'`` is text, not HTML)."""
    return is_literal(token) and re.search(r"<[A-Za-z/!]", token) is not None


# Tokens that end an operand of `+` (at bracket depth 0).
_OPERAND_END = {"+", ",", ";", "?", ":", "=", "+=", "=>", "return", "&&", "||", "??"}


def operand(
    tokens: list[str], start: int, step: int, ends: set[str] = _OPERAND_END
) -> str:
    """Text of the operand next to the `+` at ``start - step``, walking ``step``
    (stops at a closing bracket or, at depth 0, a token in ``ends``)."""
    out: list[str] = []
    depth = 0
    i = start
    while 0 <= i < len(tokens):
        t = tokens[i]
        opening, closing = (_OPEN, _CLOSE) if step > 0 else (_CLOSE, _OPEN)
        if t in opening:
            depth += 1
        elif t in closing:
            if depth == 0:
                break
            depth -= 1
        elif depth == 0 and t in ends:
            break
        out.append(t)
        i += step
    if step < 0:
        out.reverse()
    return " ".join(out)


def safe_operand(text: str) -> bool:
    if not text:
        return False
    first = text.split(" ", 1)[0]
    if is_literal(text) and len(tokenize(text)) == 1:
        return True
    if first in ("escapeHtml", "num") and text.split(" ")[1] == "(":
        return text.endswith(")")
    if first in HTML_BUILDERS and text.split(" ")[1] == "(" and text.endswith(")"):
        return True
    if first.endswith(".join") and first.removesuffix(".join") in HTML_ARRAYS:
        return text == f"{first} ( '' )"
    return text in REVIEWED_OPERANDS


@pytest.mark.parametrize("path", JS, ids=lambda p: p.name)
def test_html_concatenation_is_escaped(path) -> None:
    """A value joined with `+` to an HTML fragment is escaped or builder output
    (``'<td>' + job.dem_name`` fails this test)."""
    tokens = tokenize(strip_comments(path.read_text()))
    bad = []
    for i, t in enumerate(tokens):
        if t != "+":
            continue
        if i > 0 and is_html_literal(tokens[i - 1]):
            right = operand(tokens, i + 1, 1)
            if not safe_operand(right):
                bad.append(f"{tokens[i - 1][:30]!r} + {right[:60]!r}")
        if i + 1 < len(tokens) and is_html_literal(tokens[i + 1]):
            left = operand(tokens, i - 1, -1)
            if not safe_operand(left):
                bad.append(f"{left[:60]!r} + {tokens[i + 1][:30]!r}")
    assert not bad, f"{path.name}: unescaped value joined to HTML:\n" + "\n".join(bad)


def _array_elements(tokens: list[str], name: str) -> list[str]:
    """Elements of ``const name = [...]`` and arguments of ``name.push(...)``."""
    elements = []
    for i, t in enumerate(tokens):
        if (
            t == name
            and tokens[i - 1] == "const"
            and tokens[i + 1 : i + 3] == ["=", "["]
        ):
            j = i + 3
            while tokens[j] != "]":
                elements.append(operand(tokens, j, 1, {","}))
                j += len(tokenize(elements[-1])) if elements[-1] else 0
                while tokens[j] == ",":
                    j += 1
        if t == f"{name}.push" and tokens[i + 1] == "(":
            elements.append(operand(tokens, i + 2, 1, {","}))
    return elements


def _safe_element(text: str) -> bool:
    if safe_operand(text):
        return True
    # `cond ? builder(...) : builder(...)` (jobRow's cancel/delete button).
    tokens = tokenize(text)
    if "?" not in tokens:
        return False
    q = tokens.index("?")
    yes = operand(tokens, q + 1, 1)
    no = operand(tokens, q + 2 + len(tokenize(yes)), 1)
    return safe_operand(yes) and safe_operand(no)


def test_html_arrays_hold_only_builder_output() -> None:
    seen = set()
    for path in JS:
        tokens = tokenize(strip_comments(path.read_text()))
        for name in HTML_ARRAYS:
            for element in _array_elements(tokens, name):
                seen.add(name)
                assert _safe_element(element), f"{path.name}: {name} gets {element!r}"
    assert seen == HTML_ARRAYS, "an HTML array in this list no longer exists"


def test_html_builders_and_reviewed_operands_exist() -> None:
    source = "\n".join(p.read_text() for p in JS)
    for name in HTML_BUILDERS:
        assert f"function {name}(" in source, name
    for name in REVIEWED_OPERANDS:
        assert re.search(rf"\b{name}\b", source), name


@pytest.mark.parametrize("path", JS, ids=lambda p: p.name)
def test_inner_html_gets_only_safe_html(path) -> None:
    tokens = tokenize(strip_comments(path.read_text()))
    for i, t in enumerate(tokens):
        if not t.endswith(".innerHTML") or tokens[i + 1] != "=":
            continue
        rhs = operand(tokens, i + 2, 1)
        first = rhs.split(" ", 1)[0]
        ok = (
            safe_operand(rhs)
            or rhs == "html"  # showJobDetails: built from literals + joins
            or (first.endswith(".map") and rhs.endswith(") . join ( '' )"))
            # `cond ? builder(...) : ''` stops at '?': check the branches.
            or tokens[i + 2 + len(tokenize(rhs))] == "?"
        )
        assert ok, f"{path.name}: innerHTML = {rhs[:80]!r}"
        if tokens[i + 2 + len(tokenize(rhs))] == "?":
            j = i + 3 + len(tokenize(rhs))
            yes = operand(tokens, j, 1)
            no = operand(tokens, j + len(tokenize(yes)) + 1, 1)
            assert safe_operand(yes) and safe_operand(no), (path.name, yes, no)
        if first.endswith(".map"):
            mapped = rhs[len(first) + 3 : -len(" ) . join ( '' )")]
            assert mapped in HTML_BUILDERS or is_literal(mapped.split(" => ")[-1]), (
                path.name,
                mapped,
            )


@pytest.mark.parametrize("path", JS, ids=lambda p: p.name)
def test_no_other_html_sinks_or_inline_handlers(path) -> None:
    source = strip_comments(path.read_text())
    for sink in (
        "insertAdjacentHTML",
        "outerHTML",
        "document.write",
        "eval(",
        "new Function",
    ):
        assert sink not in source, f"{path.name}: {sink}"
    assert not re.search(r"\son[a-z]+\s*=\s*[\"']", source), "inline event handler"


def test_escape_helper_escapes_all_five_characters() -> None:
    body = js("common.js")
    fn = body[body.index("function escapeHtml") : body.index("function num")]
    for entity in ("&amp;", "&lt;", "&gt;", "&quot;", "&#39;"):
        assert entity in fn


@pytest.mark.parametrize("path", sorted(TEMPLATES.glob("*.html")), ids=lambda p: p.name)
def test_templates_keep_autoescape_and_load_helpers_first(path) -> None:
    html = path.read_text()
    assert "|safe" not in html.replace(" ", "")
    assert "autoescape false" not in html
    assert not re.search(r"\son[a-z]+\s*=", html), "inline event handler in template"
    scripts = re.findall(r'<script src="([^"]+)"', html)
    local = [s for s in scripts if s.startswith("/static/")]
    assert local[0] == "/static/common.js"


@pytest.mark.parametrize("path", sorted(TEMPLATES.glob("*.html")), ids=lambda p: p.name)
def test_cdn_assets_have_integrity_hashes(path) -> None:
    """F-C-359 (integrity part): pinned CDN files carry SRI hashes."""
    html = path.read_text()
    tags = re.findall(
        r"<(?:link|script)[^>]+cdn\.jsdelivr\.net[^>]*>", html, flags=re.S
    )
    assert tags
    for tag in tags:
        assert 'integrity="sha384-' in tag and 'crossorigin="anonymous"' in tag, tag


def test_nosniff_header(client) -> None:
    r = client.get("/api/jobs")
    assert r.headers["x-content-type-options"] == "nosniff"


def test_stored_names_are_returned_raw_for_the_client_to_escape(client) -> None:
    """F-C-277 (server side): JSON carries the name as data; pages escape it."""
    from web_helpers import submit, upload

    name = '<img src=x onerror="alert(1)">.tif'
    job_id = submit(client, upload(client, name=name))
    assert client.get(f"/api/jobs/{job_id}").json()["dem_name"] == name
    for page in ("/", "/monitor"):
        assert "onerror" not in client.get(page).text


# --- structural pins for the rewritten scripts ---------------------------------------


def test_workflow_selection_is_a_top_level_function() -> None:
    """F-C-340: handleJobSubmission's callee exists at top level."""
    assert re.search(r"(?m)^function updateWorkflowSelection\(", js("app.js"))


def test_job_panel_is_updated_in_place() -> None:
    """F-C-341: the submit/follow code never replaces the status elements with
    innerHTML, so a second submission finds them again."""
    app = js("app.js")
    for fn in ("handleJobSubmission", "followJob", "pollJob", "setJobStatus"):
        body = app.split(f"function {fn}(", 1)[1].split("\nfunction ", 1)[0]
        body = body.split("\nasync function ", 1)[0]
        assert "innerHTML" not in body, fn


def test_new_file_choice_invalidates_the_previous_upload() -> None:
    """F-C-343, F-C-367: abort the old upload, forget its id, cancel the hide timer."""
    fn = (
        js("app.js").split("function handleFileUpload", 1)[1].split("\nfunction ", 1)[0]
    )
    head = fn[: fn.index("if (!file)")]
    assert "state.uploadXhr.abort()" in head
    assert "state.uploadId = ''" in head
    assert "clearTimeout(state.hideTimer)" in head


def test_numbers_are_parsed_strictly() -> None:
    """F-C-344: Number() + isFinite, no parseInt('1e2') == 1 and no NaN pass."""
    app = js("app.js")
    assert "parseInt" not in app and "parseFloat" not in app
    assert "Number.isFinite" in app


def test_threads_and_cpus_come_from_the_server() -> None:
    """F-C-345: the client's own CPU count is never used."""
    for name in ("app.js", "monitor.js", "common.js"):
        assert "hardwareConcurrency" not in js(name)
    assert "server_cpus" in js("app.js")


def test_submit_button_follows_every_status_poll() -> None:
    """F-C-346: readiness is recomputed on each poll."""
    fn = (
        js("app.js")
        .split("async function checkSystemStatus", 1)[1]
        .split("\nasync function", 1)[0]
    )
    assert "submitBtn.disabled = !state.ready" in fn


def test_logs_are_read_as_text_by_a_single_loop() -> None:
    """F-C-347, F-C-351, F-C-368: one log loop and one status loop per page."""
    app = js("app.js")
    assert "response.text()" in app.split("async function fetchLog", 1)[1]
    assert "setInterval(fetchLog" not in app and "setInterval(pollLog" not in app
    assert "stopFollowing();" in app.split("function followJob", 1)[1][:200]


def test_all_job_statuses_are_handled() -> None:
    """F-C-352, F-C-353: pending, cancelled and failed end or continue the loop."""
    fn = (
        js("app.js")
        .split("async function pollJob", 1)[1]
        .split("\nasync function", 1)[0]
    )
    for status in ("pending", "running", "completed", "cancelled"):
        assert f"'{status}'" in fn
    assert "Math.max(50" not in js("app.js")
    assert "throw" not in fn


def test_no_simulated_submission_steps() -> None:
    """F-C-355: no checklist ticked green after fixed sleeps."""
    html = (TEMPLATES / "index.html").read_text()
    assert "step-validate" not in html and "Validating input file" not in html
    assert "setTimeout(resolve" not in js("app.js")


def test_workflow_descriptions_match_the_pipelines() -> None:
    """F-C-356."""
    text = (TEMPLATES / "index.html").read_text() + js("app.js")
    assert "r.sun.mp" not in text
    assert "direct solar radiation" not in text.lower()


def test_upload_errors_need_not_be_json() -> None:
    """F-C-357: a non-JSON error page cannot throw inside the XHR callback."""
    onload = js("app.js").split("xhr.onload", 1)[1].split("xhr.onerror", 1)[0]
    assert "try {" in onload and "JSON.parse(xhr.responseText)" in onload
    assert "xhr.ontimeout" in js("app.js")


def test_results_download_is_a_plain_link() -> None:
    """F-C-358: no whole-archive blob in browser memory."""
    mon = js("monitor.js")
    assert ".blob()" not in mon
    assert "/results" in mon and " download" in mon


def test_copy_works_without_secure_context_and_has_an_icon() -> None:
    """F-C-360, F-C-365: clipboard fallback; bi-clipboard exists in icons 1.7.2."""
    assert "execCommand('copy')" in js("common.js")
    assert "bi-copy" not in js("monitor.js")
    assert "bi-clipboard" in js("monitor.js")


@pytest.mark.parametrize("name", ["app.js", "monitor.js", "common.js"])
def test_functions_are_defined_once(name: str) -> None:
    """F-C-361, F-C-362: no duplicate or dead highlight helpers."""
    names = re.findall(r"(?m)^(?:async )?function (\w+)\(", js(name))
    assert len(names) == len(set(names))
    assert "highlightJob" not in js(name)


def test_years_only_checked_for_eemt() -> None:
    """F-C-364: hidden EEMT year fields never block a Solar submission."""
    fn = (
        js("app.js").split("function collectForm", 1)[1].split("\nasync function", 1)[0]
    )
    years = fn.index("start_year")
    assert fn.rfind("if (workflow === 'eemt')", 0, years) != -1


def test_form_messages_appear_next_to_submit() -> None:
    """F-C-366: messages go to #form_messages above the button, not the header."""
    html = (TEMPLATES / "index.html").read_text()
    assert html.index('id="form_messages"') < html.index('id="submitBtn"')
    assert "insertBefore(alertDiv" not in js("app.js")


def test_dem_name_column_uses_the_original_name() -> None:
    """F-C-369 (client side)."""
    assert "job.dem_name" in js("monitor.js")
    assert "dem_filename" not in js("monitor.js") + js("app.js")


def test_stylesheet_does_not_break_dark_mode_or_progress_colours() -> None:
    """F-C-348, F-C-363."""
    css = (STATIC / "style.css").read_text()
    assert "prefers-color-scheme: dark" not in css
    rule = css.split(".progress-bar {", 1)[1].split("}", 1)[0]
    assert "background" not in rule
    assert not re.search(r"(?m)^\.progress \{[^}]*height", css)
