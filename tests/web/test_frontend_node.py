# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""Run parts of the page scripts in Node (skipped when ``node`` is not on PATH;
the GitHub runners have it).

The scripts are loaded into a ``vm`` context with a minimal fake ``document``;
only pure functions and the form logic are exercised, not rendering.
"""

from __future__ import annotations

import json
import shutil
import subprocess
from pathlib import Path

import pytest
from web_helpers import WEB

pytestmark = [
    pytest.mark.web,
    pytest.mark.skipif(shutil.which("node") is None, reason="node not on PATH"),
]

STATIC = WEB / "static"

HARNESS = Path(__file__).with_name("page_harness.js")


def run(tmp_path: Path, scenario: str, fields: dict) -> object:
    out = subprocess.run(
        ["node", str(HARNESS), json.dumps(fields), scenario, str(STATIC)],
        capture_output=True,
        text=True,
        timeout=60,
        check=True,
    )
    return json.loads(out.stdout)


@pytest.mark.parametrize("path", sorted(STATIC.glob("*.js")), ids=lambda p: p.name)
def test_scripts_parse(path: Path) -> None:
    subprocess.run(["node", "--check", str(path)], check=True, timeout=60)


def test_escape_and_num(tmp_path: Path) -> None:
    assert run(tmp_path, "escape", {}) == [
        "&lt;a href=&quot;x&quot;&gt;&#39;&amp;",
        100,
        0,
        0,
    ]


GOOD = {
    "workflow": "solar",
    "upload": "a" * 32,
    "step_minutes": "15",
    "num_threads": "4",
    "linke_value": "3",
    "albedo_value": "0.2",
    "start_year": "1900",  # hidden EEMT field with a bad value
    "end_year": "1800",
}


def test_solar_form_ignores_hidden_year_fields(tmp_path: Path) -> None:
    """F-C-364."""
    result = run(tmp_path, "form", GOOD)
    assert result["problems"] == []
    assert "start_year" not in result["fields"]


@pytest.mark.parametrize(
    "change",
    [
        {"step_minutes": ""},  # emptied field
        {"step_minutes": "abc"},
        {"num_threads": "1e2"},  # the old parseInt read this as 1
        {"num_threads": "2.5"},
        {"linke_value": ""},
        {"linke_value": "0.5"},  # below the SDR-069 A range [1, 8]
        {"linke_value": "8.5"},
        {"albedo_value": "NaN"},
        {"upload": ""},
        {"workflow": "eemt"},  # bad years now matter
    ],
)
def test_bad_fields_block_submission(tmp_path: Path, change: dict) -> None:
    """F-C-344, F-C-364."""
    result = run(tmp_path, "form", {**GOOD, **change})
    if change == {"num_threads": "1e2"}:
        # 1e2 is the number 100: accepted as 100, never silently read as 1.
        assert result["problems"] == []
        assert result["fields"]["num_threads"] == "100"
    else:
        assert result["problems"], change


@pytest.mark.parametrize("linke", ["1", "8"])
def test_linke_end_points_pass_the_form(tmp_path: Path, linke: str) -> None:
    """SDR-069 A: [1, 8] with both end points."""
    result = run(tmp_path, "form", {**GOOD, "linke_value": linke})
    assert result["problems"] == []
