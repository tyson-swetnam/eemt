# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""``eqreg signoff --base REF``: science sign-off gate.

Lists every commit in ``REF..HEAD`` whose message carries the trailer
``Science-output: yes`` and whose ``SDR:`` trailer names a decision that is not
approved in equations/decisions.toml (or names none, or an unknown one).
Exit status 1 when any such commit exists.
"""

from __future__ import annotations

import re
import subprocess
from dataclasses import dataclass
from pathlib import Path

from tools.eqreg import model

TRAILER = re.compile(r"^([A-Za-z][A-Za-z0-9-]*):\s*(.*?)\s*$")
SDR_REF = re.compile(r"SDR-\d{3}[a-z]?")


@dataclass(frozen=True)
class Commit:
    sha: str
    subject: str
    body: str


@dataclass(frozen=True)
class Problem:
    commit: Commit
    reason: str


def trailers(message: str) -> list[tuple[str, str]]:
    """Trailers of a commit message: 'Key: value' lines of its last paragraph."""
    paragraphs = [p for p in re.split(r"\n\s*\n", message.strip()) if p.strip()]
    if len(paragraphs) < 2:
        return []
    out: list[tuple[str, str]] = []
    for line in paragraphs[-1].splitlines():
        m = TRAILER.match(line)
        if m:
            out.append((m.group(1).lower(), m.group(2)))
    return out


def evaluate(commits: list[Commit], status: dict[str, str]) -> list[Problem]:
    problems: list[Problem] = []
    for c in commits:
        tr = trailers(c.body)
        if not any(k == "science-output" and v.lower() == "yes" for k, v in tr):
            continue
        sdrs = [s for k, v in tr if k == "sdr" for s in SDR_REF.findall(v)]
        if not sdrs:
            problems.append(Problem(c, "Science-output: yes without an SDR trailer"))
        for s in sdrs:
            st = status.get(s)
            if st is None:
                problems.append(Problem(c, f"{s} is not in equations/decisions.toml"))
            elif st != "approved":
                problems.append(Problem(c, f"{s} is {st}, not approved"))
    return problems


def commits_between(root: Path, base: str) -> list[Commit]:
    fmt = "%H%x1f%s%x1f%B%x1e"
    out = subprocess.run(
        ["git", "-C", str(root), "log", f"--format={fmt}", f"{base}..HEAD"],
        check=True,
        capture_output=True,
        text=True,
    ).stdout
    commits = []
    for rec in out.split("\x1e"):
        rec = rec.strip("\n")
        if not rec:
            continue
        sha, subject, body = rec.split("\x1f", 2)
        commits.append(Commit(sha, subject, body))
    return commits


def decision_status(paths: model.Paths) -> dict[str, str]:
    dec = model.load_toml(paths.decisions)
    return {d["id"]: d.get("status", "") for d in dec.get("decision", [])}


def run(paths: model.Paths, base: str) -> tuple[list[Commit], list[Problem]]:
    commits = commits_between(paths.root, base)
    return commits, evaluate(commits, decision_status(paths))
