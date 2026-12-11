# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""Command-line interface of eqreg."""

from __future__ import annotations

import argparse
import sys
from collections.abc import Callable, Sequence
from pathlib import Path

from tools.eqreg import check, findings, index, model, signoff


def _write_or_check(path: Path, text: str, check_only: bool) -> int:
    rel = path
    if check_only:
        if not path.exists() or path.read_text(encoding="utf-8") != text:
            print(f"DRIFT: {rel} is not up to date; regenerate it", file=sys.stderr)
            return 1
        print(f"OK: {rel} is up to date")
        return 0
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text, encoding="utf-8")
    print(f"wrote {rel}")
    return 0


def cmd_check(paths: model.Paths, _: argparse.Namespace) -> int:
    rep = check.run(paths)
    for w in rep.warnings:
        print(f"warning: {w}")
    if rep.errors:
        print(f"FAIL: {len(rep.errors)} problem(s)", file=sys.stderr)
        for e in rep.errors:
            print(f"  - {e}", file=sys.stderr)
        return 1
    reg = model.load_toml(paths.registry)
    dec = model.load_toml(paths.decisions)
    rows = reg.get("equation", [])
    ported = sum(1 for r in rows if r.get("lean", {}).get("status") == "ported")
    own, merged = check.property_counts(reg)
    print(
        f"OK: {len(rows)} equation rows ({ported} ported to Lean), "
        f"{len(dec.get('decision', []))} decisions, {len(rep.warnings)} warning(s)"
    )
    for label, counts in (("rows", own), ("merged-row records", merged)):
        detail = ", ".join(f"{k} {counts[k]}" for k in sorted(counts))
        print(f"properties ({label}): {sum(counts.values())} ({detail})")
    return 0


def cmd_build_index(paths: model.Paths, args: argparse.Namespace) -> int:
    return _write_or_check(paths.index, index.render(paths), args.check)


def cmd_render_findings(paths: model.Paths, args: argparse.Namespace) -> int:
    return _write_or_check(paths.findings_md, findings.render(paths), args.check)


def cmd_signoff(paths: model.Paths, args: argparse.Namespace) -> int:
    commits, problems = signoff.run(paths, args.base)
    for p in problems:
        print(f"{p.commit.sha[:12]} {p.commit.subject}: {p.reason}")
    if problems:
        print(
            f"FAIL: {len(problems)} science-output commit problem(s) in "
            f"{args.base}..HEAD",
            file=sys.stderr,
        )
        return 1
    print(
        f"OK: {len(commits)} commit(s) in {args.base}..HEAD; every "
        "'Science-output: yes' commit names an approved SDR"
    )
    return 0


def build_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(prog="eqreg", description=__doc__)
    p.add_argument(
        "--root",
        type=Path,
        default=model.REPO_ROOT,
        help="repository root (default: this checkout)",
    )
    sub = p.add_subparsers(dest="command", required=True)
    sub.add_parser("check", help="schema and cross-reference checks")
    b = sub.add_parser("build-index", help="write equations/generated/registry.json")
    b.add_argument(
        "--check",
        action="store_true",
        help="fail if the committed file is not up to date",
    )
    r = sub.add_parser("render-findings", help="write equations/FINDINGS.md")
    r.add_argument(
        "--check",
        action="store_true",
        help="fail if the committed file is not up to date",
    )
    s = sub.add_parser("signoff", help="science sign-off gate over BASE..HEAD")
    s.add_argument("--base", required=True, help="base revision (e.g. the PR base)")
    return p


COMMANDS: dict[str, Callable[[model.Paths, argparse.Namespace], int]] = {
    "check": cmd_check,
    "build-index": cmd_build_index,
    "render-findings": cmd_render_findings,
    "signoff": cmd_signoff,
}


def main(argv: Sequence[str] | None = None) -> int:
    args = build_parser().parse_args(argv)
    return COMMANDS[args.command](model.Paths(args.root.resolve()), args)
