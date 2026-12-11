# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""The ``@equation`` registry and ``equations/registry.toml``, both ways, globally.

The per-lane files (``test_registry_link.py``, ``test_registry_link_b.py``,
``test_biomass.py``) check the function contract of their own rows over hard-coded
module lists. This file checks the bijection itself over *every* module of
``eemt_core`` and ``eemt_workflow`` (found with ``pkgutil.walk_packages``, so a new
module is covered without editing a list):

* every registry row with a Python symbol (``code.python.status != "n/a"``) resolves
  to the function registered under its id, and that function lists the id in
  ``__eemt_equations__``;
* every id in ``REGISTRY`` is such a row (a misspelt ``@equation`` id fails here);
* every id a function claims in ``__eemt_equations__`` is registered to that function.

A module that cannot be imported fails the test: an unimportable module would hide
its decorators.
"""

from __future__ import annotations

import importlib
import pkgutil
import tomllib
from collections.abc import Callable, Mapping
from pathlib import Path
from typing import Any

import pytest

import eemt_core
import eemt_workflow
from eemt_core._registry import REGISTRY

REPO = Path(__file__).resolve().parents[2]
PACKAGES = (eemt_core, eemt_workflow)


def _module_names() -> list[str]:
    names = []
    for pkg in PACKAGES:
        names.append(pkg.__name__)
        for info in pkgutil.walk_packages(pkg.__path__, pkg.__name__ + "."):
            names.append(info.name)
    return sorted(names)


MODULES = _module_names()


def _import_all() -> dict[str, str]:
    """Import every module; module name -> error text for those that fail."""
    errors = {}
    for name in MODULES:
        try:
            importlib.import_module(name)
        except Exception as exc:  # noqa: BLE001 (reported, not swallowed)
            errors[name] = f"{type(exc).__name__}: {exc}"
    return errors


IMPORT_ERRORS = _import_all()


def registry_rows() -> dict[str, tuple[str, str]]:
    """Registry id -> (module, function) of every row with a Python symbol."""
    data = tomllib.loads((REPO / "equations" / "registry.toml").read_text())
    rows: dict[str, tuple[str, str]] = {}
    for row in data["equation"]:
        py = (row.get("code") or {}).get("python") or {}
        sym = py.get("symbol")
        if not sym or py.get("status") == "n/a":
            continue
        mod, sep, func = sym.partition(":")
        assert sep and mod and func and " " not in sym, (
            f"{row['id']}: code.python.symbol {sym!r} is not 'module:function'"
        )
        rows[row["id"]] = (mod, func)
    return rows


def bijection_problems(
    registry: Mapping[str, Callable[..., Any]],
    rows: Mapping[str, tuple[str, str]],
    resolve: Callable[[str, str], Any],
) -> list[str]:
    """Every way ``registry`` and ``rows`` disagree (empty for a bijection)."""
    problems = []
    for rid in sorted(set(registry) - set(rows)):
        fn = registry[rid]
        problems.append(
            f"{fn.__module__}.{fn.__name__} claims {rid!r}, which is no registry row "
            "with a Python symbol"
        )
    for rid in sorted(set(rows) - set(registry)):
        problems.append(f"registry row {rid} ({':'.join(rows[rid])}) has no @equation")
    for rid in sorted(set(rows) & set(registry)):
        mod, func = rows[rid]
        try:
            obj = resolve(mod, func)
        except (ImportError, AttributeError) as exc:
            problems.append(f"{rid}: symbol {mod}:{func} does not resolve ({exc})")
            continue
        if obj is not registry[rid]:
            fn = registry[rid]
            problems.append(
                f"{rid}: {mod}:{func} is not the registered "
                f"{fn.__module__}.{fn.__name__}"
            )
        if rid not in getattr(obj, "__eemt_equations__", ()):
            problems.append(f"{rid}: missing from {mod}:{func}.__eemt_equations__")
    for _rid, fn in sorted(registry.items()):
        for claimed in getattr(fn, "__eemt_equations__", ()):
            if registry.get(claimed) is not fn:
                problems.append(
                    f"{fn.__module__}.{fn.__name__}.__eemt_equations__ names "
                    f"{claimed!r}, registered to {registry.get(claimed)!r}"
                )
    return problems


def _resolve(mod: str, func: str) -> Any:
    return getattr(importlib.import_module(mod), func)


def test_walk_finds_the_decorated_modules() -> None:
    # A guard on the walk itself: these modules carry @equation today.
    for name in (
        "eemt_core._solar",
        "eemt_core.biomass",
        "eemt_workflow.solar",
        "eemt_workflow.cli",
        "eemt_workflow.stats",
    ):
        assert name in MODULES


def test_every_module_imports() -> None:
    assert not IMPORT_ERRORS, IMPORT_ERRORS


def test_registry_is_a_bijection_with_the_registry_rows() -> None:
    assert IMPORT_ERRORS == {}
    rows = registry_rows()
    assert rows, "no registry row has a Python symbol"
    assert bijection_problems(REGISTRY, rows, _resolve) == []
    assert set(REGISTRY) == set(rows)


def test_every_registered_function_lives_in_a_walked_module() -> None:
    homes = {fn.__module__ for fn in REGISTRY.values()}
    assert homes <= set(MODULES), homes - set(MODULES)


@pytest.mark.parametrize(
    ("good", "bad"),
    [
        ("time.solar_day_index", "time.solar_day_idx"),  # eemt_workflow.solar
        ("time.step_minutes_to_hours", "time.step_minute_to_hours"),  # workflow.cli
        ("pet.hamon_period", "pet.hamon_periods"),  # eemt_core._pet
    ],
)
def test_a_wrong_decorator_id_is_detected(good: str, bad: str) -> None:
    """The check fails when one ``@equation`` id is misspelt (simulated on a copy)."""
    rows = registry_rows()
    fn = REGISTRY[good]
    mutated = {rid: f for rid, f in REGISTRY.items() if rid != good}
    mutated[bad] = fn
    saved = fn.__eemt_equations__
    try:
        fn.__eemt_equations__ = tuple(bad if i == good else i for i in saved)
        problems = bijection_problems(mutated, rows, _resolve)
    finally:
        fn.__eemt_equations__ = saved
    text = "\n".join(problems)
    assert f"claims {bad!r}" in text
    assert f"registry row {good} " in text


def test_a_row_pointing_at_the_wrong_function_is_detected() -> None:
    rows = dict(registry_rows())
    rows["time.solar_day_index"] = rows["time.step_minutes_to_hours"]
    problems = bijection_problems(REGISTRY, rows, _resolve)
    assert any(p.startswith("time.solar_day_index: ") for p in problems), problems
