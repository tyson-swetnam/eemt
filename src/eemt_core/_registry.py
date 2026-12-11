# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""``@equation("<registry id>")``: ties a core function to its registry row.

``REGISTRY`` maps each registry id to the decorated function.
``tests/core/test_registry_bijection.py`` imports every module of ``eemt_core`` and
``eemt_workflow`` and checks that it matches the ``code.python.symbol`` entries of
``equations/registry.toml`` (rows whose ``code.python.status`` is not ``n/a``) both
ways.
"""

from __future__ import annotations

from collections.abc import Callable
from typing import Any, TypeVar

F = TypeVar("F", bound=Callable[..., Any])

REGISTRY: dict[str, Callable[..., Any]] = {}


def equation(*ids: str) -> Callable[[F], F]:
    """Record ``fn`` as the implementation of the registry rows ``ids``."""

    def mark(fn: F) -> F:
        for rid in ids:
            if rid in REGISTRY and REGISTRY[rid] is not fn:
                raise ValueError(f"registry id {rid} is implemented twice")
            REGISTRY[rid] = fn
        fn.__eemt_equations__ = ids  # type: ignore[attr-defined]
        return fn

    return mark
