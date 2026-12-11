# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""Shared checks for the notebook tests (imported by tests/notebooks/test_nb_*.py).

:func:`static_problems` needs no kernel and no notebook environment:

- nbformat 4 with unique cell ids and cleared outputs;
- every code cell compiles as plain Python (no IPython magics or shell escapes);
- every import is the standard library, the EEMT packages, the notebook utilities,
  GRASS's Python package, or a package locked in notebooks/conda-lock.yml;
- names taken from eemt_core / eemt_workflow exist (also ``alias.attr`` uses);
- every function the notebook calls is defined or imported;
- no absolute host paths and no literal credentials;
- none of the legacy formula forms that the 2026 audit found wrong comes back;
- notebooks it points to exist.

:func:`run` executes a notebook with nbclient (notebook environment only).
"""

from __future__ import annotations

import ast
import builtins
import importlib
import importlib.util
import json
import os
import re
import sys
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[2]
NB_DIR = ROOT / "notebooks"
LOCKED = set(
    re.findall(r"^- name: (\S+)$", (NB_DIR / "conda-lock.yml").read_text(), re.M)
)
#: import name -> conda package name where they differ
CONDA_NAME = {
    "PIL": "pillow",
    "matplotlib": "matplotlib-base",
    "mpl_toolkits": "matplotlib-base",
    "osgeo": "gdal",
    "skimage": "scikit-image",
    "sklearn": "scikit-learn",
    "yaml": "pyyaml",
}
LOCAL = {"eemt_core", "eemt_workflow", "data_access"}

#: (regex over code cells, finding / decision it guards)
LEGACY_FORMS = [
    (r"np\.trapz\(", "F-C-490: np.trapz no longer exists in NumPy 2"),
    (r"0\.75\s*\*\*", "F-C-487 / SDR-024: bulk transmittance 0.75**air_mass toy model"),
    (r"\(\s*450\s*-", "F-C-499: hand-written aspect frame conversion"),
    (r"np\.gradient\(", "F-B-032 / F-B-033: central differences instead of Horn"),
    (r"bias_correction\s*=\s*1\.02\b|\*\s*1\.02\b", "F-B-045 / SDR-057: Jucker 1.02"),
    (r"STUDY_AREA_KM2|\b2\.6\s*\*\s*1e6", "F-C-510 / SDR-060: 2.6 km2 density area"),
    (r"\berfc\(", "F-C-519 / SDR-062: normal-approximation p-value"),
    (r"np\.convolve\([^)]*mode\s*=\s*[\"']same", "F-C-517 / SDR-063: zero-padded mean"),
    (r"np\.(nan)?std\(|np\.(nan)?var\(", "F-C-211 / SDR-063: population SD (ddof 0)"),
    (r"4185\.5|\b4180\b|\b22e6\b|22\s*\*\s*10\s*\*\*", "SDR-005 / SDR-003: re-typed"),
    (r"1\.315\s*-\s*0\.119", "SDR-001: Lieth NPP re-implemented (use eemt_core)"),
    (r"0\.032\s*\*", "F-C-495 / SDR-024: unsourced EEMT power law"),
    (r"boxplot\([^)]*\blabels\s*=", "F-C-520: boxplot(labels=) removed in Matplotlib"),
    (r"colorscale\s*=\s*[\"']terrain", "F-C-537: not a plotly colour scale"),
    (r"/\s*1000\s*\)\s*/\s*seconds", "F-C-494 / SDR-038: mm/1000 without density"),
    (r"[\"']PASS[\"']", "F-C-514: literal PASS table"),
    (r"gdal_translate|gdalinfo", "F-C-520 / F-C-198: GDAL CLI without exit status"),
]
ABSOLUTE = re.compile(r"(?<![\w/.:-])/(home|opt|Users|root|scratch|mnt|data)/")
SECRET = re.compile(
    r"(api[_-]?key|password|passwd|secret|token)\s*[=:]\s*[\"'][^\"'\s]{6,}[\"']", re.I
)


def cells(nb: Path) -> list[dict]:
    return json.loads(nb.read_text())["cells"]


def code(nb: Path) -> list[tuple[int, str]]:
    return [
        (i, "".join(c["source"]))
        for i, c in enumerate(cells(nb))
        if c["cell_type"] == "code"
    ]


def _imports(tree: ast.AST) -> list[tuple[str, list[ast.alias]]]:
    out: list[tuple[str, list[ast.alias]]] = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            out += [(a.name, []) for a in node.names]
        elif isinstance(node, ast.ImportFrom) and node.module and node.level == 0:
            out.append((node.module, list(node.names)))
    return out


def static_problems(nb: Path) -> list[str]:
    """Every problem the static checks find (empty list: clean)."""
    p: list[str] = []
    d = json.loads(nb.read_text())
    if d["nbformat"] != 4 or d["nbformat_minor"] < 4:
        p.append("not nbformat 4.4+")
    ids = [c.get("id") for c in d["cells"]]
    if d["nbformat_minor"] >= 5 and (not all(ids) or len(set(ids)) != len(ids)):
        p.append("missing or duplicate cell ids")
    if d["metadata"].get("kernelspec", {}).get("name") != "python3":
        p.append("kernelspec is not python3")
    srcs = code(nb)
    trees = []
    for i, src in srcs:
        if src and (d["cells"][i]["outputs"] or d["cells"][i]["execution_count"]):
            p.append(f"cell {i}: outputs not cleared")
        for line in src.splitlines():
            if line.lstrip().startswith(("%", "!")):
                p.append(f"cell {i}: IPython magic or shell escape {line.strip()!r}")
        try:
            trees.append((i, ast.parse(src)))
            compile(src, f"{nb.name}#cell{i}", "exec")
        except SyntaxError as e:
            p.append(f"cell {i}: does not compile: {e.msg}")
        for pattern, why in LEGACY_FORMS:
            m = re.search(pattern, src)
            if m:
                p.append(f"cell {i}: {m.group(0)!r} ({why})")
    stdlib = set(sys.stdlib_module_names)
    aliases: dict[str, object] = {}
    sys.path.insert(0, str(ROOT / "src"))
    try:
        for i, tree in trees:
            for mod, names in _imports(tree):
                top = mod.split(".")[0]
                if top not in stdlib | LOCAL and CONDA_NAME.get(top, top) not in LOCKED:
                    p.append(
                        f"cell {i}: import {mod} is not in notebooks/conda-lock.yml"
                    )
                if top in {"eemt_core", "eemt_workflow"}:
                    m = importlib.import_module(mod)
                    for a in names:
                        obj = getattr(m, a.name, None)
                        if obj is None and importlib.util.find_spec(f"{mod}.{a.name}"):
                            obj = importlib.import_module(f"{mod}.{a.name}")
                        if obj is None:
                            p.append(f"cell {i}: {mod}.{a.name} does not exist")
                        else:
                            aliases[a.asname or a.name] = obj
    finally:
        sys.path.remove(str(ROOT / "src"))
    parsed = {i for i, _ in trees}
    whole = ast.parse("\n".join(s for i, s in srcs if i in parsed))
    for node in ast.walk(whole):
        if (
            isinstance(node, ast.Attribute)
            and isinstance(node.value, ast.Name)
            and isinstance(aliases.get(node.value.id), type(sys))
            and not hasattr(aliases[node.value.id], node.attr)
        ):
            p.append(f"{node.value.id}.{node.attr} does not exist")
    defined = {n.name for n in ast.walk(whole) if isinstance(n, ast.FunctionDef)}
    bound = {
        t.id
        for n in ast.walk(whole)
        if isinstance(n, ast.Assign)
        for t in n.targets
        if isinstance(t, ast.Name)
    }
    imported = {
        (a.asname or a.name).split(".")[0]
        for n in ast.walk(whole)
        if isinstance(n, (ast.Import, ast.ImportFrom))
        for a in n.names
    }
    known = defined | bound | imported | set(dir(builtins)) | {"display"}
    for n in ast.walk(whole):
        if (
            isinstance(n, ast.Call)
            and isinstance(n.func, ast.Name)
            and n.func.id not in known
        ):
            p.append(f"{n.func.id}() is called but not defined")
    for i, c in enumerate(d["cells"]):
        src = "".join(c["source"])
        m = ABSOLUTE.search(src)
        if m:
            p.append(f"cell {i}: absolute path {src[m.start() : m.start() + 40]!r}")
        if SECRET.search(src):
            p.append(f"cell {i}: literal credential")
        for ref in re.findall(r"[\w./-]+\.ipynb", src):
            if not (nb.parent / ref).resolve().is_file():
                p.append(f"cell {i}: names a notebook that does not exist: {ref}")
    return p


def run(nb_path: Path, env: dict[str, str] | None = None, timeout: int = 900) -> str:
    """Execute a notebook with nbclient in its own directory; fail on any error output;
    return the concatenated stream output."""
    nbformat = pytest.importorskip("nbformat")
    nbclient = pytest.importorskip("nbclient")
    pytest.importorskip("ipykernel")
    nb = nbformat.read(nb_path, as_version=4)
    env = {**(env or {}), "MPLBACKEND": "Agg"}
    old = {k: os.environ.get(k) for k in env}
    os.environ.update(env)
    try:
        nbclient.NotebookClient(
            nb, timeout=timeout, kernel_name="python3",
            resources={"metadata": {"path": str(nb_path.parent)}},
        ).execute()  # fmt: skip
    finally:
        for k, v in old.items():
            if v is None:
                os.environ.pop(k, None)
            else:
                os.environ[k] = v
    text = []
    for c in nb.cells:
        for o in c.get("outputs", []):
            assert o.get("output_type") != "error", o.get("evalue")
            if o.get("output_type") == "stream":
                text.append(o["text"])
    return "".join(text)


def num(text: str, pattern: str, group: int = 1) -> float:
    """The number captured by ``group`` (default 1) of ``pattern`` in ``text``."""
    m = re.search(pattern, text)
    assert m, pattern
    return float(m.group(group))
