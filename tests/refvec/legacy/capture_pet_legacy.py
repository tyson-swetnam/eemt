# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""Run the real legacy PET code at the inputs of the ``pet_legacy`` reference vectors.

The ``EEMT.Legacy.*`` kernels in ``lean4-verification/EEMTKernel/PetLegacy.lean`` are
hand transcriptions of legacy code. This tool executes the code itself, at the same
inputs, so that a mis-transcription shows up as a difference between
``equations/refvec/pet_legacy.json`` and the captured outputs
(``tests/refvec/test_legacy_pet.py`` compares them).

Two runners:

``grass`` Executes the ``r.mapcalc`` lines of ``eemt/eemt/reemt.sh`` (legacy commit
1bc6e9d) one by one in a 1x1 XY region. Run it inside the legacy workflow image (GRASS
8.3.2) in a GRASS session, for example with ``grass --tmp-location XY --exec python3
capture_pet_legacy.py grass ...``. Input maps are written as double literals (shortest
round-trip decimal), outputs are read back as IEEE-754 doubles with ``r.out.bin``. Only
the standard library is used.

``python`` Executes the assignment statements of the three legacy Python scripts that
compute PET (``scripts/eemt_smoke_test.py:compute_eemt_month``,
``scripts/seaz_eemt_streaming.py:compute_eemt_streaming``,
``pinaleno/scripts/eemt_pinaleno_year.py:compute_eemt_multiband``), selected by target
name from the function's syntax tree and executed in source order on 1x1 float64 NumPy
arrays, with the module's own globals. The whole functions read rasters from fixed
paths, so they are not called; the statements run are exactly the source text.

Each runner merges its results into the fixture ``pet_legacy_outputs.json`` (sorted, no
timestamps). ``MAPPINGS`` below states, per legacy kernel, how its vector inputs feed
the code; the same text is the ``code_mapping`` of the registry's ``lean.legacy_refvec``
entry and of the vector entry, and the test checks that they agree.
"""

from __future__ import annotations

import argparse
import ast
import hashlib
import json
import os
import struct
import subprocess
import sys
import tempfile
from collections.abc import Callable
from decimal import Decimal
from pathlib import Path
from typing import Any

SCHEMA = "eemt-legacy-capture/1"
LEGACY_COMMIT = "1bc6e9d183343d95580f279c8b1b6865f3da9e72"

SMOKE = ("scripts/eemt_smoke_test.py", "compute_eemt_month")
SEAZ = ("scripts/seaz_eemt_streaming.py", "compute_eemt_streaming")
PINALENO = ("pinaleno/scripts/eemt_pinaleno_year.py", "compute_eemt_multiband")

#: Precipitation used to read the PET_Trad * 10 factor out of an E_ppt_trad line (a
#: power of two, larger than 10 x every PET input of the cases).
PRCP_PROBE = 2048.0

MAPPINGS: dict[str, str] = {
    "EEMT.Legacy.Reemt.petTrad": (
        "grass: reemt.sh line 'PET_Trad = ...' with hours_sun = H_h, e_s = e_s_kPa, "
        "tmean_loc = T_degC. python: the PET_Trad statement of each of "
        "compute_eemt_month, "
        "compute_eemt_streaming and compute_eemt_multiband with the same names."
    ),
    "EEMT.Legacy.Reemt.petTradChain": (
        "grass: reemt.sh lines tmin_loc, tmax_loc, tmean_loc, es_tmin_loc, "
        "es_tmax_loc, e_s, "
        "PET_Trad with tmin = T_min_degC, tmax = T_max_degC, hours_sun = hours_sun_h, "
        "dem_10m = dem_1km = 0. python: the statements tmin_loc, tmax_loc, tmean_loc, "
        "es_tmin, "
        "es_tmax, e_s, PET_Trad of each of the three functions with dem = dem_1km = 0."
    ),
    "EEMT.Legacy.Reemt.petPeriod": (
        "grass: reemt.sh line 'E_ppt_trad = ...' with PET_Trad = pet_mm_day, prcp = "
        "2048, "
        "tmean_loc = 1; pet_mm_period = prcp - E_ppt_trad / 4185.5."
    ),
    "EEMT.Legacy.Smoke.petTradMonthly": (
        "python: compute_eemt_month statements PET_Trad and E_ppt_trad with "
        "hours_sun = hours_sun_sum_h, e_s = e_s_kPa, tmean_loc = T_degC, prcp = 2048; "
        "pet_mm_period = prcp - E_ppt_trad / (C_WATER * tmean_loc) (T_degC > 0 in "
        "every case)."
    ),
    "EEMT.Legacy.Reemt.ra": (
        "grass: reemt.sh line 'ra = ...', which hard-codes z_m = 2, z_0 = 0.00137, U = "
        "5: only "
        "cases with exactly those inputs are run. python: the ra statements of the "
        "three "
        "functions (squared logarithm) are compared with the canonical "
        "EEMT.aeroResistanceOpenWater vector at (2, 0.00137, 5) instead."
    ),
    "EEMT.Legacy.Reemt.petTopoLine": (
        "grass: reemt.sh line 'PET_topo = ...' with tmean_topo = 1, m_vp = "
        "Delta_kPa_K, "
        "g_psy = gamma_kPa_K, total_sun_joules = 0, p_a = rho_a_kg_m3, "
        "vp_s_topo = 10 * vpd_kPa (hPa), vp_loc = 0, ra = r_a_s_m; tau_s is not used."
    ),
    "EEMT.Legacy.Reemt.petTopo": (
        "grass: reemt.sh line 'PET_topo = ...' with tmean_topo = T_mean_degC, m_vp = "
        "Delta_kPa_K, "
        "g_psy = gamma_kPa_K, total_sun_joules = RnG_J_m2, p_a = rho_a_kg_m3, "
        "vp_s_topo = 10 * vpd_kPa (hPa), vp_loc = 0, ra = r_a_s_m; tau_s is not used."
    ),
    "EEMT.Legacy.Smoke.petTopoRad": (
        "python: compute_eemt_month statements eps, g_psy, m_vp, ra, denom_pm (both), "
        "PET_topo "
        "with dem = z_m, tmean_topo = T_mean_degC, total_sun_joules = R_J_m2, p_a = 1, "
        "vp_s_topo = vp_loc = 0."
    ),
    "EEMT.Legacy.Pinaleno.petTopo": (
        "python: compute_eemt_multiband statements eps, prcp_safe, pet_ratio with prcp "
        "= 1, "
        "tmean_topo = T_mean_degC (pet_ratio = PET / 1)."
    ),
    "EEMT.Legacy.Docs.raDocs": (
        "not run: documentation code (docs/workflows/index.md:622); transcription only."
    ),
    "EEMT.Legacy.Docs.petSimplifiedHamon": (
        "not run: documentation code (docs/examples/index.md:406-407); transcription "
        "only."
    ),
}


# ----------------------------------------------------------------------------- vectors
# and bits


def bits_to_float(bits: str) -> float:
    return struct.unpack(">d", bytes.fromhex(bits[2:]))[0]


def float_to_bits(x: float) -> str:
    return "0x" + struct.pack(">d", x).hex()


def num(x: float) -> dict[str, str]:
    return {"bits": float_to_bits(x), "repr": repr(x)}


def case_inputs(entry: dict[str, Any], case: dict[str, Any]) -> dict[str, float]:
    return {k: bits_to_float(case["in"][k]["bits"]) for k in entry["inputs"]}


def load_entries(path: Path) -> dict[str, dict[str, Any]]:
    data = json.loads(path.read_text())
    return {e["lean_decl"]: e for e in data["equations"]}


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


# ----------------------------------------------------------------------------- GRASS
# runner


def mapcalc_literal(x: float) -> str:
    """Shortest round-trip decimal without exponent (r.mapcalc has no exponent syntax),
    always with a decimal point so that the map is DCELL."""
    s = format(Decimal(repr(x)), "f")
    return s if "." in s else s + ".0"


def reemt_lines(path: Path) -> dict[str, str]:
    """target -> expression of every `r.mapcalc "target = expr"` line (first
    occurrence)."""
    out: dict[str, str] = {}
    for raw in path.read_text().splitlines():
        line = raw.strip()
        if not line.startswith('r.mapcalc "'):
            continue
        body = line[len('r.mapcalc "') : line.index('"', len('r.mapcalc "'))]
        target, expr = (t.strip() for t in body.split("=", 1))
        out.setdefault(target, expr)
    return out


def grass_eval(
    lines: dict[str, str], inputs: dict[str, float], run: list[str], out: str, tmp: Path
) -> float:
    def mapcalc(expr: str) -> None:
        subprocess.run(
            ["r.mapcalc", "--overwrite", "--quiet", f"expression={expr}"], check=True
        )

    for name, value in inputs.items():
        mapcalc(f"{name} = {mapcalc_literal(value)}")
    for target in run:
        mapcalc(f"{target} = {lines[target]}")
    binf = tmp / f"{out}.bin"
    subprocess.run(
        [
            "r.out.bin",
            "-f",
            "--overwrite",
            "--quiet",
            f"input={out}",
            f"output={binf}",
            "bytes=8",
            "order=little",
        ],
        check=True,
        stderr=subprocess.DEVNULL,
    )
    (value,) = struct.unpack("<d", binf.read_bytes())
    return value


def grass_runners(lines: dict[str, str]) -> dict[str, Callable[..., float | None]]:
    chain = [
        "tmin_loc",
        "tmax_loc",
        "tmean_loc",
        "es_tmin_loc",
        "es_tmax_loc",
        "e_s",
        "PET_Trad",
    ]

    def pet_topo(x: dict[str, float], R: float, T: float, tmp: Path) -> float:
        return grass_eval(
            lines,
            {
                "tmean_topo": T,
                "m_vp": x["Delta_kPa_K"],
                "g_psy": x["gamma_kPa_K"],
                "total_sun_joules": R,
                "p_a": x["rho_a_kg_m3"],
                "vp_s_topo": 10.0 * x["vpd_kPa"],
                "vp_loc": 0.0,
                "ra": x["r_a_s_m"],
            },
            ["PET_topo"],
            "PET_topo",
            tmp,
        )

    def ra(x: dict[str, float], tmp: Path) -> float | None:
        if (x["z_m_m"], x["z_0_m"], x["U_z_m_s"]) != (2.0, 0.00137, 5.0):
            return None
        return grass_eval(lines, {}, ["ra"], "ra", tmp)

    def period(x: dict[str, float], tmp: Path) -> float:
        e = grass_eval(
            lines,
            {"PET_Trad": x["pet_mm_day"], "prcp": PRCP_PROBE, "tmean_loc": 1.0},
            ["E_ppt_trad"],
            "E_ppt_trad",
            tmp,
        )
        return PRCP_PROBE - e / 4185.5

    return {
        "EEMT.Legacy.Reemt.petTrad": lambda x, tmp: grass_eval(
            lines,
            {"hours_sun": x["H_h"], "e_s": x["e_s_kPa"], "tmean_loc": x["T_degC"]},
            ["PET_Trad"],
            "PET_Trad",
            tmp,
        ),
        "EEMT.Legacy.Reemt.petTradChain": lambda x, tmp: grass_eval(
            lines,
            {
                "tmin": x["T_min_degC"],
                "tmax": x["T_max_degC"],
                "hours_sun": x["hours_sun_h"],
                "dem_10m": 0.0,
                "dem_1km": 0.0,
            },
            chain,
            "PET_Trad",
            tmp,
        ),
        "EEMT.Legacy.Reemt.petPeriod": period,
        "EEMT.Legacy.Reemt.ra": ra,
        "EEMT.Legacy.Reemt.petTopoLine": lambda x, tmp: pet_topo(x, 0.0, 1.0, tmp),
        "EEMT.Legacy.Reemt.petTopo": lambda x, tmp: pet_topo(
            x, x["RnG_J_m2"], x["T_mean_degC"], tmp
        ),
    }


def run_grass(args: argparse.Namespace) -> dict[str, Any]:
    entries = load_entries(args.vectors)
    lines = reemt_lines(args.reemt)
    runners = grass_runners(lines)
    version = subprocess.run(
        ["g.version"], check=True, capture_output=True, text=True
    ).stdout.strip()
    subprocess.run(
        ["g.region", "n=1", "s=0", "e=1", "w=0", "rows=1", "cols=1"], check=True
    )
    used: set[str] = {
        "ra",
        "E_ppt_trad",
        "PET_topo",
        "PET_Trad",
        "tmin_loc",
        "tmax_loc",
        "tmean_loc",
        "es_tmin_loc",
        "es_tmax_loc",
        "e_s",
    }
    results, not_run = [], []
    with tempfile.TemporaryDirectory() as td:
        tmp = Path(td)
        for decl, fn in sorted(runners.items()):
            e = entries[decl]
            for c in e["cases"]:
                y = fn(case_inputs(e, c), tmp)
                rec = {
                    "lean_decl": decl,
                    "id": e["id"],
                    "vectors": "pet_legacy.json",
                    "runner": "grass:eemt/eemt/reemt.sh",
                    "case": c["name"],
                }
                if y is None:
                    not_run.append(
                        {
                            **rec,
                            "reason": "line hard-codes z_m = 2, z_0 = 0.00137, "
                            "U = 5; the case uses other inputs",
                        }
                    )
                else:
                    results.append({**rec, "outputs": {e["outputs"][0]: num(y)}})
    return {
        "grass": {
            "image": args.image,
            "image_id": args.image_id,
            "grass_version": version,
            "source": {
                "path": "eemt/eemt/reemt.sh",
                "commit": LEGACY_COMMIT,
                "sha256": sha256(args.reemt),
            },
            "lines": {k: lines[k] for k in sorted(used)},
        },
        "results": results,
        "not_run": not_run,
    }


# ----------------------------------------------------------------------------- Python
# runner


def function_statements(
    path: Path, func: str, targets: list[str]
) -> list[tuple[int, Any]]:
    """Assignments to `targets` inside `func`, in source order (nested blocks
    included)."""
    tree = ast.parse(path.read_text(), filename=str(path))
    fn = next(n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name == func)
    found: list[ast.Assign] = []

    def visit(body: list[ast.stmt]) -> None:
        for node in body:
            if (
                isinstance(node, ast.Assign)
                and len(node.targets) == 1
                and isinstance(node.targets[0], ast.Name)
                and node.targets[0].id in targets
            ):
                found.append(node)
            for field in ("body", "orelse", "finalbody"):
                sub = getattr(node, field, None)
                if isinstance(sub, list) and sub and isinstance(sub[0], ast.stmt):
                    visit(sub)

    visit(fn.body)
    missing = set(targets) - {n.targets[0].id for n in found}
    if missing:
        raise LookupError(f"{path}:{func}: no assignment to {sorted(missing)}")
    return [
        (n.lineno, compile(ast.Module(body=[n], type_ignores=[]), str(path), "exec"))
        for n in found
    ]


def module_globals(path: Path, extra: dict[str, Any] | None = None) -> dict[str, Any]:
    """Module-level imports and constant assignments of a legacy script, executed on
    their own (the scripts' other top-level statements, such as sys.path edits, are not
    run)."""
    tree = ast.parse(path.read_text(), filename=str(path))
    ns: dict[str, Any] = {"__name__": "legacy", **(extra or {})}
    for node in tree.body:
        keep = False
        if isinstance(node, ast.Import):
            keep = all(a.name in ("numpy", "os", "math") for a in node.names)
        elif isinstance(node, ast.Assign):
            keep = all(isinstance(t, ast.Name) for t in node.targets)
        if keep:
            try:
                exec(
                    compile(
                        ast.Module(body=[node], type_ignores=[]), str(path), "exec"
                    ),
                    ns,
                )
            except (NameError, AttributeError, TypeError):
                pass
    return ns


class PythonLegacy:
    def __init__(self, root: Path) -> None:
        import types

        import numpy as np

        self.np = np
        self.root = root
        self.globals = {
            SMOKE[0]: module_globals(root / SMOKE[0]),
            SEAZ[0]: module_globals(root / SEAZ[0]),
        }
        st = types.SimpleNamespace(**self.globals[SEAZ[0]])
        self.globals[PINALENO[0]] = module_globals(root / PINALENO[0], {"st": st})

    def run(
        self,
        where: tuple[str, str],
        targets: list[str],
        inputs: dict[str, float],
        out: str,
    ) -> float:
        path = self.root / where[0]
        ns = dict(self.globals[where[0]])
        ns.update(
            {
                k: self.np.full((1, 1), v, dtype=self.np.float64)
                for k, v in inputs.items()
            }
        )
        for _, code in function_statements(path, where[1], targets):
            exec(code, ns)
        return float(self.np.asarray(ns[out], dtype=self.np.float64).reshape(-1)[0])


def run_python(args: argparse.Namespace) -> dict[str, Any]:
    import platform

    entries = load_entries(args.vectors)
    canon = load_entries(args.canonical)
    py = PythonLegacy(args.root)
    chain = [
        "tmin_loc",
        "tmax_loc",
        "tmean_loc",
        "es_tmin",
        "es_tmax",
        "e_s",
        "PET_Trad",
    ]
    results: list[dict[str, Any]] = []

    def add(
        decl: str,
        entry: dict[str, Any],
        vectors: str,
        where: tuple[str, str],
        fn: Callable[[dict[str, float]], float],
        only: Callable[[dict[str, Any]], bool] = lambda c: True,
    ) -> None:
        for c in entry["cases"]:
            if not only(c):
                continue
            y = fn(case_inputs(entry, c))
            results.append(
                {
                    "lean_decl": decl,
                    "id": entry["id"],
                    "vectors": vectors,
                    "runner": f"python:{where[0]}:{where[1]}",
                    "case": c["name"],
                    "outputs": {entry["outputs"][0]: num(y)},
                }
            )

    for where in (SMOKE, SEAZ, PINALENO):
        e = entries["EEMT.Legacy.Reemt.petTrad"]
        add(
            e["lean_decl"],
            e,
            "pet_legacy.json",
            where,
            lambda x, w=where: py.run(
                w,
                ["PET_Trad"],
                {"hours_sun": x["H_h"], "e_s": x["e_s_kPa"], "tmean_loc": x["T_degC"]},
                "PET_Trad",
            ),
        )
        e = entries["EEMT.Legacy.Reemt.petTradChain"]
        add(
            e["lean_decl"],
            e,
            "pet_legacy.json",
            where,
            lambda x, w=where: py.run(
                w,
                chain,
                {
                    "tmin": x["T_min_degC"],
                    "tmax": x["T_max_degC"],
                    "hours_sun": x["hours_sun_h"],
                    "dem": 0.0,
                    "dem_1km": 0.0,
                },
                "PET_Trad",
            ),
        )
        e = canon["EEMT.aeroResistanceOpenWater"]
        add(
            e["lean_decl"],
            e,
            "pet.json",
            where,
            lambda x, w=where: py.run(w, ["ra"], {}, "ra"),
            only=lambda c, e=e: (
                [case_inputs(e, c)[k] for k in e["inputs"]] == [2.0, 0.00137, 5.0]
            ),
        )

    e = entries["EEMT.Legacy.Smoke.petTradMonthly"]

    def monthly(x: dict[str, float]) -> float:
        ept = py.run(
            SMOKE,
            ["PET_Trad", "E_ppt_trad"],
            {
                "hours_sun": x["hours_sun_sum_h"],
                "e_s": x["e_s_kPa"],
                "tmean_loc": x["T_degC"],
                "prcp": PRCP_PROBE,
            },
            "E_ppt_trad",
        )
        return PRCP_PROBE - ept / (py.globals[SMOKE[0]]["C_WATER"] * x["T_degC"])

    add(e["lean_decl"], e, "pet_legacy.json", SMOKE, monthly)
    e = entries["EEMT.Legacy.Smoke.petTopoRad"]
    add(
        e["lean_decl"],
        e,
        "pet_legacy.json",
        SMOKE,
        lambda x: py.run(
            SMOKE,
            ["eps", "g_psy", "m_vp", "ra", "denom_pm", "PET_topo"],
            {
                "dem": x["z_m"],
                "tmean_topo": x["T_mean_degC"],
                "total_sun_joules": x["R_J_m2"],
                "p_a": 1.0,
                "vp_s_topo": 0.0,
                "vp_loc": 0.0,
            },
            "PET_topo",
        ),
    )
    e = entries["EEMT.Legacy.Pinaleno.petTopo"]
    add(
        e["lean_decl"],
        e,
        "pet_legacy.json",
        PINALENO,
        lambda x: py.run(
            PINALENO,
            ["eps", "prcp_safe", "pet_ratio"],
            {"prcp": 1.0, "tmean_topo": x["T_mean_degC"]},
            "pet_ratio",
        ),
    )
    return {
        "python": {
            "python": platform.python_version(),
            "numpy": py.np.__version__,
            # sha256 of the file that was run; on the area branches it is the legacy
            # commit's file plus an SPDX header (no code change).
            "sources": {
                p: {"legacy_commit": LEGACY_COMMIT, "sha256": sha256(args.root / p)}
                for p in (SMOKE[0], SEAZ[0], PINALENO[0])
            },
        },
        "results": results,
        "not_run": [],
    }


# ----------------------------------------------------------------------------- fixture


def merge(path: Path, part: dict[str, Any], runner_prefix: str) -> None:
    old: dict[str, Any] = json.loads(path.read_text()) if path.exists() else {}

    def keep(rs: list[dict[str, Any]]) -> list[dict[str, Any]]:
        return [r for r in rs if not r["runner"].startswith(runner_prefix)]

    fixture = {
        "schema": SCHEMA,
        "family": "pet_legacy",
        "legacy_commit": LEGACY_COMMIT,
        "mappings": MAPPINGS,
        "grass": old.get("grass"),
        "python": old.get("python"),
        "results": keep(old.get("results", [])) + part["results"],
        "not_run": keep(old.get("not_run", [])) + part["not_run"],
    }
    for k in ("grass", "python"):
        if k in part:
            fixture[k] = part[k]
    order = lambda r: (r["lean_decl"], r["runner"], r["case"])  # noqa: E731
    fixture["results"].sort(key=order)
    fixture["not_run"].sort(key=order)
    path.write_text(json.dumps(fixture, indent=1, sort_keys=True) + "\n")


def main(argv: list[str] | None = None) -> int:
    here = Path(__file__).resolve().parent
    root = here.parents[2]
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("runner", choices=["grass", "python"])
    ap.add_argument(
        "--vectors", type=Path, default=root / "equations/refvec/pet_legacy.json"
    )
    ap.add_argument(
        "--canonical", type=Path, default=root / "equations/refvec/pet.json"
    )
    ap.add_argument(
        "--root",
        type=Path,
        default=root,
        help="tree holding the legacy Python scripts (python runner)",
    )
    ap.add_argument(
        "--reemt", type=Path, help="reemt.sh at the legacy commit (grass runner)"
    )
    ap.add_argument("--image", default="eemt:legacy-e7637f45c202")
    ap.add_argument("--image-id", default=os.environ.get("EEMT_LEGACY_IMAGE_ID", ""))
    ap.add_argument("--out", type=Path, default=here / "pet_legacy_outputs.json")
    args = ap.parse_args(argv)
    if args.runner == "grass":
        if args.reemt is None:
            ap.error("grass needs --reemt")
        merge(args.out, run_grass(args), "grass:")
    else:
        merge(args.out, run_python(args), "python:")
    print(f"wrote {args.out}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
