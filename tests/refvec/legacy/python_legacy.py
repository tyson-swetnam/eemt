# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""Run the real legacy Python code at the inputs of the ``*_legacy`` reference vectors.

The ``Legacy.*`` kernels in ``lean4-verification/EEMTKernel/*Legacy.lean`` are hand
transcriptions of legacy code. This module executes the code itself, at the same inputs,
so that a mis-transcription shows up as a difference between
``equations/refvec/<family>_legacy.json`` and what the code returns
(``tests/refvec/test_legacy_characterisation.py`` compares them).

Scope: every ``lean.legacy_refvec`` entry of ``equations/registry.toml`` whose
``source`` cites one of the three legacy Python scripts below, except the pet family
(``test_legacy_pet.py`` and ``capture_pet_legacy.py`` cover it, GRASS lines included).
Entries that cannot be run faithfully are listed in ``NOT_RUN`` with the reason.

How the code is run (a *site* is one script function):

* The script's module-level imports of numpy/os/math and its constant assignments are
  executed on their own (``module_globals``); ``eemt_pinaleno_year.py`` gets the
  streaming module's constants as ``st``, as its ``import seaz_eemt_streaming as st``
  would give it.
* The function's statements that the site names are taken from its syntax tree and
  executed in source order on 1x1 float64 NumPy arrays: ``("assign", x)`` is every plain
  assignment to ``x`` outside ``if`` blocks (loop bodies included), ``("if", x)`` the
  whole ``if`` statement whose body assigns ``x``, ``("for", x)`` the whole ``for``
  statement whose body mutates or assigns ``x``. The statements are the source text;
  nothing is rewritten.
* The site's ``bind`` maps the vector inputs to the code's variable names and ``out``
  reads the vector outputs back. The ``MAPPINGS`` text says the same in words.

Command line (needs NumPy; writes the fixture ``python_legacy_outputs.json``, sorted, no
timestamps)::

    cd tests/refvec/legacy && python3 python_legacy.py --out python_legacy_outputs.json
"""

from __future__ import annotations

import argparse
import ast
import hashlib
import json
import platform
import struct
import sys
import types
from collections.abc import Callable
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

SCHEMA = "eemt-legacy-capture/1"
LEGACY_COMMIT = "1bc6e9d183343d95580f279c8b1b6865f3da9e72"
REPO = Path(__file__).resolve().parents[3]

SMOKE = "scripts/eemt_smoke_test.py"
SEAZ = "scripts/seaz_eemt_streaming.py"
PINALENO = "pinaleno/scripts/eemt_pinaleno_year.py"
SCRIPTS = (SMOKE, SEAZ, PINALENO)

Spec = tuple[str, str]
Inputs = dict[str, float]


@dataclass
class Site:
    """One function of one legacy script that computes the kernel."""

    script: str
    func: str
    specs: list[Spec]
    bind: Callable[[Inputs], dict[str, Any]]
    out: Callable[[dict[str, Any]], dict[str, float]]
    #: Optional custom driver (loops over records); receives (run, inputs) and returns
    #: outputs.
    drive: (
        Callable[[Callable[[dict[str, Any]], dict[str, Any]], Inputs], dict[str, float]]
        | None
    ) = None
    #: Cases this site cannot represent: name of input -> predicate on its value, with
    #: reason.
    only_if: tuple[Callable[[Inputs], bool], str] | None = None


@dataclass
class Kernel:
    vectors: str  # family file name, e.g. "climate_legacy.json"
    lean_decl: str
    mapping: str
    sites: list[Site] = field(default_factory=list)


# ----------------------------------------------------------------------------- helpers


def bits(x: float) -> str:
    return "0x" + struct.pack(">d", x).hex()


def from_bits(b: str) -> float:
    return struct.unpack(">d", bytes.fromhex(b[2:]))[0]


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def first(ns: dict[str, Any], name: str) -> float:
    """The single value of a 1x1 array (or a scalar) in the namespace."""
    import numpy as np

    return float(np.asarray(ns[name], dtype=np.float64).reshape(-1)[0])


def module_globals(path: Path, extra: dict[str, Any] | None = None) -> dict[str, Any]:
    """Module-level numpy/os/math imports and constant assignments of a legacy script,
    executed on their own (the scripts' other top-level statements, such as sys.path
    edits and the ``import seaz_eemt_streaming as st`` of the Pinaleno script, are not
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


def _assigns(node: ast.AST, name: str) -> bool:
    return any(
        isinstance(n, ast.Assign)
        and any(isinstance(t, ast.Name) and t.id == name for t in n.targets)
        for n in ast.walk(node)
    )


def _mutates(node: ast.AST, name: str) -> bool:
    for n in ast.walk(node):
        if (
            isinstance(n, ast.Call)
            and isinstance(n.func, ast.Attribute)
            and isinstance(n.func.value, ast.Name)
            and n.func.value.id == name
        ):
            return True
    return _assigns(node, name)


def function_statements(
    path: Path, func: str, specs: list[Spec]
) -> list[tuple[int, Any]]:
    """The statements `specs` names inside `func`, compiled, in source order."""
    tree = ast.parse(path.read_text(), filename=str(path))
    fn = next(n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name == func)
    picked: dict[int, ast.stmt] = {}
    found: set[Spec] = set()

    def visit(body: list[ast.stmt]) -> None:
        for node in body:
            for kind, name in specs:
                if (
                    kind == "assign"
                    and isinstance(node, ast.Assign)
                    and len(node.targets) == 1
                    and isinstance(node.targets[0], ast.Name)
                    and node.targets[0].id == name
                ):
                    picked[node.lineno] = node
                    found.add((kind, name))
                elif (
                    kind == "if"
                    and isinstance(node, ast.If)
                    and any(_assigns(b, name) for b in node.body)
                ):
                    picked[node.lineno] = node
                    found.add((kind, name))
                elif (
                    kind == "for" and isinstance(node, ast.For) and _mutates(node, name)
                ):
                    picked[node.lineno] = node
                    found.add((kind, name))
            # descend into loops, with and try blocks (not into if blocks: their
            # assignments are conditional and are taken only as a whole, through an
            # ("if", x) spec)
            if isinstance(node, (ast.For, ast.While, ast.With, ast.Try)):
                for fld in ("body", "orelse", "finalbody"):
                    sub = getattr(node, fld, None)
                    if isinstance(sub, list) and sub and isinstance(sub[0], ast.stmt):
                        visit(sub)

    visit(fn.body)
    missing = set(specs) - found
    if missing:
        raise LookupError(f"{path.name}:{func}: no statement for {sorted(missing)}")
    return [
        (ln, compile(ast.Module(body=[picked[ln]], type_ignores=[]), str(path), "exec"))
        for ln in sorted(picked)
    ]


class Legacy:
    """Executes sites of the three legacy scripts of a checkout."""

    def __init__(self, root: Path = REPO) -> None:
        import numpy as np

        self.np = np
        self.root = root
        seaz = module_globals(root / SEAZ)
        self.globals = {
            SMOKE: module_globals(root / SMOKE),
            SEAZ: seaz,
            PINALENO: module_globals(
                root / PINALENO, {"st": types.SimpleNamespace(**seaz)}
            ),
        }

    def arr(self, v: Any) -> Any:
        if isinstance(v, Raw):
            return v.value
        if isinstance(v, (float, int)) and not isinstance(v, bool):
            return self.np.full((1, 1), float(v), dtype=self.np.float64)
        return v

    def runner(self, site: Site) -> Callable[[dict[str, Any]], dict[str, Any]]:
        code = function_statements(self.root / site.script, site.func, site.specs)
        base = self.globals[site.script]

        def run(binding: dict[str, Any]) -> dict[str, Any]:
            ns = dict(base)
            ns.update({k: self.arr(v) for k, v in binding.items()})
            for _, c in code:
                exec(c, ns)
            return ns

        return run

    def run_site(self, site: Site, x: Inputs) -> dict[str, float]:
        run = self.runner(site)
        if site.drive is not None:
            return site.drive(run, x)
        return site.out(run(site.bind(x)))


@dataclass(frozen=True)
class Raw:
    """A binding passed as is (not as a 1x1 array): a spatial median, a loop index."""

    value: Any


# ----------------------------------------------------------------------------- kernels


def _o(**names: str) -> Callable[[dict[str, Any]], dict[str, float]]:
    """out: vector output name -> code variable name."""
    return lambda ns: {k: first(ns, v) for k, v in names.items()}


def _days_sum(
    statements_out: str,
    per_day_bind: Callable[[float], dict[str, Any]],
    records: Callable[[Inputs], list[tuple[float, int]]],
    scale: Callable[[dict], float],
    out_name: str,
):
    """Driver: run the daily statements once per day of every record (T, days),
    accumulate the daily value in code order (acc += value), and convert the total with
    `scale`."""

    def drive(
        run: Callable[[dict[str, Any]], dict[str, Any]], x: Inputs
    ) -> dict[str, float]:
        import numpy as np

        acc = np.zeros((1, 1), dtype=np.float64)
        ns: dict[str, Any] = {}
        for t, d in records(x):
            ns = run(per_day_bind(t))
            v = ns[statements_out]
            for _ in range(d):
                acc += v
        return {out_name: float(acc.reshape(-1)[0]) / scale(ns)}

    return drive


def _npp_records(x: Inputs) -> list[tuple[float, int]]:
    out = []
    for m in range(1, 13):
        d = x[f"d_days_{m:02d}"]
        if d != int(d) or d < 0:
            raise ValueError(f"d_days_{m:02d} = {d} is not a day count")
        out.append((x[f"T_degC_{m:02d}"], int(d)))
    return out


def _pin_records(x: Inputs) -> list[tuple[float, int]]:
    return [(x[f"T_day{i}_degC"], 1) for i in (1, 2, 3)]


KERNELS: list[Kernel] = [
    Kernel(
        "terrain-horizon_legacy.json",
        "EEMT.Legacy.Terrain.northnessPython",
        "N = cos(slope_rad) * cos(aspect_rad) with slope_rad = beta_rad, aspect_rad = "
        "c_rad, "
        "in compute_eemt_month, compute_eemt_daily_to_monthly (smoke), "
        "compute_eemt_streaming "
        "(seaz) and compute_eemt_multiband (pinaleno).",
        [
            Site(
                s,
                f,
                [("assign", "N")],
                lambda x: {"slope_rad": x["beta_rad"], "aspect_rad": x["c_rad"]},
                _o(N="N"),
            )
            for s, f in (
                (SMOKE, "compute_eemt_month"),
                (SMOKE, "compute_eemt_daily_to_monthly"),
                (SEAZ, "compute_eemt_streaming"),
                (PINALENO, "compute_eemt_multiband"),
            )
        ],
    ),
    Kernel(
        "climate_legacy.json",
        "EEMT.Climate.Legacy.solarIndexProxy",
        "S_i statements (where then clip) with total_sun = S_topo_Wh_m2, flat_sun_mean "
        "= "
        "S_topo_domain_mean_Wh_m2 and the function's eps, in compute_eemt_month "
        "(smoke) and "
        "compute_eemt_streaming (seaz, module eps).",
        [
            Site(
                SMOKE,
                "compute_eemt_month",
                [("assign", "eps"), ("assign", "S_i")],
                lambda x: {
                    "total_sun": x["S_topo_Wh_m2"],
                    "flat_sun_mean": x["S_topo_domain_mean_Wh_m2"],
                },
                _o(S_proxy="S_i"),
            ),
            Site(
                SEAZ,
                "compute_eemt_streaming",
                [("assign", "S_i")],
                lambda x: {
                    "total_sun": x["S_topo_Wh_m2"],
                    "flat_sun_mean": x["S_topo_domain_mean_Wh_m2"],
                },
                _o(S_proxy="S_i"),
            ),
        ],
    ),
    Kernel(
        "climate_legacy.json",
        "EEMT.Climate.Legacy.tmeanTopoSeaz",
        "tmean_topo statement with tmin_loc = T_min_loc_degC, tmax_loc = "
        "T_max_loc_degC, "
        "S_i = S_i in compute_eemt_streaming (seaz) and compute_eemt_multiband "
        "(pinaleno).",
        [
            Site(
                s,
                f,
                [("assign", "tmean_topo")],
                lambda x: {
                    "tmin_loc": x["T_min_loc_degC"],
                    "tmax_loc": x["T_max_loc_degC"],
                    "S_i": x["S_i"],
                },
                _o(T_mean_topo_degC="tmean_topo"),
            )
            for s, f in (
                (SEAZ, "compute_eemt_streaming"),
                (PINALENO, "compute_eemt_multiband"),
            )
        ],
    ),
    Kernel(
        "climate_legacy.json",
        "EEMT.Climate.Legacy.svpGuarded",
        "es_tmin with tmin_loc = T_degC and es_tmax with tmax_loc = T_degC, in "
        "compute_eemt_month (smoke) and compute_eemt_streaming (seaz).",
        [
            Site(
                s,
                f,
                [("assign", v)],
                (lambda var: lambda x: {var: x["T_degC"]})(loc),
                _o(e0_kPa=v),
            )
            for s, f in (
                (SMOKE, "compute_eemt_month"),
                (SEAZ, "compute_eemt_streaming"),
            )
            for v, loc in (("es_tmin", "tmin_loc"), ("es_tmax", "tmax_loc"))
        ],
    ),
    Kernel(
        "climate_legacy.json",
        "EEMT.Climate.Legacy.esGuarded",
        "tmean_loc, es_tmin, es_tmax, e_s statements with tmin_loc = T_min_degC, "
        "tmax_loc = "
        "T_max_degC, in compute_eemt_month (smoke) and compute_eemt_streaming (seaz).",
        [
            Site(
                s,
                f,
                [
                    ("assign", "tmean_loc"),
                    ("assign", "es_tmin"),
                    ("assign", "es_tmax"),
                    ("assign", "e_s"),
                ],
                lambda x: {"tmin_loc": x["T_min_degC"], "tmax_loc": x["T_max_degC"]},
                _o(e_s_kPa="e_s"),
            )
            for s, f in (
                (SMOKE, "compute_eemt_month"),
                (SEAZ, "compute_eemt_streaming"),
            )
        ],
    ),
    Kernel(
        "climate_legacy.json",
        "EEMT.Climate.Legacy.vpLocPython",
        "vp_loc statement with the function's eps: tmin_topo = T_min_degC in "
        "compute_eemt_month (smoke); tmin_loc = T_min_degC in compute_eemt_streaming "
        "(seaz) "
        "and compute_eemt_multiband (pinaleno, eps = st.eps).",
        [
            Site(
                SMOKE,
                "compute_eemt_month",
                [("assign", "eps"), ("assign", "vp_loc")],
                lambda x: {"tmin_topo": x["T_min_degC"]},
                _o(vp_loc_hPa="vp_loc"),
            ),
            Site(
                SEAZ,
                "compute_eemt_streaming",
                [("assign", "vp_loc")],
                lambda x: {"tmin_loc": x["T_min_degC"]},
                _o(vp_loc_hPa="vp_loc"),
            ),
            Site(
                PINALENO,
                "compute_eemt_multiband",
                [("assign", "eps"), ("assign", "vp_loc")],
                lambda x: {"tmin_loc": x["T_min_degC"]},
                _o(vp_loc_hPa="vp_loc"),
            ),
        ],
    ),
    Kernel(
        "water_legacy.json",
        "EEMT.Legacy.Python.petRatio",
        "prcp_safe and pet_ratio statements with prcp = PPT_mm, PET_topo = PET_mm and "
        "the "
        "function's eps, in compute_eemt_month (smoke) and compute_eemt_streaming "
        "(seaz).",
        [
            Site(
                SMOKE,
                "compute_eemt_month",
                [("assign", "eps"), ("assign", "prcp_safe"), ("assign", "pet_ratio")],
                lambda x: {"prcp": x["PPT_mm"], "PET_topo": x["PET_mm"]},
                _o(pet_ratio="pet_ratio"),
            ),
            Site(
                SEAZ,
                "compute_eemt_streaming",
                [("assign", "prcp_safe"), ("assign", "pet_ratio")],
                lambda x: {"prcp": x["PPT_mm"], "PET_topo": x["PET_mm"]},
                _o(pet_ratio="pet_ratio"),
            ),
        ],
    ),
    Kernel(
        "water_legacy.json",
        "EEMT.Legacy.Python.aetBudyko",
        "prcp_safe, pet_ratio and AET_zb statements with prcp = PPT_mm, PET_topo = "
        "PET_mm, "
        "tmean_topo = 1 (temperature gate open), in compute_eemt_month (smoke) and "
        "compute_eemt_streaming (seaz).",
        [
            Site(
                SMOKE,
                "compute_eemt_month",
                [
                    ("assign", "eps"),
                    ("assign", "prcp_safe"),
                    ("assign", "pet_ratio"),
                    ("assign", "AET_zb"),
                ],
                lambda x: {
                    "prcp": x["PPT_mm"],
                    "PET_topo": x["PET_mm"],
                    "tmean_topo": 1.0,
                },
                _o(AET_mm="AET_zb"),
            ),
            Site(
                SEAZ,
                "compute_eemt_streaming",
                [
                    ("assign", "prcp_safe"),
                    ("assign", "pet_ratio"),
                    ("assign", "AET_zb"),
                ],
                lambda x: {
                    "prcp": x["PPT_mm"],
                    "PET_topo": x["PET_mm"],
                    "tmean_topo": 1.0,
                },
                _o(AET_mm="AET_zb"),
            ),
        ],
    ),
    Kernel(
        "water_legacy.json",
        "EEMT.Legacy.Smoke.twi",
        "compute_twi statements tan_slope (both), contributing_area and twi with "
        "flow_acc = "
        "n_cells, slope_rad = beta_rad, CELL_AREA = 100 from the module (smoke).",
        [
            Site(
                SMOKE,
                "compute_twi",
                [
                    ("assign", "tan_slope"),
                    ("assign", "contributing_area"),
                    ("assign", "twi"),
                ],
                lambda x: {"flow_acc": x["n_cells"], "slope_rad": x["beta_rad"]},
                _o(**{"lambda": "twi"}),
            )
        ],
    ),
    Kernel(
        "water_legacy.json",
        "EEMT.Legacy.Smoke.area",
        "compute_twi statement contributing_area = flow_acc * CELL_AREA with flow_acc "
        "= "
        "n_cells; the code's CELL_AREA = 100 m2 is c_m = 10 m, so only cases with c_m "
        "= 10 "
        "are run.",
        [
            Site(
                SMOKE,
                "compute_twi",
                [("assign", "contributing_area")],
                lambda x: {"flow_acc": x["n_cells"]},
                _o(A_m2="contributing_area"),
                only_if=(
                    lambda x: x["c_m"] == 10.0,
                    "CELL_AREA is hard-coded to 100 m2 (c_m = 10 m)",
                ),
            )
        ],
    ),
    Kernel(
        "water_legacy.json",
        "EEMT.Legacy.Python.mcwiAlphaMedian",
        "the 'if twi_median == 0' statement and a_i = twi / twi_median, with twi = "
        "lambda and "
        "twi_median = median (a Python float, as np.nanmedian returns), in "
        "compute_eemt_month "
        "(smoke), compute_eemt_streaming (seaz) and compute_eemt_multiband (pinaleno).",
        [
            Site(
                s,
                f,
                [("if", "twi_median"), ("assign", "a_i")],
                lambda x: {"twi": x["lambda"], "twi_median": Raw(float(x["median"]))},
                _o(alpha="a_i"),
            )
            for s, f in (
                (SMOKE, "compute_eemt_month"),
                (SEAZ, "compute_eemt_streaming"),
                (PINALENO, "compute_eemt_multiband"),
            )
        ],
    ),
    Kernel(
        "time_legacy.json",
        "EEMT.Time.Legacy.dayToMonthNonLeap",
        "compute_eemt_daily_to_monthly (smoke): day_to_month = [], the loop extending "
        "it over "
        "MONTH_DAYS, and mi = day_to_month[d] with d = doy - 1; month = mi + 1.",
        [
            Site(
                SMOKE,
                "compute_eemt_daily_to_monthly",
                [("assign", "day_to_month"), ("for", "day_to_month"), ("assign", "mi")],
                lambda x: {"d": Raw(int(x["doy"]) - 1)},
                lambda ns: {"month": float(ns["mi"] + 1)},
            )
        ],
    ),
    Kernel(
        "npp_eemt_legacy.json",
        "EEMT.Legacy.nppTopoReemt",
        "NPP_topo = 0.39 * dem + 346.0 * N - 187.0 with dem = z_m, N = northness, in "
        "compute_eemt_month (smoke), compute_eemt_streaming (seaz), "
        "compute_eemt_multiband "
        "(pinaleno).",
        [
            Site(
                s,
                f,
                [("assign", "NPP_topo")],
                lambda x: {"dem": x["z_m"], "N": x["northness"]},
                _o(npp_g_m2_yr="NPP_topo"),
            )
            for s, f in (
                (SMOKE, "compute_eemt_month"),
                (SEAZ, "compute_eemt_streaming"),
                (PINALENO, "compute_eemt_multiband"),
            )
        ],
    ),
    Kernel(
        "npp_eemt_legacy.json",
        "EEMT.Legacy.ePptTradPython",
        "E_ppt_trad statement with prcp = PPT_mm, PET_Trad = PET_Trad_cm, tmean_loc = "
        "T_degC "
        "and the module's C_WATER, in compute_eemt_month (smoke), "
        "compute_eemt_streaming "
        "(seaz), compute_eemt_multiband (pinaleno, st.C_WATER).",
        [
            Site(
                s,
                f,
                [("assign", "E_ppt_trad")],
                lambda x: {
                    "prcp": x["PPT_mm"],
                    "PET_Trad": x["PET_Trad_cm"],
                    "tmean_loc": x["T_degC"],
                },
                _o(E_PPT_J_m2="E_ppt_trad"),
            )
            for s, f in (
                (SMOKE, "compute_eemt_month"),
                (SEAZ, "compute_eemt_streaming"),
                (PINALENO, "compute_eemt_multiband"),
            )
        ],
    ),
    Kernel(
        "npp_eemt_legacy.json",
        "EEMT.Legacy.nppTradNoMask",
        "compute_eemt_streaming (seaz) daily statements NPP_trad and E_bio_trad with "
        "tmean_loc = T_degC_mm, run once per day of each record (d_days_mm days), the "
        "daily "
        "E_bio_trad accumulated in code order; npp = total / (H_BIO / 1000) (PPT and "
        "PET do "
        "not enter the code).",
        [
            Site(
                SEAZ,
                "compute_eemt_streaming",
                [("assign", "NPP_trad"), ("assign", "E_bio_trad")],
                lambda x: {},
                lambda ns: {},
                drive=_days_sum(
                    "E_bio_trad",
                    lambda t: {"tmean_loc": t},
                    _npp_records,
                    lambda ns: ns["H_BIO"] / 1000.0,
                    "npp_g_m2",
                ),
            )
        ],
    ),
    Kernel(
        "npp_eemt_legacy.json",
        "EEMT.Legacy.nppMiamiHybridPinaleno",
        "compute_eemt_multiband (pinaleno): NPP_P_annual with prcp_annual = P_mm_yr, "
        "then the "
        "daily NPP_T, NPP_trad and E_bio_trad with tmean_loc = T_dayN_degC for the "
        "three days, "
        "E_bio_trad accumulated; npp = total / (st.H_BIO / 1000).",
        [
            Site(
                PINALENO,
                "compute_eemt_multiband",
                [
                    ("assign", "NPP_P_annual"),
                    ("assign", "NPP_T"),
                    ("assign", "NPP_trad"),
                    ("assign", "E_bio_trad"),
                ],
                lambda x: {},
                lambda ns: {},
                drive=None,
            )
        ],
    ),
]


def _pinaleno_drive(
    run: Callable[[dict[str, Any]], dict[str, Any]], x: Inputs
) -> dict[str, float]:
    import numpy as np

    acc = np.zeros((1, 1), dtype=np.float64)
    ns: dict[str, Any] = {}
    for t, _ in _pin_records(x):
        ns = run({"prcp_annual": x["P_mm_yr"], "tmean_loc": t})
        acc += ns["E_bio_trad"]
    return {"npp_g_m2": float(acc.reshape(-1)[0]) / (ns["st"].H_BIO / 1000.0)}


KERNELS[-1].sites[0].drive = _pinaleno_drive

#: Python-sourced legacy oracles that are not run, with the reason.
NOT_RUN: dict[str, str] = {
    "EEMT.Climate.Legacy.svpBase10": (
        "the Python copies add eps = 1e-10 to the denominator; their oracle is "
        "EEMT.Climate.Legacy.vpLocPython, which is run"
    ),
    "EEMT.Time.Legacy.flatProxyMean": (
        "composite of the sol/sol/run-workflow day table (time.monthly_sum) and "
        "smoke:748; the monthly flat sum is read from rasters in the code, so there is "
        "no statement to run on the vector inputs (a, b, month)"
    ),
    "EEMT.Time.Legacy.jToMJTwice": (
        "describes the daily-mode composition (components already divided by 1e6, then "
        "divided again at smoke:962); running the single statement would only restate "
        "the kernel"
    ),
}

#: pet-family kernels are characterised by test_legacy_pet.py.
PET_FAMILY_FILE = "pet_legacy.json"


# ----------------------------------------------------------------------------- capture


def load_vectors(root: Path, name: str) -> dict[str, dict[str, Any]]:
    data = json.loads((root / "equations" / "refvec" / name).read_text())
    return {e["lean_decl"]: e for e in data["equations"]}


def case_inputs(case: dict[str, Any]) -> Inputs:
    return {k: from_bits(v["bits"]) for k, v in case["in"].items()}


def capture(root: Path = REPO) -> dict[str, Any]:
    import numpy as np

    legacy = Legacy(root)
    results: list[dict[str, Any]] = []
    not_run: list[dict[str, Any]] = []
    files: dict[str, dict[str, dict[str, Any]]] = {}
    with np.errstate(all="ignore"):
        for k in KERNELS:
            entries = files.setdefault(k.vectors, load_vectors(root, k.vectors))
            entry = entries[k.lean_decl]
            for site in k.sites:
                runner = f"python:{site.script}:{site.func}"
                for case in entry["cases"]:
                    x = case_inputs(case)
                    if site.only_if is not None and not site.only_if[0](x):
                        not_run.append(
                            {
                                "lean_decl": k.lean_decl,
                                "case": case["name"],
                                "runner": runner,
                                "reason": site.only_if[1],
                            }
                        )
                        continue
                    got = legacy.run_site(site, x)
                    results.append(
                        {
                            "vectors": k.vectors,
                            "lean_decl": k.lean_decl,
                            "case": case["name"],
                            "runner": runner,
                            "outputs": {
                                n: {"bits": bits(v), "repr": repr(v)}
                                for n, v in sorted(got.items())
                            },
                        }
                    )
    results.sort(key=lambda r: (r["vectors"], r["lean_decl"], r["case"], r["runner"]))
    not_run.sort(key=lambda r: (r["lean_decl"], r["case"], r["runner"]))
    return {
        "schema": SCHEMA,
        "legacy_commit": LEGACY_COMMIT,
        "python": {
            "version": platform.python_version(),
            "numpy": np.__version__,
            "sources": {s: {"sha256": sha256(root / s)} for s in SCRIPTS},
        },
        "mappings": {k.lean_decl: k.mapping for k in KERNELS},
        "not_run_kernels": NOT_RUN,
        "not_run": not_run,
        "results": results,
    }


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--out", type=Path, required=True)
    ap.add_argument("--root", type=Path, default=REPO)
    args = ap.parse_args(argv)
    data = capture(args.root)
    args.out.write_text(json.dumps(data, indent=1, sort_keys=True) + "\n")
    print(
        f"python_legacy: {len(data['results'])} outputs, {len(data['not_run'])} cases "
        f"not run, "
        f"{len(data['not_run_kernels'])} kernels not run -> {args.out}"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
