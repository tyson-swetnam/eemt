# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""EEMT workflow: the multi-year summary report (``scripts/eemt_multiyear_report.py``).

Reads one per-year CSV of monthly spatial means for each year and writes a plain-text
report and a CSV of annual values. Two per-year CSV schemas are read; the schema and
the provenance of every year are recorded and printed:

- ``canonical``: what :func:`eemt_workflow.drivers.run_year` writes since the 2026
  validation (units in the column names, SDR-040 A): ``monthly_stats_<year>.csv`` with
  ``t_mean_loc_degC``, ``eemt_<p>_mean_MJ_m2`` and ``npp_trad_mean_g_m2``, next to the
  run's provenance record ``eemt_provenance_<year>.json``. Searched as
  ``<input>/<year>/monthly_stats_<year>.csv`` (``scripts/run_all_years.sh``),
  ``<input>/monthly_stats_<year>.csv`` (one year CLI output directory) and
  ``<input>/yearly_stats/stats_<year>.csv`` (the copy ``run_all_years.sh`` makes). A
  year whose provenance record has a status other than ``complete`` is not used.
- ``legacy``: ``<input>/<year>/monthly_stats.csv`` with the unit-less columns
  ``eemt_<p>_mean``, ``tmean_loc`` and ``npp_trad_mean`` of the pre-2026 smoke-test
  and streaming scripts (r.sun step = 15 h and legacy formulas). Such numbers are not
  validated; the report labels them as legacy.

Years made by different code or settings are never combined silently: unless
``allow_mixed`` is set, :func:`multiyear_report` raises :class:`MixedProvenance` when
the years used differ in schema or in the run configuration of their provenance
records (package version, git commit, formula table, mode, parameters, DEM and TWI
hashes).

Conventions (all approved decisions):

- A year is used only if its CSV has exactly twelve rows, January to December, with a
  finite value in every column the report reads (SDR-063 A; complete periods only,
  SDR-041 A). Other years are listed as missing or incomplete, with the reason.
- Annual EEMT is the sum of the twelve monthly spatial-mean totals, in MJ m-2 yr-1
  (SDR-023 A). The product (EEMT_TRAD or EEMT_TOPO) is named in every heading.
- Annual mean temperature is the day-weighted mean of the monthly means on the Daymet
  calendar of that year (:func:`eemt_core.aggregate.annual_mean_weighted`; SDR-039 A,
  SDR-018 A).
- Every "+/-" and standard deviation is the sample standard deviation, ddof = 1
  (:func:`eemt_workflow.stats.describe`; SDR-063 A).
- Two groups of years are compared with Welch's test, p from Student's t with
  Welch-Satterthwaite degrees of freedom; the trend is tested with the t test of the
  least-squares slope (SDR-062 A).

ENSO groups. The legacy script carried hand-written year lists whose comment states the
rule "DJF Oceanic Nino Index >= +0.5 (El Nino) / <= -0.5 (La Nina), strong at
|ONI| >= 1.5"; six years in those lists do not follow it (finding F-C-206).
``enso="legacy"`` (the default) keeps the legacy lists unchanged until the owner
decides; ``enso="oni"`` classifies by the stated rule from an ONI table (the NOAA CPC
table bundled here, or one read with :func:`read_oni_table`); ``enso="none"`` omits the
ENSO analysis.
"""

from __future__ import annotations

import csv
import hashlib
import json
import math
import os
import tempfile
from collections.abc import Iterable, Mapping, Sequence
from dataclasses import dataclass, field
from pathlib import Path
from typing import Literal

import numpy as np

from eemt_core.aggregate import annual_mean_weighted
from eemt_core.calendar import daymet_calendar
from eemt_core.equations import eemt_annual_from_monthly_totals
from eemt_workflow import stats

__all__ = [
    "ENSO_PHASES",
    "LEGACY_ENSO_LISTS",
    "MONTHS",
    "SCHEMAS",
    "ONI_DJF_NOAA_CPC",
    "PRODUCTS",
    "AnnualValues",
    "IncompleteYear",
    "Loaded",
    "MixedProvenance",
    "MonthlyRecord",
    "MultiyearReport",
    "Schema",
    "annual_values",
    "classify_enso_legacy",
    "classify_enso_oni",
    "detect_schema",
    "find_monthly_csv",
    "load_years",
    "provenance_groups",
    "multiyear_report",
    "read_monthly_csv",
    "read_oni_table",
    "render_annual_csv",
    "render_report",
    "write_text_atomic",
]

#: Month names as the per-year CSVs write them (column ``month``).
MONTHS: tuple[str, ...] = (
    "jan", "feb", "mar", "apr", "may", "jun",
    "jul", "aug", "sep", "oct", "nov", "dec",
)  # fmt: skip

#: EEMT products of the per-year CSVs: key -> (column prefix, display name).
PRODUCTS: dict[str, tuple[str, str]] = {
    "trad": ("eemt_trad", "EEMT_TRAD"),
    "topo": ("eemt_topo", "EEMT_TOPO"),
}

EnsoPhase = Literal["strong_el_nino", "el_nino", "neutral", "la_nina", "strong_la_nina"]
#: ENSO phases, warm to cold.
ENSO_PHASES: tuple[str, ...] = (
    "strong_el_nino",
    "el_nino",
    "neutral",
    "la_nina",
    "strong_la_nina",
)
_PHASE_LABEL = {
    "strong_el_nino": "Strong El Nino",
    "el_nino": "El Nino",
    "neutral": "Neutral",
    "la_nina": "La Nina",
    "strong_la_nina": "Strong La Nina",
}

#: The year lists of the legacy script (scripts/eemt_multiyear_report.py at 1bc6e9d,
#: lines 38-51), kept verbatim as the default classification until the owner decides
#: on F-C-206. Strong years are members of the El Nino / La Nina lists too.
LEGACY_ENSO_LISTS: dict[str, frozenset[int]] = {
    "el_nino": frozenset(
        (1983, 1987, 1988, 1992, 1995, 1998, 2003, 2005, 2007, 2010, 2015, 2016)
        + (2019, 2024)
    ),
    "strong_el_nino": frozenset((1983, 1998, 2016)),
    "la_nina": frozenset(
        (1984, 1985, 1989, 1996, 1999, 2000, 2001, 2006, 2008, 2009, 2011, 2012)
        + (2018, 2021, 2022, 2023)
    ),
    "strong_la_nina": frozenset((1989, 1999, 2000, 2008, 2011)),
}

#: DJF Oceanic Nino Index (ERSSTv5 anomaly, degC) by the year of January: the season
#: December (year - 1) to February (year). Source: NOAA Climate Prediction Center,
#: https://www.cpc.ncep.noaa.gov/data/indices/oni.ascii.txt, column ANOM of the DJF
#: rows, fetched 2026-12-10 (file sha256 437ecb9a1775e8954a4cb88abbf52d6f436077b0e3799c
#: 637228d364768c14e8). U.S. Government work (public domain). NOAA revises the
#: table; pass a newer copy with ``read_oni_table``.
ONI_DJF_NOAA_CPC: dict[int, float] = {
    1980: 0.62, 1981: -0.27, 1982: -0.05, 1983: 2.14, 1984: -0.63, 1985: -1.01,
    1986: -0.40, 1987: 1.18, 1988: 0.63, 1989: -1.64, 1990: 0.18, 1991: 0.35,
    1992: 1.54, 1993: 0.13, 1994: 0.07, 1995: 0.88, 1996: -0.88, 1997: -0.41,
    1998: 2.22, 1999: -1.51, 2000: -1.47, 2001: -0.76, 2002: -0.15, 2003: 0.90,
    2004: 0.34, 2005: 0.62, 2006: -0.86, 2007: 0.62, 2008: -1.76, 2009: -0.89,
    2010: 1.47, 2011: -1.29, 2012: -0.71, 2013: -0.24, 2014: -0.24, 2015: 0.73,
    2016: 2.50, 2017: -0.08, 2018: -0.71, 2019: 0.99, 2020: 0.71, 2021: -0.99,
    2022: -0.76, 2023: -0.55, 2024: 1.84, 2025: -0.46, 2026: -0.39,
}  # fmt: skip

#: ONI thresholds of the rule stated in the legacy script, degC.
ONI_EVENT = 0.5
ONI_STRONG = 1.5


# ----------------------------------------------------------------------------- input


class IncompleteYear(ValueError):
    """A per-year CSV that the report cannot use, with the reason."""


class MixedProvenance(ValueError):
    """The years of a report come from different schemas or run configurations."""


@dataclass(frozen=True)
class Schema:
    """Column names (``{p}`` = product prefix) and units of one per-year CSV schema."""

    name: str
    eemt: str
    tmean: str
    npp: str
    npp_unit: str
    note: str


#: The two per-year CSV schemas the report reads (see the module docstring).
SCHEMAS: dict[str, Schema] = {
    "canonical": Schema(
        name="canonical",
        eemt="{p}_mean_MJ_m2",
        tmean="t_mean_loc_degC",
        npp="npp_trad_mean_g_m2",
        npp_unit="g m-2 month-1",
        note="units in the column names (SDR-040 A), written by eemt_workflow.drivers",
    ),
    "legacy": Schema(
        name="legacy",
        eemt="{p}_mean",
        tmean="tmean_loc",
        npp="npp_trad_mean",
        npp_unit="unit not recorded",
        note=(
            "LEGACY pre-2026 code (r.sun step = 15 h, legacy formulas); "
            "not validated, for comparison only"
        ),
    ),
}

#: Keys of a provenance record that identify the run configuration; years whose
#: values differ are not combined without ``allow_mixed``. Inputs that change from
#: year to year (Daymet, solar) are not compared.
_CONFIG_KEYS = ("schema", "eemt_workflow", "git_sha", "formulas", "mode", "params")
_CONFIG_INPUTS = ("dem", "twi")


@dataclass(frozen=True)
class MonthlyRecord:
    """The twelve monthly values of one year that the report reads, with the schema of
    its CSV and the run configuration of its provenance record (``None`` when the
    CSV has none: always for ``legacy``)."""

    year: int
    path: Path
    eemt_mj_m2: tuple[float, ...]
    tmean_degc: tuple[float, ...]
    npp: tuple[float, ...] | None
    schema: str = "legacy"
    npp_unit: str = SCHEMAS["legacy"].npp_unit
    provenance_path: Path | None = None
    config: str | None = None
    #: Canonical schema, product ``topo``: the monthly ``eemt_topo_valid_cells``
    #: (cells over which each monthly EEMT_Topo mean was taken); else ``None``.
    topo_cells: tuple[int, ...] | None = None

    @property
    def group(self) -> tuple[str, str | None]:
        """Provenance group: (schema, run configuration)."""
        return (self.schema, self.config)


def _candidates(input_dir: Path, year: int) -> list[Path]:
    return [
        input_dir / str(year) / f"monthly_stats_{year}.csv",
        input_dir / f"monthly_stats_{year}.csv",
        input_dir / "yearly_stats" / f"stats_{year}.csv",
        input_dir / str(year) / "monthly_stats.csv",
    ]


def find_monthly_csv(input_dir: Path, year: int) -> Path | None:
    """The first existing per-year CSV of ``year`` in the search order of the module
    docstring (canonical layouts first, then the legacy one), else None."""
    for p in _candidates(input_dir, year):
        if p.is_file():
            return p
    return None


def _header(path: Path) -> list[str]:
    with open(path, newline="") as f:
        return next(csv.reader(f), [])


def detect_schema(path: Path, product: str = "trad") -> Schema:
    """The schema of a per-year CSV, from its header; IncompleteYear if neither."""
    prefix, _ = PRODUCTS[product]
    cols = set(_header(path))
    for sc in SCHEMAS.values():
        if sc.eemt.format(p=prefix) in cols and sc.tmean in cols:
            return sc
    raise IncompleteYear(
        f"{path}: unknown CSV schema (no {SCHEMAS['canonical'].tmean!r} or "
        f"{SCHEMAS['legacy'].tmean!r} with the {prefix} mean column)"
    )


def _provenance_path(input_dir: Path, csv_path: Path, year: int) -> Path | None:
    name = f"eemt_provenance_{year}.json"
    for p in (csv_path.parent / name, input_dir / str(year) / name, input_dir / name):
        if p.is_file():
            return p
    return None


def _run_config(prov: Mapping[str, object]) -> str:
    inputs = prov.get("inputs")
    inputs = inputs if isinstance(inputs, Mapping) else {}
    key = {k: prov.get(k) for k in _CONFIG_KEYS}
    key["inputs"] = {k: inputs.get(k) for k in _CONFIG_INPUTS}
    return json.dumps(key, sort_keys=True, separators=(",", ":"))


def _month_ok(value: str, i: int) -> bool:
    v = value.strip().lower()
    return v == MONTHS[i] or v == str(i + 1) or v == f"{i + 1:02d}"


def _column(rows: list[dict[str, str]], name: str, path: Path) -> tuple[float, ...]:
    out = []
    for i, row in enumerate(rows):
        raw = row.get(name)
        if raw is None:
            raise IncompleteYear(f"{path}: no column {name!r}")
        try:
            v = float(raw)
        except ValueError:
            raise IncompleteYear(
                f"{path}: {name} of {MONTHS[i]} is not a number: {raw!r}"
            ) from None
        if not math.isfinite(v):
            raise IncompleteYear(f"{path}: {name} of {MONTHS[i]} is {raw.strip()}")
        out.append(v)
    return tuple(out)


def read_monthly_csv(
    path: Path, year: int, product: str = "trad", *, input_dir: Path | None = None
) -> MonthlyRecord:
    """Read one per-year CSV of either schema; raise :class:`IncompleteYear` unless it
    has exactly twelve rows in calendar order and finite values in the columns the
    report uses, or (canonical schema) when its provenance record is not
    ``complete``. ``input_dir`` is where the provenance record of a copied CSV
    (``yearly_stats/``) is also searched."""
    prefix, _ = PRODUCTS[product]
    sc = detect_schema(path, product)
    prov_path: Path | None = None
    config: str | None = None
    if sc.name == "canonical":
        prov_path = _provenance_path(input_dir or path.parent, path, year)
        if prov_path is not None:
            try:
                prov = json.loads(prov_path.read_text())
            except (OSError, ValueError) as e:
                raise IncompleteYear(f"{prov_path}: unreadable ({e})") from None
            if not isinstance(prov, dict):
                raise IncompleteYear(f"{prov_path}: not a provenance record")
            status = prov.get("status")
            if status != "complete":
                raise IncompleteYear(f"{prov_path}: run status is {status!r}")
            if prov.get("year") not in (None, year):
                raise IncompleteYear(f"{prov_path}: record is for {prov.get('year')}")
            config = _run_config(prov)
    with open(path, newline="") as f:
        rows = list(csv.DictReader(f))
    if len(rows) != 12:
        raise IncompleteYear(f"{path}: {len(rows)} monthly rows, expected 12")
    if all("month" in r for r in rows):
        for i, r in enumerate(rows):
            if not _month_ok(r["month"], i):
                got, want = r["month"], MONTHS[i]
                raise IncompleteYear(
                    f"{path}: row {i + 1} is month {got!r}, expected {want!r}"
                )
    eemt = _column(rows, sc.eemt.format(p=prefix), path)
    tmean = _column(rows, sc.tmean, path)
    npp = _column(rows, sc.npp, path) if product == "trad" else None
    topo_cells = None
    if product == "topo" and sc.name == "canonical" and TOPO_CELLS in rows[0]:
        topo_cells = tuple(int(round(v)) for v in _column(rows, TOPO_CELLS, path))
    return MonthlyRecord(
        year,
        path,
        eemt,
        tmean,
        npp,
        sc.name,
        sc.npp_unit,
        prov_path,
        config,
        topo_cells,
    )


#: Canonical per-year CSV column: valid DEM cells with a finite EEMT_Topo that month.
TOPO_CELLS = "eemt_topo_valid_cells"


def varying_topo_domain(
    records: Mapping[int, MonthlyRecord],
) -> dict[int, tuple[int, int]]:
    """Years whose monthly EEMT_Topo means were taken over different numbers of
    cells: year -> (fewest, most). Their annual value (the sum of the twelve means)
    is then not the annual EEMT of any fixed set of cells (finding F-C-577)."""
    out = {}
    for y, rec in sorted(records.items()):
        if rec.topo_cells and min(rec.topo_cells) != max(rec.topo_cells):
            out[y] = (min(rec.topo_cells), max(rec.topo_cells))
    return out


@dataclass
class Loaded:
    """Per-year records, plus the years without a CSV and the unusable ones."""

    records: dict[int, MonthlyRecord] = field(default_factory=dict)
    missing: list[int] = field(default_factory=list)
    incomplete: dict[int, str] = field(default_factory=dict)


def load_years(input_dir: Path, years: Iterable[int], product: str = "trad") -> Loaded:
    """Read the per-year CSVs of ``years`` under ``input_dir``. A year that has CSVs of
    both schemas is ambiguous and not used."""
    out = Loaded()
    for year in years:
        found = [p for p in _candidates(input_dir, year) if p.is_file()]
        if not found:
            out.missing.append(year)
            continue
        try:
            kinds = {detect_schema(p, product).name for p in found}
            if len(kinds) > 1:
                names = ", ".join(str(p) for p in found)
                raise IncompleteYear(
                    f"both canonical and legacy CSVs for {year} ({names}); "
                    "remove one or use another --input-dir"
                )
            out.records[year] = read_monthly_csv(
                found[0], year, product, input_dir=input_dir
            )
        except IncompleteYear as e:
            out.incomplete[year] = str(e)
    return out


def provenance_groups(
    records: Mapping[int, MonthlyRecord],
) -> dict[tuple[str, str | None], list[int]]:
    """Years by provenance group (schema, run configuration), in year order."""
    out: dict[tuple[str, str | None], list[int]] = {}
    for y in sorted(records):
        out.setdefault(records[y].group, []).append(y)
    return out


# ------------------------------------------------------------------------ annual values


@dataclass(frozen=True)
class AnnualValues:
    """Annual values of one year (units in the field names)."""

    year: int
    eemt_mj_m2_yr: float
    eemt_peak_month_mj_m2: float
    tmean_weighted_degc: float
    npp_peak: float | None


def annual_values(rec: MonthlyRecord) -> AnnualValues:
    """Annual EEMT (the twelve monthly spatial-mean totals summed by
    ``eemt_core.equations.eemt_annual_from_monthly_totals``, MJ m-2 yr-1, SDR-023 A),
    the largest monthly value, the day-weighted annual mean temperature on the Daymet
    calendar of the year (SDR-039 A) and the largest monthly NPP (in the unit of the
    CSV's schema)."""
    total = float(eemt_annual_from_monthly_totals(*rec.eemt_mj_m2))
    tmean = float(
        annual_mean_weighted(
            int(daymet_calendar(rec.year)), np.asarray(rec.tmean_degc, dtype=np.float64)
        )
    )
    return AnnualValues(
        year=rec.year,
        eemt_mj_m2_yr=total,
        eemt_peak_month_mj_m2=max(rec.eemt_mj_m2),
        tmean_weighted_degc=tmean,
        npp_peak=None if rec.npp is None else max(rec.npp),
    )


# ------------------------------------------------------------------------------- ENSO


def classify_enso_legacy(years: Iterable[int]) -> dict[int, str]:
    """ENSO phase of each year from :data:`LEGACY_ENSO_LISTS` (strong first)."""
    out: dict[int, str] = {}
    for y in years:
        if y in LEGACY_ENSO_LISTS["strong_el_nino"]:
            out[y] = "strong_el_nino"
        elif y in LEGACY_ENSO_LISTS["el_nino"]:
            out[y] = "el_nino"
        elif y in LEGACY_ENSO_LISTS["strong_la_nina"]:
            out[y] = "strong_la_nina"
        elif y in LEGACY_ENSO_LISTS["la_nina"]:
            out[y] = "la_nina"
        else:
            out[y] = "neutral"
    return out


def classify_enso_oni(years: Iterable[int], oni: Mapping[int, float]) -> dict[int, str]:
    """ENSO phase of each year from its DJF ONI by the rule the legacy script states:
    ONI >= 1.5 strong El Nino, >= 0.5 El Nino, <= -1.5 strong La Nina, <= -0.5 La Nina,
    otherwise neutral. This is a single-season rule, not NOAA's episode definition (five
    consecutive overlapping seasons). A year missing from ``oni`` raises KeyError."""
    out: dict[int, str] = {}
    for y in years:
        if y not in oni:
            raise KeyError(f"no DJF ONI value for {y}")
        v = oni[y]
        if v >= ONI_STRONG:
            out[y] = "strong_el_nino"
        elif v >= ONI_EVENT:
            out[y] = "el_nino"
        elif v <= -ONI_STRONG:
            out[y] = "strong_la_nina"
        elif v <= -ONI_EVENT:
            out[y] = "la_nina"
        else:
            out[y] = "neutral"
    return out


def read_oni_table(path: Path) -> dict[int, float]:
    """DJF ONI by year from NOAA's ``oni.ascii.txt`` (rows ``SEAS YR TOTAL ANOM``, DJF
    rows used) or from a CSV with columns ``year,oni_djf``."""
    text = Path(path).read_text()
    out: dict[int, float] = {}
    first = text.lstrip().split(None, 1)[0] if text.strip() else ""
    if first == "SEAS":
        for line in text.splitlines()[1:]:
            parts = line.split()
            if len(parts) == 4 and parts[0] == "DJF":
                out[int(parts[1])] = float(parts[3])
    else:
        for row in csv.DictReader(text.splitlines()):
            out[int(row["year"])] = float(row["oni_djf"])
    if not out:
        raise ValueError(f"{path}: no DJF ONI values found")
    return out


# ----------------------------------------------------------------------------- report


@dataclass
class MultiyearReport:
    """Everything the report prints; built by :func:`multiyear_report`."""

    input_dir: Path
    product: str
    years_requested: tuple[int, int]
    site: str | None
    enso_source: str
    loaded: Loaded
    annual: dict[int, AnnualValues]
    phases: dict[int, str]
    input_digest: str
    allow_mixed: bool = False


def _span(ys: Sequence[int]) -> str:
    return f"{ys[0]}-{ys[-1]} ({len(ys)} years)" if len(ys) > 1 else f"{ys[0]} (1 year)"


def _describe_group(key: tuple[str, str | None], ys: Sequence[int]) -> str:
    schema, config = key
    if schema == "legacy":
        what = f"legacy schema: {SCHEMAS['legacy'].note}"
    elif config is None:
        what = "canonical schema, no provenance record found"
    else:
        c = json.loads(config)
        params = hashlib.sha256(
            json.dumps(c["params"], sort_keys=True).encode()
        ).hexdigest()
        dem = (c["inputs"].get("dem") or "")[:12] or "unknown"
        what = (
            f"canonical schema, provenance {c['schema']}: eemt_workflow "
            f"{c['eemt_workflow']}, git {c['git_sha'] or 'not recorded'}, formulas "
            f"{c['formulas']}, mode {c['mode']}, parameters sha256 {params[:12]}, "
            f"DEM sha256 {dem}"
        )
    return f"{what}: {_span(ys)}"


def _digest(paths: Sequence[Path]) -> str:
    h = hashlib.sha256()
    for p in paths:
        h.update(p.name.encode())
        h.update(hashlib.sha256(p.read_bytes()).digest())
    return h.hexdigest()


def multiyear_report(
    input_dir: Path,
    *,
    start_year: int,
    end_year: int,
    product: str = "trad",
    site: str | None = None,
    enso: Literal["legacy", "oni", "none"] = "legacy",
    oni: Mapping[int, float] | None = None,
    allow_mixed: bool = False,
) -> MultiyearReport:
    """Load the per-year CSVs of ``start_year..end_year`` and compute the annual values
    and ENSO phases (see the module docstring). Raise :class:`MixedProvenance` when the
    usable years come from more than one provenance group, unless ``allow_mixed``."""
    if product not in PRODUCTS:
        raise ValueError(f"product must be one of {sorted(PRODUCTS)}, got {product!r}")
    if end_year < start_year:
        raise ValueError("end_year is before start_year")
    years = range(start_year, end_year + 1)
    loaded = load_years(input_dir, years, product)
    groups = provenance_groups(loaded.records)
    if len(groups) > 1 and not allow_mixed:
        raise MixedProvenance(
            "the years under "
            f"{input_dir} come from {len(groups)} different schemas or run "
            "configurations: "
            + "; ".join(_describe_group(k, v) for k, v in groups.items())
            + ". Report them separately, or pass allow_mixed (--allow-mixed) to "
            "combine them with a warning in the report."
        )
    annual = {y: annual_values(r) for y, r in sorted(loaded.records.items())}
    if enso == "legacy":
        phases = classify_enso_legacy(annual)
        source = "legacy year lists (scripts/eemt_multiyear_report.py at 1bc6e9d)"
    elif enso == "oni":
        table = ONI_DJF_NOAA_CPC if oni is None else oni
        phases = classify_enso_oni(annual, table)
        source = "DJF ONI table" + (
            " (NOAA CPC, fetched 2026-12-10)" if oni is None else " (user supplied)"
        )
    elif enso == "none":
        phases = {}
        source = "none"
    else:
        raise ValueError(f"enso must be legacy, oni or none, got {enso!r}")
    digest = _digest([loaded.records[y].path for y in sorted(loaded.records)])
    return MultiyearReport(
        input_dir=input_dir,
        product=product,
        years_requested=(start_year, end_year),
        site=site,
        enso_source=source,
        loaded=loaded,
        annual=annual,
        phases=phases,
        input_digest=digest,
        allow_mixed=allow_mixed,
    )


def _groups(r: MultiyearReport) -> list[tuple[str, list[int]]]:
    """Report groups: all years, then El Nino (incl. strong), La Nina (incl. strong),
    neutral, strong El Nino, strong La Nina."""
    ys = sorted(r.annual)
    out = [("All years", ys)]
    if not r.phases:
        return out
    ph = r.phases
    out += [
        ("El Nino", [y for y in ys if ph[y] in ("el_nino", "strong_el_nino")]),
        ("La Nina", [y for y in ys if ph[y] in ("la_nina", "strong_la_nina")]),
        ("Neutral", [y for y in ys if ph[y] == "neutral"]),
        ("Strong El Nino", [y for y in ys if ph[y] == "strong_el_nino"]),
        ("Strong La Nina", [y for y in ys if ph[y] == "strong_la_nina"]),
    ]
    return out


def _fmt(v: float | None, spec: str, width: int) -> str:
    if v is None or not math.isfinite(v):
        return f"{'n/a':>{width}}"
    return f"{v:>{width}{spec}}"


def _signif(p: float) -> str:
    if not math.isfinite(p):
        return "n/a"
    return "***" if p < 0.001 else "**" if p < 0.01 else "*" if p < 0.05 else "ns"


def _time_series(r: MultiyearReport, width: int = 60) -> list[str]:
    ys = sorted(r.annual)
    vals = [r.annual[y].eemt_mj_m2_yr for y in ys]
    lo, hi = min(vals), max(vals)
    span = hi - lo if hi != lo else 1.0
    out = []
    for y, v in zip(ys, vals, strict=True):
        pos = int((v - lo) / span * width)
        mark = f" {_PHASE_LABEL[r.phases[y]]}" if r.phases else ""
        if r.phases and r.phases[y] == "neutral":
            mark = ""
        out.append(f"  {y} |{' ' * pos + '*':<{width + 1}}| {v:>7.2f}{mark}")
    out.append(f"  scale: {lo:.2f} (left) to {hi:.2f} (right) MJ m-2 yr-1")
    return out


def render_report(r: MultiyearReport) -> str:
    """The plain-text report. Deterministic for given inputs (no timestamp)."""
    _, name = PRODUCTS[r.product]
    ys = sorted(r.annual)
    vals = {y: r.annual[y].eemt_mj_m2_yr for y in ys}
    w = 78
    L: list[str] = []
    title = f"{name} multi-year summary report"
    if r.site:
        title += f" - {r.site}"
    L += [title, "=" * w, ""]
    L.append(f"Input directory: {r.input_dir}")
    cols = sorted(
        {
            SCHEMAS[rec.schema].eemt.format(p=PRODUCTS[r.product][0])
            for rec in r.loaded.records.values()
        }
    )
    L.append(f"Product: {name} (column {' / '.join(cols) or '-'} of each CSV)")
    L.append(
        f"Years requested: {r.years_requested[0]}-{r.years_requested[1]}; "
        f"used: {len(ys)}" + (f" ({ys[0]}-{ys[-1]})" if ys else "")
    )
    if r.loaded.missing:
        L.append(f"Missing (no CSV): {', '.join(map(str, r.loaded.missing))}")
    for y, why in sorted(r.loaded.incomplete.items()):
        L.append(f"Incomplete, not used: {y}: {why}")
    L.append(f"Input CSVs sha256 (names and contents): {r.input_digest}")
    groups = provenance_groups(r.loaded.records)
    L.append("Input schema and provenance:")
    for k, gy in groups.items():
        L.append(f"  {_describe_group(k, gy)}")
    if len(groups) > 1:
        L.append(
            f"WARNING: years of {len(groups)} different provenances are combined "
            "(allow_mixed); their differences may come from the code, not the climate."
        )
    if r.product == "topo":
        varying = varying_topo_domain(r.loaded.records)
        unknown = sorted(y for y in ys if r.loaded.records[y].topo_cells is None)
        L.append(
            "EEMT_TOPO domain: each monthly mean is over the cells finite that month "
            "(Penman PET < 0 leaves NaN cells); the annual value sums the 12 means."
        )
        for y, (lo, hi) in varying.items():
            L.append(
                f"WARNING: {y}: the monthly EEMT_TOPO means cover {lo} to {hi} cells; "
                "its annual value is not the annual EEMT_TOPO of a fixed set of cells"
            )
        if unknown:
            L.append(
                "  cells per month not recorded (no eemt_topo_valid_cells): "
                + ", ".join(map(str, unknown))
            )
    L.append(f"ENSO classification: {r.enso_source}")
    L.append("")
    L.append("Conventions: annual EEMT = sum of the 12 monthly values (MJ m-2 yr-1);")
    L.append("  sd = sample standard deviation (ddof = 1); Tmean = day-weighted mean")
    L.append("  of the monthly means (Daymet calendar); Welch test with Student t and")
    L.append("  Welch-Satterthwaite df; trend p from the t test of the OLS slope.")
    L.append("")

    # Table 1
    L.append(f"TABLE 1: ANNUAL {name} SUMMARY STATISTICS (MJ m-2 yr-1)")
    L.append("-" * w)
    L.append(
        f"  {'Group':<16} {'N':>3} {'Mean':>8} {'Median':>8} {'SD':>8} "
        f"{'Min':>8} {'Max':>8} {'IQR':>8}"
    )
    group_means: list[tuple[str, float]] = []
    for label, gy in _groups(r):
        if not gy:
            L.append(f"  {label:<16} {0:>3}  (no years)")
            continue
        s = stats.describe([vals[y] for y in gy])
        group_means.append((label, s.mean))
        L.append(
            f"  {label:<16} {s.n:>3} "
            + " ".join(
                _fmt(v, ".2f", 8) for v in (s.mean, s.median, s.sd, s.min, s.max, s.iqr)
            )
        )

    # Table 2
    if r.phases:
        g = dict(_groups(r))
        L += ["", "", "TABLE 2: WELCH TWO-SAMPLE t TEST, ENSO PHASES", "-" * w]
        L.append(
            f"  {'Comparison':<28} {'n1':>3} {'n2':>3} {'t':>8} {'df':>7} "
            f"{'p':>8} {'Signif':>7}"
        )
        for a, b in (
            ("El Nino", "Neutral"),
            ("La Nina", "Neutral"),
            ("El Nino", "La Nina"),
            ("Strong El Nino", "Neutral"),
            ("Strong La Nina", "Neutral"),
        ):
            v1 = [vals[y] for y in g[a]]
            v2 = [vals[y] for y in g[b]]
            label = f"{a} vs {b}"
            if len(v1) < 2 or len(v2) < 2:
                L.append(f"  {label:<28} {len(v1):>3} {len(v2):>3}  (needs n >= 2)")
                continue
            res = stats.welch_test(np.asarray(v1), np.asarray(v2))
            t, df, p = float(res.t), float(res.df), float(res.p)
            L.append(
                f"  {label:<28} {len(v1):>3} {len(v2):>3} {_fmt(t, '.3f', 8)} "
                f"{_fmt(df, '.1f', 7)} {_fmt(p, '.4f', 8)} {_signif(p):>7}"
            )
        L.append("  Significance: *** p<0.001, ** p<0.01, * p<0.05, ns not significant")

    # Table 3
    L += ["", "", f"TABLE 3: YEAR-BY-YEAR ANNUAL {name}", "-" * w]
    hdr = f"  {'Year':>5} {'EEMT':>9} {'Peak mon':>9} {'Tmean':>7}"
    if r.product == "trad":
        hdr += f" {'NPP pk':>8}"
    hdr += f" {'ENSO':>15} {'Rank':>5}"
    L.append(hdr)
    L.append(
        f"  {'':>5} {'MJ/m2/yr':>9} {'MJ/m2':>9} {'degC':>7}"
        + (f" {'(col.)':>8}" if r.product == "trad" else "")
    )
    rank = {y: i + 1 for i, y in enumerate(sorted(ys, key=lambda y: -vals[y]))}
    for y in ys:
        a = r.annual[y]
        line = (
            f"  {y:>5} {a.eemt_mj_m2_yr:>9.2f} {a.eemt_peak_month_mj_m2:>9.2f} "
            f"{a.tmean_weighted_degc:>7.2f}"
        )
        if r.product == "trad":
            line += f" {_fmt(a.npp_peak, '.1f', 8)}"
        phase = _PHASE_LABEL[r.phases[y]] if r.phases else "-"
        line += f" {phase:>15} {rank[y]:>5}"
        L.append(line)
    if r.product == "trad":
        used = sorted({rec.schema for rec in r.loaded.records.values()})
        what = "; ".join(f"{SCHEMAS[k].npp} ({SCHEMAS[k].npp_unit})" for k in used)
        L.append(f"  NPP pk: largest monthly value of the CSV column {what}.")

    # Table 4
    L += ["", "", f"TABLE 4: DECADAL {name} (MJ m-2 yr-1)", "-" * w]
    L.append(f"  {'Decade':<11} {'N':>3} {'Mean':>8} {'SD':>8} {'Change':>9}")
    prev: float | None = None
    if ys:
        for d0 in range(ys[0] // 10 * 10, ys[-1] + 1, 10):
            dys = [y for y in ys if d0 <= y <= d0 + 9]
            if not dys:
                continue
            s = stats.describe([vals[y] for y in dys])
            change = "-" if prev is None else f"{s.mean - prev:+.2f}"
            L.append(
                f"  {dys[0]}-{dys[-1]:<6} {s.n:>3} {s.mean:>8.2f} "
                f"{_fmt(s.sd, '.2f', 8)} {change:>9}"
            )
            prev = s.mean

    # Chart 1
    L += ["", "", f"CHART 1: ANNUAL {name} (MJ m-2 yr-1)", "=" * w]
    L += _time_series(r)

    # Chart 2
    L += [
        "",
        "",
        f"CHART 2: MONTHLY {name} CLIMATOLOGY (mean +/- sd over years, MJ m-2 month-1)",
        "=" * w,
    ]
    monthly = np.array([r.loaded.records[y].eemt_mj_m2 for y in ys], dtype=np.float64)
    means = monthly.mean(axis=0)
    top = max(float(means.max()), 0.01)
    for i, mon in enumerate(MONTHS):
        s = stats.describe(monthly[:, i])
        bar = "#" * int(max(s.mean, 0.0) / top * 40)
        L.append(f"  {mon:>3} | {bar:<40} {s.mean:>7.2f} +/- {_fmt(s.sd, '.2f', 5)}")

    # Chart 3
    L += ["", "", f"CHART 3: MEAN ANNUAL {name} BY GROUP (MJ m-2 yr-1)", "=" * w]
    big = max((abs(m) for _, m in group_means), default=1.0) or 1.0
    for label, m in group_means:
        L.append(f"  {label:>16} | {'#' * int(abs(m) / big * 40):<40} {m:>8.2f}")

    # Top / bottom
    order = sorted(ys, key=lambda y: -vals[y])
    for title, sel in (
        ("TOP 5 HIGHEST", order[:5]),
        ("TOP 5 LOWEST", list(reversed(order[-5:]))),
    ):
        L += ["", f"{title} {name} YEARS", "-" * 40]
        for i, y in enumerate(sel, 1):
            ph = f" ({_PHASE_LABEL[r.phases[y]]})" if r.phases else ""
            L.append(f"  {i}. {y}: {vals[y]:.2f} MJ m-2 yr-1{ph}")

    # Trend
    L += ["", "", "LINEAR TREND (least squares)", "-" * 40]
    if len(ys) >= 3:
        x = np.asarray(ys, dtype=np.float64)
        v = np.asarray([vals[y] for y in ys], dtype=np.float64)
        slope = float(stats.ols_slope(x, v))
        rr = float(stats.pearson_r(x, v))
        p = float(stats.slope_p_value(x, v))
        total = float(stats.ols_total_change(x, v))
        L.append(f"  Slope: {slope:.4f} MJ m-2 yr-1 per year")
        L.append(f"  r: {rr:.3f}   R^2: {rr * rr:.3f}")
        L.append(f"  p (t test of the slope, n - 2 df): {p:.4f}")
        L.append(f"  Total change {ys[0]}-{ys[-1]}: {total:+.2f} MJ m-2 yr-1")
    else:
        L.append("  (needs at least 3 years)")
    return "\n".join(L) + "\n"


#: Annual-CSV column of the largest monthly NPP, by the schema of the year's input:
#: the unit is in the name (SDR-040 A). Canonical records hold the monthly amount
#: (g m-2 month-1); the legacy CSVs recorded no unit.
NPP_PEAK_COLUMNS = {
    "canonical": "npp_trad_peak_month_g_m2",
    "legacy": "npp_trad_peak_legacy_unit_not_recorded",
}


def render_annual_csv(r: MultiyearReport) -> str:
    """The annual CSV: units in the column names, two decimals (SDR-040 A).

    Each row names the schema of the year's input CSV (``schema``). The largest
    monthly NPP goes into the column of that schema (:data:`NPP_PEAK_COLUMNS`), so a
    run with ``--allow-mixed`` never writes canonical monthly amounts and legacy
    values of unrecorded unit into one column."""
    prefix, _ = PRODUCTS[r.product]
    records = r.loaded.records
    cols = [
        "year",
        "schema",
        f"{prefix}_annual_mj_m2_yr",
        f"{prefix}_peak_month_mj_m2",
        "tmean_weighted_degc",
    ]
    npp_schemas: list[str] = []
    if r.product == "trad":
        present = {records[y].schema for y in r.annual}
        npp_schemas = [s for s in NPP_PEAK_COLUMNS if s in present]
        cols += [NPP_PEAK_COLUMNS[s] for s in npp_schemas]
    cols += ["enso_phase"] + [f"{prefix}_{m}_mj_m2" for m in MONTHS]
    lines = [",".join(cols)]
    for y in sorted(r.annual):
        a = r.annual[y]
        schema = records[y].schema
        row = [
            str(y),
            schema,
            f"{a.eemt_mj_m2_yr:.2f}",
            f"{a.eemt_peak_month_mj_m2:.2f}",
            f"{a.tmean_weighted_degc:.2f}",
        ]
        for s in npp_schemas:
            row.append(
                f"{a.npp_peak:.2f}" if s == schema and a.npp_peak is not None else ""
            )
        row.append(r.phases.get(y, ""))
        row += [f"{v:.2f}" for v in r.loaded.records[y].eemt_mj_m2]
        lines.append(",".join(row))
    return "\n".join(lines) + "\n"


def write_text_atomic(path: Path, text: str) -> None:
    """Write ``text`` to ``path`` through a temporary file in the same directory, so a
    failure never leaves a half-written file."""
    path.parent.mkdir(parents=True, exist_ok=True)
    fd, tmp = tempfile.mkstemp(prefix=f".{path.name}.", dir=path.parent)
    try:
        with os.fdopen(fd, "w", newline="") as f:
            f.write(text)
        os.replace(tmp, path)
    except BaseException:
        Path(tmp).unlink(missing_ok=True)
        raise
