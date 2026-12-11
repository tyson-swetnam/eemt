# SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
# SPDX-License-Identifier: BSD-3-Clause
"""scripts/eemt_multiyear_report.py and eemt_workflow.report on fixed synthetic inputs.

Every expectation is computed by hand in this file from the definitions (closed forms,
written out), not taken from the code under test. The fixture covers 1980-1991; with
the legacy ENSO lists the groups are:

    El Nino   1983 (strong), 1987, 1988   annual EEMT 60, 70, 80
    La Nina   1984, 1985, 1989 (strong)   annual EEMT 40, 50, 30
    Neutral   1980, 1981, 1982, 1986, 1990, 1991   60, 50, 70, 40, 60, 50

Monthly EEMT is c * w with w = (0, 0, 1, 2, 3, 4, 4, 3, 2, 1, 0, 0) (sum 20), so the
annual value is exactly 20 c. Monthly temperature is 10 degC in February, -10 degC in
December and 0 otherwise, so the day-weighted annual mean is (28*10 - 31*10)/365 in a
non-leap year and (29*10 - 30*10)/365 on the Daymet leap calendar (unweighted: 0).
"""

from __future__ import annotations

import csv
import importlib.util
import json
import math
from pathlib import Path

import pytest

from eemt_workflow import report as R

ROOT = Path(__file__).resolve().parents[2]
W = (0, 0, 1, 2, 3, 4, 4, 3, 2, 1, 0, 0)
ANNUAL = {
    1980: 60.0, 1981: 50.0, 1982: 70.0, 1983: 60.0, 1984: 40.0, 1985: 50.0,
    1986: 40.0, 1987: 70.0, 1988: 80.0, 1989: 30.0, 1990: 60.0, 1991: 50.0,
}  # fmt: skip
TMEAN = (0.0, 10.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, -10.0)
HEADER = [
    "month", "tmean_loc", "tmean_topo",
    "eemt_trad_min", "eemt_trad_max", "eemt_trad_mean", "eemt_trad_std",
    "eemt_topo_min", "eemt_topo_max", "eemt_topo_mean", "eemt_topo_std",
    "npp_trad_mean", "e_ppt_trad_mean", "e_bio_trad_mean",
]  # fmt: skip


def _write_year(
    base: Path, year: int, annual: float, *, rows: int = 12, topo_scale: float = 0.5
) -> Path:
    c = annual / 20.0
    d = base / str(year)
    d.mkdir(parents=True, exist_ok=True)
    p = d / "monthly_stats.csv"
    with open(p, "w", newline="") as f:
        w = csv.writer(f)
        w.writerow(HEADER)
        for i in range(rows):
            m = i % 12
            e = c * W[m]
            t = TMEAN[m]
            w.writerow(
                [R.MONTHS[m], f"{t:.2f}", f"{t:.2f}", "0", "0", f"{e:.2f}", "0",
                 "0", "0", f"{e * topo_scale:.2f}", "0", f"{100.0 + m:.1f}", "0", "0"]
            )  # fmt: skip
    return p


#: Header of the drivers' canonical per-year CSV (eemt_workflow.drivers.run_year,
#: drivers lane; SDR-040 A), copied from the writer.
CANON_HEADER = [
    "month", "t_mean_loc_degC", "t_mean_topo_degC",
    "eemt_trad_min_MJ_m2", "eemt_trad_max_MJ_m2", "eemt_trad_mean_MJ_m2",
    "eemt_trad_std_MJ_m2",
    "eemt_topo_min_MJ_m2", "eemt_topo_max_MJ_m2", "eemt_topo_mean_MJ_m2",
    "eemt_topo_std_MJ_m2",
    "npp_trad_mean_g_m2", "e_ppt_trad_mean_MJ_m2", "e_bio_trad_mean_MJ_m2",
    "e_ppt_topo_mean_MJ_m2", "e_bio_topo_mean_MJ_m2", "ppt_mean_mm",
    "pet_hamon_mean_mm", "pet_penman_mean_mm", "eemt_topo_valid_cells",
]  # fmt: skip


def _provenance(year: int, *, status: str = "complete", **over: object) -> dict:
    """A provenance record of the drivers' form (schema eemt-run-provenance/1)."""
    rec = {
        "schema": "eemt-run-provenance/1",
        "eemt_workflow": "3.0.0",
        "git_sha": "",
        "formulas": "canonical",
        "mode": "daily",
        "year": year,
        "products": ["EEMT_Trad", "EEMT_Topo"],
        "params": {"linke": 1.9, "albedo": 0.2},
        "inputs": {
            "dem": "d" * 64,
            "twi": "t" * 64,
            "daymet": {"tmin": f"{year:064d}"},
            "solar": {"files_sha256": f"{year + 1:064d}"},
        },
        "status": status,
    }
    rec.update(over)
    return rec


def _write_year_canonical(
    base: Path,
    year: int,
    annual: float,
    *,
    layout: str = "year_dir",
    prov: dict | None = None,
    topo_scale: float = 0.5,
) -> Path:
    """The same monthly values as :func:`_write_year`, in the drivers' canonical CSV
    (``layout``: ``year_dir`` = <base>/<year>/monthly_stats_<year>.csv as
    run_all_years.sh writes it, ``flat`` = <base>/monthly_stats_<year>.csv,
    ``yearly_stats`` = only the copy <base>/yearly_stats/stats_<year>.csv, with the
    provenance record in <base>/<year>/). ``prov`` None writes the default record;
    pass ``{}`` to write none."""
    c = annual / 20.0
    if layout == "year_dir":
        p = base / str(year) / f"monthly_stats_{year}.csv"
    elif layout == "flat":
        p = base / f"monthly_stats_{year}.csv"
    else:
        p = base / "yearly_stats" / f"stats_{year}.csv"
    p.parent.mkdir(parents=True, exist_ok=True)
    with open(p, "w", newline="") as f:
        w = csv.writer(f)
        w.writerow(CANON_HEADER)
        for m in range(12):
            e, t = c * W[m], TMEAN[m]
            w.writerow(
                [R.MONTHS[m], f"{t:.4f}", f"{t:.4f}", "0", "0", f"{e:.4f}", "0",
                 "0", "0", f"{e * topo_scale:.4f}", "0", f"{100.0 + m:.4f}"]
                + ["0"] * 7 + ["49"]
            )  # fmt: skip
    rec = _provenance(year) if prov is None else prov
    if rec:
        pdir = base / str(year) if layout != "flat" else base
        pdir.mkdir(parents=True, exist_ok=True)
        (pdir / f"eemt_provenance_{year}.json").write_text(json.dumps(rec))
    return p


@pytest.fixture
def canon_tree(tmp_path: Path) -> Path:
    base = tmp_path / "canon"
    for y, a in ANNUAL.items():
        _write_year_canonical(base, y, a)
    return base


@pytest.fixture
def tree(tmp_path: Path) -> Path:
    base = tmp_path / "in"
    for y, a in ANNUAL.items():
        _write_year(base, y, a)
    return base


def _t_two_sided_even(t: float, nu: int) -> float:
    """Two-sided tail of Student's t for even ``nu``, in closed form (Abramowitz and
    Stegun 26.7.3): p = 1 - x (1 + c/2 + 1*3 c^2/(2*4) + ... + 1*3*...*(nu-3)
    c^(nu/2-1)/(2*4*...*(nu-2))), x = t / sqrt(nu + t^2), c = 1 - x^2.
    For nu = 4 this is 1 - x (1 + c/2)."""
    assert nu >= 2 and nu % 2 == 0
    x = abs(t) / math.sqrt(nu + t * t)
    c = 1.0 - x * x
    term, total = 1.0, 1.0
    for k in range(1, nu // 2):
        term *= c * (2 * k - 1) / (2 * k)
        total += term
    return 1.0 - x * total


def _t_two_sided_nu4(t: float) -> float:
    return _t_two_sided_even(t, 4)


def _load_script():
    spec = importlib.util.spec_from_file_location(
        "eemt_multiyear_report", ROOT / "scripts" / "eemt_multiyear_report.py"
    )
    assert spec and spec.loader
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


# ---------------------------------------------------------------- annual values


def test_annual_sum_and_day_weighted_tmean(tree: Path) -> None:
    """F-B-037 / F-C-211 (SDR-039 A): Tmean is day-weighted on the Daymet calendar."""
    r = R.multiyear_report(tree, start_year=1980, end_year=1991)
    assert sorted(r.annual) == sorted(ANNUAL)
    for y, a in ANNUAL.items():
        assert r.annual[y].eemt_mj_m2_yr == a  # exact: multiples of 0.5 summed
        assert r.annual[y].eemt_peak_month_mj_m2 == a / 20.0 * 4
    nonleap = (28 * 10.0 - 31 * 10.0) / 365.0  # -0.08219...
    daymet_leap = (29 * 10.0 - 30 * 10.0) / 365.0  # -0.02739...
    assert r.annual[1985].tmean_weighted_degc == pytest.approx(nonleap, abs=1e-14)
    assert r.annual[1984].tmean_weighted_degc == pytest.approx(daymet_leap, abs=1e-14)
    # The legacy unweighted mean of the twelve monthly means would be 0.0.
    assert r.annual[1985].tmean_weighted_degc != 0.0


# ---------------------------------------------------------------- group statistics


def test_group_sd_is_sample_sd(tree: Path) -> None:
    """F-C-211 (SDR-063 A): El Nino 60, 70, 80 -> mean 70, sample sd 10 (pop. 8.165)."""
    text = R.render_report(R.multiyear_report(tree, start_year=1980, end_year=1991))
    line = next(ln for ln in text.splitlines() if ln.strip().startswith("El Nino "))
    fields = line.split()
    # Group label is two words: El Nino, N, Mean, Median, SD, Min, Max, IQR
    assert fields[2:9] == ["3", "70.00", "70.00", "10.00", "60.00", "80.00", "10.00"]
    neutral = next(ln for ln in text.splitlines() if ln.strip().startswith("Neutral"))
    # 60, 50, 70, 40, 60, 50: mean 55, SS 550, s^2 = 110 -> s = 10.488
    assert neutral.split()[4] == f"{math.sqrt(110.0):.2f}"


def test_welch_p_from_student_t(tree: Path) -> None:
    """F-C-207 (SDR-062 A): El Nino (60, 70, 80) vs La Nina (40, 50, 30).

    Means 70 and 40, sample variances 100 and 100, n = 3 and 3:
    t = 30 / sqrt(100/3 + 100/3) = 3.674; Welch df = (200/3)^2 / (2 (100/3)^2 / 2) = 4;
    p = 0.02131 (Student t, 4 df). The legacy normal formula gave erfc(t/sqrt 2) =
    0.00024 and printed '***'.
    """
    text = R.render_report(R.multiyear_report(tree, start_year=1980, end_year=1991))
    line = next(ln for ln in text.splitlines() if "El Nino vs La Nina" in ln)
    f = line.split()
    t = 30.0 / math.sqrt(200.0 / 3.0)
    p = _t_two_sided_nu4(t)
    assert f[5:10] == ["3", "3", f"{t:.3f}", "4.0", f"{p:.4f}"]
    assert f[-1] == "*"
    assert math.erfc(t / math.sqrt(2.0)) < 0.001  # what the legacy test printed (***)


def test_strong_groups_of_one_year_are_not_tested(tree: Path) -> None:
    text = R.render_report(R.multiyear_report(tree, start_year=1980, end_year=1991))
    line = next(ln for ln in text.splitlines() if "Strong El Nino vs Neutral" in ln)
    assert "needs n >= 2" in line


def test_trend_uses_slope_t_test(tree: Path) -> None:
    """SDR-062 A: the trend p is the t test of the OLS slope with n - 2 df."""
    r = R.multiyear_report(tree, start_year=1980, end_year=1991)
    text = R.render_report(r)
    xs = sorted(ANNUAL)
    ys = [ANNUAL[x] for x in xs]
    n = len(xs)
    mx, my = sum(xs) / n, sum(ys) / n
    sxx = sum((x - mx) ** 2 for x in xs)
    sxy = sum((x - mx) * (y - my) for x, y in zip(xs, ys, strict=True))
    syy = sum((y - my) ** 2 for y in ys)
    slope = sxy / sxx
    rr = sxy / math.sqrt(sxx * syy)
    assert f"Slope: {slope:.4f} MJ m-2 yr-1 per year" in text
    assert f"r: {rr:.3f}" in text
    assert f"Total change 1980-1991: {slope * 11:+.2f}" in text
    # p of the slope: t = r sqrt((n - 2) / (1 - r^2)), Student t with n - 2 = 10 df,
    # from the closed form above (independent of eemt_workflow.stats).
    t = rr * math.sqrt((n - 2) / (1.0 - rr * rr))
    p = _t_two_sided_even(t, n - 2)
    assert f"p (t test of the slope, n - 2 df): {p:.4f}" in text
    # The closed form itself, against a tabulated value: t(0.975, 10) = 2.228.
    assert _t_two_sided_even(2.228, 10) == pytest.approx(0.05, abs=1e-4)


# ---------------------------------------------------------------- incomplete inputs


def test_nan_month_excludes_the_year_and_report_completes(tree: Path) -> None:
    """F-C-208: a 'nan' no longer makes every statistic nan or aborts the report."""
    p = tree / "1990" / "monthly_stats.csv"
    jul = "jul,0.00,0.00,0,0,"
    p.write_text(p.read_text().replace(jul + "12.00", jul + "nan"))
    r = R.multiyear_report(tree, start_year=1980, end_year=1991)
    assert 1990 not in r.annual
    assert "eemt_trad_mean of jul is nan" in r.loaded.incomplete[1990]
    text = R.render_report(r)
    tables = [ln for ln in text.splitlines() if not ln.startswith(("Input", "Incompl"))]
    assert not any(" nan" in ln for ln in tables)
    assert "Incomplete, not used: 1990" in text


@pytest.mark.parametrize("rows", [1, 11, 13, 24])
def test_wrong_row_count_is_reported(tmp_path: Path, rows: int) -> None:
    """F-C-210 / F-B-023 (SDR-063 A): exactly 12 rows; others listed, not dropped."""
    base = tmp_path / "in"
    _write_year(base, 2001, 50.0, rows=rows)
    loaded = R.load_years(base, [2001, 2002])
    assert loaded.records == {}
    assert loaded.missing == [2002]
    assert f"{rows} monthly rows, expected 12" in loaded.incomplete[2001]


def test_month_order_is_checked(tmp_path: Path) -> None:
    p = _write_year(tmp_path, 2001, 50.0)
    lines = p.read_text().splitlines()
    lines[1], lines[2] = lines[2], lines[1]  # feb before jan
    p.write_text("\n".join(lines) + "\n")
    with pytest.raises(R.IncompleteYear, match="expected 'jan'"):
        R.read_monthly_csv(p, 2001)


# ---------------------------------------------------------------- labels and header


def test_header_is_derived_from_the_data(tree: Path) -> None:
    """F-C-209: no fixed site, DEM, grid size or elevation literals in the header."""
    text = R.render_report(R.multiyear_report(tree, start_year=1980, end_year=1991))
    for literal in ("gordongulch_dem", "434x296", "2377-2792", "Gordon Gulch"):
        assert literal not in text
    assert f"Input directory: {tree}" in text
    assert "used: 12 (1980-1991)" in text
    titled = R.render_report(
        R.multiyear_report(tree, start_year=1980, end_year=1991, site="Test Site")
    )
    assert titled.splitlines()[0] == "EEMT_TRAD multi-year summary report - Test Site"


def test_topo_product_is_labelled_and_read(tree: Path) -> None:
    """F-C-223: the product is named; EEMT_TOPO can be summarised."""
    r = R.multiyear_report(tree, start_year=1980, end_year=1991, product="topo")
    assert r.annual[1983].eemt_mj_m2_yr == 30.0  # topo column = 0.5 x trad
    text = R.render_report(r)
    assert "TABLE 1: ANNUAL EEMT_TOPO SUMMARY STATISTICS" in text
    assert "EEMT_TRAD" not in text
    trad = R.render_report(R.multiyear_report(tree, start_year=1980, end_year=1991))
    assert "TABLE 1: ANNUAL EEMT_TRAD SUMMARY STATISTICS" in trad


def test_csv_units_and_two_decimals(tree: Path) -> None:
    """SDR-040 A: units in the column names, at least two decimals."""
    r = R.multiyear_report(tree, start_year=1980, end_year=1991)
    rows = list(csv.DictReader(R.render_annual_csv(r).splitlines()))
    assert rows[0]["year"] == "1980"
    assert rows[0]["eemt_trad_annual_mj_m2_yr"] == "60.00"
    assert rows[5]["tmean_weighted_degc"] == f"{-30.0 / 365.0:.2f}"  # 1985
    assert rows[3]["enso_phase"] == "strong_el_nino"  # 1983
    assert rows[3]["eemt_trad_jun_mj_m2"] == "12.00"


# ---------------------------------------------------------------- ENSO


def test_legacy_lists_are_the_default(tree: Path) -> None:
    r = R.multiyear_report(tree, start_year=1980, end_year=1991)
    assert r.phases[1980] == "neutral"  # legacy list omits 1980 (DJF ONI 0.62)
    assert r.phases[1983] == "strong_el_nino"
    assert r.phases[1989] == "strong_la_nina"


def test_oni_rule() -> None:
    """F-C-206 (opt-in until decided): the rule the legacy comment states."""
    oni = {1: 0.5, 2: 0.49, 3: 1.5, 4: -0.5, 5: -1.49, 6: -1.5, 7: 0.0}
    got = R.classify_enso_oni(oni, oni)
    assert got == {
        1: "el_nino", 2: "neutral", 3: "strong_el_nino", 4: "la_nina",
        5: "la_nina", 6: "strong_la_nina", 7: "neutral",
    }  # fmt: skip
    bundled = R.classify_enso_oni(range(1980, 2025), R.ONI_DJF_NOAA_CPC)
    legacy = R.classify_enso_legacy(range(1980, 2025))
    differ = sorted(y for y in bundled if bundled[y] != legacy[y])
    # The six years of F-C-206: 1980, 2020 missing from El Nino; 1992, 2024 missing
    # from strong El Nino; 2000, 2011 wrongly strong La Nina.
    assert differ == [1980, 1992, 2000, 2011, 2020, 2024]
    with pytest.raises(KeyError):
        R.classify_enso_oni([1979], R.ONI_DJF_NOAA_CPC)


def test_read_oni_table_formats(tmp_path: Path) -> None:
    noaa = tmp_path / "oni.ascii.txt"
    noaa.write_text(
        " SEAS  YR   TOTAL   ANOM\n  DJF 1980  27.09   0.62\n  JFM 1980  26.99   0.48\n"
    )
    assert R.read_oni_table(noaa) == {1980: 0.62}
    two = tmp_path / "oni.csv"
    two.write_text("year,oni_djf\n1980,0.62\n1981,-0.27\n")
    assert R.read_oni_table(two) == {1980: 0.62, 1981: -0.27}


# ---------------------------------------------------------------- CLI


def test_cli_writes_both_files(tree: Path, tmp_path: Path) -> None:
    """F-C-216: explicit input and output directories, no hard-coded paths."""
    out = tmp_path / "out"
    mod = _load_script()
    rc = mod.main(
        ["--input-dir", str(tree), "--output-dir", str(out),
         "--start-year", "1980", "--end-year", "1991"]
    )  # fmt: skip
    assert rc == 0
    assert (out / "multiyear_summary_report.txt").read_text().startswith("EEMT_TRAD")
    assert (out / "multiyear_annual_stats.csv").read_text().startswith("year,")
    assert sorted(p.name for p in out.iterdir()) == [
        "multiyear_annual_stats.csv",
        "multiyear_summary_report.txt",
    ]


def test_cli_too_few_years_writes_nothing(tree: Path, tmp_path: Path) -> None:
    out = tmp_path / "out"
    mod = _load_script()
    rc = mod.main(
        ["--input-dir", str(tree), "--output-dir", str(out),
         "--start-year", "1980", "--end-year", "1981", "--min-years", "5"]
    )  # fmt: skip
    assert rc == 1
    assert not out.exists()


def test_cli_oni_table_and_bad_year(tree: Path, tmp_path: Path) -> None:
    oni = tmp_path / "oni.csv"
    oni.write_text("year,oni_djf\n" + "".join(f"{y},0.0\n" for y in range(1980, 1991)))
    mod = _load_script()
    rc = mod.main(
        ["--input-dir", str(tree), "--output-dir", str(tmp_path / "o"),
         "--start-year", "1980", "--end-year", "1991", "--oni-table", str(oni)]
    )  # fmt: skip
    assert rc == 2  # 1991 has no ONI value


# -------------------------------------------------------------- schemas and provenance


def test_canonical_schema_gives_the_same_values(canon_tree: Path, tree: Path) -> None:
    """The drivers' SDR-040 CSVs (units in the column names) are read: the same
    monthly values give the same annual values as the legacy columns."""
    c = R.multiyear_report(canon_tree, start_year=1980, end_year=1991)
    legacy = R.multiyear_report(tree, start_year=1980, end_year=1991)
    assert sorted(c.annual) == sorted(ANNUAL)
    assert c.loaded.incomplete == {} and c.loaded.missing == []
    for y in ANNUAL:
        assert c.annual[y] == legacy.annual[y]
        rec = c.loaded.records[y]
        assert rec.schema == "canonical" and rec.npp_unit == "g m-2 month-1"
        assert rec.provenance_path == canon_tree / str(y) / f"eemt_provenance_{y}.json"
    text = R.render_report(c)
    assert "column eemt_trad_mean_MJ_m2 of each CSV" in text
    assert (
        "  canonical schema, provenance eemt-run-provenance/1: eemt_workflow 3.0.0, "
        "git not recorded, formulas canonical, mode daily" in text
    )
    assert ": 1980-1991 (12 years)" in text and "LEGACY" not in text
    assert "g m-2 month-1" in text
    topo = R.multiyear_report(
        canon_tree, start_year=1980, end_year=1991, product="topo"
    )
    assert topo.annual[1983].eemt_mj_m2_yr == 30.0


def test_legacy_schema_is_labelled(tree: Path) -> None:
    text = R.render_report(R.multiyear_report(tree, start_year=1980, end_year=1991))
    assert "  legacy schema: LEGACY pre-2026 code (r.sun step = 15 h" in text
    assert "column eemt_trad_mean of each CSV" in text


@pytest.mark.parametrize("layout", ["flat", "yearly_stats"])
def test_canonical_layouts(tmp_path: Path, layout: str) -> None:
    """One year CLI output directory, and run_all_years.sh's yearly_stats copy whose
    provenance record stays in <input>/<year>/."""
    base = tmp_path / "in"
    _write_year_canonical(base, 2001, 50.0, layout=layout)
    loaded = R.load_years(base, [2001])
    rec = loaded.records[2001]
    assert rec.schema == "canonical" and math.fsum(rec.eemt_mj_m2) == 50.0
    want = base / ("" if layout == "flat" else "2001") / "eemt_provenance_2001.json"
    assert rec.provenance_path == want


@pytest.mark.parametrize("status", ["running", "failed-checks"])
def test_run_that_did_not_complete_is_not_used(tmp_path: Path, status: str) -> None:
    base = tmp_path / "in"
    _write_year_canonical(base, 2001, 50.0, prov=_provenance(2001, status=status))
    loaded = R.load_years(base, [2001])
    assert loaded.records == {}
    assert f"run status is {status!r}" in loaded.incomplete[2001]


def test_mixed_schemas_are_refused(tmp_path: Path) -> None:
    """CONTRACT-W2: pre-fix (legacy) and post-fix (canonical) years are never combined
    silently; with allow_mixed both groups and a warning are printed."""
    base = tmp_path / "in"
    for y, a in ANNUAL.items():
        if y < 1986:
            _write_year(base, y, a)
        else:
            _write_year_canonical(base, y, a)
    with pytest.raises(R.MixedProvenance, match="2 different schemas"):
        R.multiyear_report(base, start_year=1980, end_year=1991)
    r = R.multiyear_report(base, start_year=1980, end_year=1991, allow_mixed=True)
    text = R.render_report(r)
    assert "  legacy schema: LEGACY" in text and ": 1980-1985 (6 years)" in text
    assert "  canonical schema, provenance" in text and ": 1986-1991 (6 years)" in text
    assert "WARNING: years of 2 different provenances are combined" in text
    assert "column eemt_trad_mean / eemt_trad_mean_MJ_m2 of each CSV" in text


@pytest.mark.parametrize(
    "change",
    [
        {"params": {"linke": 3.0, "albedo": 0.2}},
        {"formulas": "legacy"},
        {"git_sha": "abc123"},
        {"mode": "monthly"},
    ],
)
def test_mixed_run_configurations_are_refused(tmp_path: Path, change: dict) -> None:
    base = tmp_path / "in"
    for y, a in ANNUAL.items():
        prov = _provenance(y, **change) if y == 1990 else None
        _write_year_canonical(base, y, a, prov=prov)
    with pytest.raises(R.MixedProvenance):
        R.multiyear_report(base, start_year=1980, end_year=1991)
    # Inputs that change from year to year (Daymet, solar) do not split the groups:
    # the default records above differ in them and 1980-1989 + 1991 form one group.
    assert len(R.provenance_groups(R.load_years(base, ANNUAL).records)) == 2


def test_canonical_without_provenance_is_its_own_group(tmp_path: Path) -> None:
    base = tmp_path / "in"
    for y, a in ANNUAL.items():
        _write_year_canonical(base, y, a, prov={} if y == 1980 else None)
    with pytest.raises(R.MixedProvenance, match="no provenance record found"):
        R.multiyear_report(base, start_year=1980, end_year=1991)


def test_both_schemas_for_one_year_are_ambiguous(tmp_path: Path) -> None:
    base = tmp_path / "in"
    _write_year(base, 2001, 50.0)
    _write_year_canonical(base, 2001, 50.0)
    loaded = R.load_years(base, [2001])
    assert loaded.records == {}
    assert "both canonical and legacy CSVs for 2001" in loaded.incomplete[2001]


def test_unknown_schema_is_reported(tmp_path: Path) -> None:
    p = tmp_path / "2001" / "monthly_stats.csv"
    p.parent.mkdir()
    p.write_text("month,something\n" + "".join(f"{m},1\n" for m in R.MONTHS))
    loaded = R.load_years(tmp_path, [2001])
    assert "unknown CSV schema" in loaded.incomplete[2001]


def test_cli_mixed_exits_3_and_writes_nothing(tmp_path: Path) -> None:
    base = tmp_path / "in"
    for y, a in ANNUAL.items():
        (_write_year if y < 1986 else _write_year_canonical)(base, y, a)
    out = tmp_path / "out"
    mod = _load_script()
    args = ["--input-dir", str(base), "--output-dir", str(out),
            "--start-year", "1980", "--end-year", "1991"]  # fmt: skip
    assert mod.main(args) == 3
    assert not out.exists()
    assert mod.main([*args, "--allow-mixed"]) == 0
    assert "WARNING" in (out / "multiyear_summary_report.txt").read_text()


# ----------------------------------------------------- closing audit part 2 (F-C-581)


def test_annual_csv_npp_column_names_its_unit(tree: Path, canon_tree: Path) -> None:
    """F-C-581 (SDR-040 A: units in the column names): the NPP peak column is named
    after the unit of the input schema, and every row names its schema."""
    for base, schema, col in (
        (canon_tree, "canonical", "npp_trad_peak_month_g_m2"),
        (tree, "legacy", "npp_trad_peak_legacy_unit_not_recorded"),
    ):
        r = R.multiyear_report(base, start_year=1980, end_year=1991)
        text = R.render_annual_csv(r)
        header = text.splitlines()[0].split(",")
        assert "npp_trad_mean_peak" not in header
        assert header[:2] == ["year", "schema"]
        assert [c for c in header if c.startswith("npp")] == [col]
        rows = list(csv.DictReader(text.splitlines()))
        assert {row["schema"] for row in rows} == {schema}
        assert all(row[col] != "" for row in rows)
    canon = list(
        csv.DictReader(
            R.render_annual_csv(
                R.multiyear_report(canon_tree, start_year=1980, end_year=1991)
            ).splitlines()
        )
    )
    assert canon[0]["npp_trad_peak_month_g_m2"] == "111.00"  # max of 100 + m


def test_annual_csv_mixed_schemas_never_share_the_npp_column(tmp_path: Path) -> None:
    """F-C-581: with --allow-mixed, canonical monthly amounts and legacy values of
    unrecorded unit go into separate columns; each row fills only its own."""
    base = tmp_path / "in"
    for y, a in ANNUAL.items():
        (_write_year if y < 1986 else _write_year_canonical)(base, y, a)
    r = R.multiyear_report(base, start_year=1980, end_year=1991, allow_mixed=True)
    rows = list(csv.DictReader(R.render_annual_csv(r).splitlines()))
    legacy_col = "npp_trad_peak_legacy_unit_not_recorded"
    canon_col = "npp_trad_peak_month_g_m2"
    for row in rows:
        if int(row["year"]) < 1986:
            assert row["schema"] == "legacy"
            assert row[legacy_col] != "" and row[canon_col] == ""
        else:
            assert row["schema"] == "canonical"
            assert row[canon_col] != "" and row[legacy_col] == ""


def test_annual_csv_topo_has_no_npp_column(canon_tree: Path) -> None:
    r = R.multiyear_report(canon_tree, start_year=1980, end_year=1991, product="topo")
    header = R.render_annual_csv(r).splitlines()[0].split(",")
    assert not [c for c in header if c.startswith("npp")]
    assert header[1] == "schema"


# ----------------------------------------------------- closing audit part 2 (F-C-577)


def _set_topo_cells(path: Path, cells: list[int]) -> None:
    rows = list(csv.reader(path.read_text().splitlines()))
    i = rows[0].index("eemt_topo_valid_cells")
    for r, c in zip(rows[1:], cells, strict=True):
        r[i] = str(c)
    path.write_text("\n".join(",".join(r) for r in rows) + "\n")


def test_topo_report_flags_a_varying_cell_domain(tmp_path: Path) -> None:
    """F-C-577 (left open: the fixed-domain annual value needs an owner choice): the
    topo report reads eemt_topo_valid_cells and warns for each year whose monthly
    means cover different cells; the numbers do not change."""
    base = tmp_path / "in"
    for y, a in ANNUAL.items():
        p = _write_year_canonical(base, y, a)
        if y == 1984:
            _set_topo_cells(p, [2] * 6 + [1] + [2] * 5)
    r = R.multiyear_report(base, start_year=1980, end_year=1991, product="topo")
    assert R.varying_topo_domain(r.loaded.records) == {1984: (1, 2)}
    text = R.render_report(r)
    assert "WARNING: 1984: the monthly EEMT_TOPO means cover 1 to 2 cells" in text
    assert "WARNING: 1985" not in text
    assert r.annual[1984].eemt_mj_m2_yr == pytest.approx(20.0)  # unchanged: 40 * 0.5
    trad = R.render_report(R.multiyear_report(base, start_year=1980, end_year=1991))
    assert "EEMT_TOPO domain" not in trad


def test_topo_report_states_unrecorded_domain_for_legacy(tree: Path) -> None:
    r = R.multiyear_report(tree, start_year=1980, end_year=1991, product="topo")
    text = R.render_report(r)
    assert "cells per month not recorded" in text and "1980" in text
