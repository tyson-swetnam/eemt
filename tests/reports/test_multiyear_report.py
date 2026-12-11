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


@pytest.fixture
def tree(tmp_path: Path) -> Path:
    base = tmp_path / "in"
    for y, a in ANNUAL.items():
        _write_year(base, y, a)
    return base


def _t_two_sided_nu4(t: float) -> float:
    """Student t, 4 df, two-sided tail: 1 - x (1 + (1 - x^2)/2), x = t/sqrt(4 + t^2)."""
    x = abs(t) / math.sqrt(4.0 + t * t)
    return 1.0 - x * (1.0 + (1.0 - x * x) / 2.0)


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
