-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTKernel.Time
/-!
# Legacy forms of the `time` family (test oracles only)

Each definition transcribes one legacy code or documentation site. Every `path:line` in this
file and in the `EEMTVerify.Time` docstrings refers to master commit `1bc6e9d` (the registry's
`[meta] legacy_base`), not to the branch that ships it: the SPDX-header commits shift lines by +4
or +5 depending on the file (e.g. `scripts/eemt_smoke_test.py:46` is `:51` and
`sol/sol/run-workflow:32` is `:36` on the stack).
`eqreg check` resolves the registry's copies of these citations against that commit. They exist so that divergence theorems and legacy reference
vectors (`equations/refvec/time_legacy.json`) can state exactly how the legacy behaviour differs
from the canonical kernel of the approved decision. The owner does not trust the legacy code
(INTERFACES.md, owner answers 2026-11-15): nothing here is a supported mode.
-/
namespace EEMT.Time.Legacy
variable {α : Type} [Elem α]

/-- sol/sol/run-workflow:32 (and eemt/eemt/run-workflow:25):
`MONTH_DAYS=[[1,31],[32,59],[60,90],[91,120],[121,150],[152,181],…,[335,365]]` (SDR-018). -/
def monthRangeSolN : Nat → Nat × Nat
  | 1 => (1, 31) | 2 => (32, 59) | 3 => (60, 90) | 4 => (91, 120) | 5 => (121, 150)
  | 6 => (152, 181) | 7 => (182, 212) | 8 => (213, 243) | 9 => (244, 273) | 10 => (274, 304)
  | 11 => (305, 334) | 12 => (335, 365) | _ => (0, 0)

/-- sol/sol/run-workflow:82-88: `for day in range(start_day, end_day+1)`. -/
def monthDayListSol (m : Nat) : List Nat :=
  List.range' (monthRangeSolN m).1 ((monthRangeSolN m).2 + 1 - (monthRangeSolN m).1)

/-- The legacy pair as carrier values. -/
def monthRangeSol (m : Nat) : α × α := (natE (monthRangeSolN m).1, natE (monthRangeSolN m).2)

/-- Monthly total over the legacy day list (eemt/eemt/rsum.sh `r.series method=sum` over the
days the Makeflow DAG produced). -/
def monthlySumSol (x : Nat → α) (m : Nat) : α := foldSum x (monthDayListSol m)

/-- Annual total of the twelve legacy monthly totals. -/
def annualSumSol (x : Nat → α) : α := foldSum (monthlySumSol x) (List.range' 1 12)

/-- scripts/eemt_smoke_test.py:748: `flat_sun_mean = monthly_flat_sun[month] / MONTH_DAYS[mi]`,
with the monthly sum taken from the legacy table (non-leap divisor). -/
def flatProxyMean (x : Nat → α) (m : Nat) : α := monthlySumSol x m / monthDaysNonLeap m

/-- scripts/eemt_smoke_test.py:717-719: `day_to_month.extend([mi] * nd)` over the non-leap
`MONTH_DAYS`, 0-based month index per 0-based day. -/
def dayToMonthList : List Nat :=
  [31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31].zipIdx.flatMap fun (nd, mi) =>
    List.replicate nd mi

/-- The legacy lookup `day_to_month[d-1] + 1` (1-based month), applied to every Daymet year,
leap years included (scripts/eemt_smoke_test.py:742). -/
def dayToMonthNonLeap (d : Nat) : α := natE (dayToMonthList.getD (d - 1) 0 + 1)

/-- docker/ubuntu/24.04/container-scripts/run-solar-workflow.py:26,64 (and every other entry
point listed in the registry): `--step` in minutes forwarded unchanged to r.sun `step=`, which
reads decimal hours (SDR-017). -/
def stepAsHours (s : α) : α := s

/-- eemt/eemt/reemt.sh:200: `E_bio_trad = NPP_trad*(22*10^6)` evaluated per month with the
annual Lieth rate: the monthly amount is the annual rate itself, no days weight (SDR-002). -/
def monthlyRateNoWeight (R : α) : α := R

/-- scripts/eemt_multiyear_report.py:84: `np.mean` of the twelve monthly means (SDR-039). -/
def annualMeanUnweighted (xbar : Nat → α) : α := foldSum xbar (List.range' 1 12) / 12.0

/-- scripts/eemt_smoke_test.py:962: `(E_ppt_trad + E_bio_trad) / 1e6` applied in daily mode to
components already divided by `1e6` (SDR-040). -/
def jToMJTwice (x : α) : α := x / 1000000.0 / 1000000.0

/-- docs/workflows/index.md:161 and notebook 01_critical_zone_thermodynamics cell 14:
`effective_precip / 1000` used as kg m⁻², no water density (SDR-038). -/
def docsDepthNoDensity (h : α) : α := h / 1000.0

/-- docs/examples/index.md:683,695: `np.maximum(0, temp - 273.15)` applied to a Daymet
temperature in °C (SDR-006). -/
def docsDeltaT (t : α) : α := if t - 273.15 < 0.0 then 0.0 else t - 273.15

/-- docs/workflows/index.md:452: `effective_precip / (30.4 * 24 * 3600)`, a fixed 30.4-day
month (SDR-023). -/
def monthFlux304 (X : α) : α := X / (30.4 * 24.0 * 3600.0)

/-- eemt/eemt/reemt.sh:177 (also scripts/eemt_smoke_test.py:613,784,
scripts/seaz_eemt_streaming.py:379): the air-density denominator `287.35*tmean_topo*273.125`
multiplies the Celsius temperature by 273.125 where `T + 273.15` K is meant (SDR-008d; merged
record `climate.kelvin_conversion` of `time.celsius_to_kelvin`). -/
def kelvinTimes (t : α) : α := t * 273.125

end EEMT.Time.Legacy
