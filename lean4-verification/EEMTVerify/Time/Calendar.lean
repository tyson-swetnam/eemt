-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTVerify.Time.Basic
/-!
# `time` family: calendar rows (SDR-018 A)

Rows `time.month_days_nonleap`, `time.month_days_leap`, `time.month_days_daymet_leap`,
`time.is_leap_year`, `time.month_doy_range`, `time.doy_to_month`, `time.solar_day_index`.

The tables are natural-number functions; statements about them are decided by kernel evaluation
(`decide +kernel`, no `native_decide`, so no `Lean.ofReduceBool`). Each carrier kernel is the
table lifted by `natE`; its bridges say that at ℝ it is the natural-number cast of the table.
Statements over a bounded range of days or months are written `∀ d, 1 ≤ d → d ≤ N → …`.
-/
namespace EEMT.Time
open Real

/-! ## Bridges -/

@[eemt_bridge] theorem monthDaysNonLeap_real' (m : ℕ) :
    (monthDaysNonLeap m : ℝ) = natE (monthDaysNonLeapN m) := rfl
@[eemt_bridge] theorem monthDaysNonLeap_real (m : ℕ) :
    (monthDaysNonLeap m : ℝ) = monthDaysNonLeapN m := natE_real _

@[eemt_bridge] theorem monthDaysLeap_real' (m : ℕ) :
    (monthDaysLeap m : ℝ) = natE (monthDaysLeapN m) := rfl
@[eemt_bridge] theorem monthDaysLeap_real (m : ℕ) :
    (monthDaysLeap m : ℝ) = monthDaysLeapN m := natE_real _

@[eemt_bridge] theorem monthDaysDaymetLeap_real' (m : ℕ) :
    (monthDaysDaymetLeap m : ℝ) = natE (monthDaysDaymetLeapN m) := rfl
@[eemt_bridge] theorem monthDaysDaymetLeap_real (m : ℕ) :
    (monthDaysDaymetLeap m : ℝ) = monthDaysDaymetLeapN m := natE_real _

@[eemt_bridge] theorem monthDays_real' (c : Cal) (m : ℕ) :
    (monthDays c m : ℝ) = natE (monthDaysN c m) := rfl
@[eemt_bridge] theorem monthDays_real (c : Cal) (m : ℕ) :
    (monthDays c m : ℝ) = monthDaysN c m := natE_real _

@[eemt_bridge] theorem isLeapYear_real' (y : ℕ) :
    (isLeapYear y : ℝ) = if isLeapYearB y then (1.0 : ℝ) else 0.0 := rfl
@[eemt_bridge] theorem isLeapYear_real (y : ℕ) :
    (isLeapYear y : ℝ) = if isLeapYearB y then 1 else 0 := by
  rw [isLeapYear_real']; split_ifs <;> norm_num

@[eemt_bridge] theorem monthRange_real' (c : Cal) (m : ℕ) :
    (monthRange c m : ℝ × ℝ) = (natE (monthStartN c m), natE (monthEndN c m)) := rfl
@[eemt_bridge] theorem monthRange_real (c : Cal) (m : ℕ) :
    (monthRange c m : ℝ × ℝ) = ((monthStartN c m : ℝ), (monthEndN c m : ℝ)) := by
  rw [monthRange_real', natE_real, natE_real]

@[eemt_bridge] theorem doyToMonth_real' (c : Cal) (d : ℕ) :
    (doyToMonth c d : ℝ) = natE (doyToMonthN c d) := rfl
@[eemt_bridge] theorem doyToMonth_real (c : Cal) (d : ℕ) :
    (doyToMonth c d : ℝ) = doyToMonthN c d := natE_real _

@[eemt_bridge] theorem solarDayOfYday_real' (yday : ℕ) :
    (solarDayOfYday yday : ℝ) = natE yday := rfl
@[eemt_bridge] theorem solarDayOfYday_real (yday : ℕ) :
    (solarDayOfYday yday : ℝ) = yday := natE_real _

@[eemt_bridge] theorem rsunDayAngle_real' (d : ℝ) :
    rsunDayAngle d = 2.0 * Real.pi * d / 365.25 := rfl
@[eemt_bridge] theorem rsunDayAngle_real (d : ℝ) :
    rsunDayAngle d = 2 * Real.pi * d / 365.25 := by
  rw [rsunDayAngle_real']; norm_num

/-! ## `time.month_days_nonleap` -/

/-- B: every non-leap month has 28 to 31 days. -/
theorem monthDaysNonLeap_bounds :
    ∀ m : Fin 12, 28 ≤ monthDaysNonLeapN (m.val + 1) ∧ monthDaysNonLeapN (m.val + 1) ≤ 31 := by
  decide

/-- L: the non-leap months sum to 365 days. -/
theorem monthDaysNonLeap_sum : ((List.range' 1 12).map monthDaysNonLeapN).sum = 365 := by
  decide

/-- Legacy (SDR-018): the inclusive pairs of sol/sol/run-workflow:32 have lengths
(31,28,31,30,30,30,31,31,30,31,30,31), which sum to 364, not 365. -/
@[eemt_divergence] theorem legacyMonthRanges_lengths_sum :
    (List.range' 1 12).map (fun m => (Legacy.monthRangeSolN m).2 + 1 - (Legacy.monthRangeSolN m).1)
        = [31, 28, 31, 30, 30, 30, 31, 31, 30, 31, 30, 31] ∧
      ((List.range' 1 12).map
        (fun m => (Legacy.monthRangeSolN m).2 + 1 - (Legacy.monthRangeSolN m).1)).sum = 364 := by
  decide

/-! ## `time.month_days_leap` -/

/-- L: the leap-year months sum to 366 days. -/
theorem monthDaysLeap_sum : ((List.range' 1 12).map monthDaysLeapN).sum = 366 := by decide

/-- The leap table (its own literals) is the non-leap table plus one day in February. -/
theorem monthDaysLeap_eq_nonleap_add_feb :
    ∀ m : Fin 12, monthDaysLeapN (m.val + 1) =
      monthDaysNonLeapN (m.val + 1) + (if m.val + 1 = 2 then 1 else 0) := by
  decide

/-- B: every leap-year month has 29 to 31 days. -/
theorem monthDaysLeap_bounds :
    ∀ m : Fin 12, 29 ≤ monthDaysLeapN (m.val + 1) ∧ monthDaysLeapN (m.val + 1) ≤ 31 := by
  decide

/-! ## `time.month_days_daymet_leap` -/

/-- L: the Daymet leap-year months sum to 365 days. -/
theorem monthDaysDaymetLeap_sum : ((List.range' 1 12).map monthDaysDaymetLeapN).sum = 365 := by
  decide

/-- SDR-018 A: every Daymet-paired year (leap or not) has 365 days. -/
theorem daymetCal_sum (y : ℕ) : ((List.range' 1 12).map (monthDaysN (daymetCal y))).sum = 365 := by
  unfold daymetCal
  split <;> decide

/-- The Daymet leap table plus December 31 is the Gregorian leap table. -/
theorem monthDaysDaymetLeap_eq :
    ∀ m : Fin 12, monthDaysDaymetLeapN (m.val + 1) + (if m.val + 1 = 12 then 1 else 0) =
      monthDaysLeapN (m.val + 1) := by
  decide

/-- L: February has 29 days and December 30 in a Daymet leap year. -/
theorem daymetLeap_feb_dec : monthDaysDaymetLeapN 2 = 29 ∧ monthDaysDaymetLeapN 12 = 30 := by
  decide

/-! ## `time.is_leap_year` -/

/-- The rsun-cli form (the kernel) and the CPython `calendar.isleap` form agree. -/
theorem isLeapYear_forms (y : ℕ) :
    isLeapYearB y = true ↔ (y % 4 = 0 ∧ (y % 100 ≠ 0 ∨ y % 400 = 0)) := by
  simp only [isLeapYearB, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq]
  omega

/-- L: 2000, 2020, 2024 are leap years; 1900, 2023, 2100 are not. -/
theorem isLeapYear_examples :
    isLeapYearB 2000 = true ∧ isLeapYearB 2020 = true ∧ isLeapYearB 2024 = true ∧
      isLeapYearB 1900 = false ∧ isLeapYearB 2023 = false ∧ isLeapYearB 2100 = false := by
  decide

/-- L: the rule has period 400 years. -/
theorem isLeapYear_period (y : ℕ) : isLeapYearB (y + 400) = isLeapYearB y := by
  unfold isLeapYearB
  rw [show (y + 400) % 4 = y % 4 by omega, show (y + 400) % 100 = y % 100 by omega,
    show (y + 400) % 400 = y % 400 by omega]

/-! ## `time.month_doy_range` -/

/-- W: January starts on day 1 and December ends on day N (365, 366, 365). -/
theorem monthRange_endpoints (c : Cal) : monthStartN c 1 = 1 ∧ monthEndN c 12 = daysInYearN c := by
  cases c <;> decide

/-- Month `m + 1` starts the day after month `m` ends. This holds by the definition of
`monthStartN` (`monthEndN c (m - 1) + 1`), so it is a helper, not a property of the table;
`monthRange_eq_rsun` states contiguity of an independent table. -/
@[eemt_helper] theorem monthRange_contiguous (c : Cal) :
    ∀ m, 1 ≤ m → m < 12 → monthStartN c (m + 1) = monthEndN c m + 1 := by
  intro m _ _; simp [monthStartN]

/-- Cross-implementation (rsun-core): the literal `MONTH_DAYS` and `MONTH_DAYS_LEAP` tables of
rsun/rsun-core/src/types.rs:81-90 are contiguous (each month starts the day after the previous
one ends) and equal `(s_m, e_m)` computed from the non-leap and leap month lengths. -/
theorem monthRange_eq_rsun :
    (∀ m, 1 ≤ m → m < 12 →
        (Doc.rsunMonthDaysN (m + 1)).1 = (Doc.rsunMonthDaysN m).2 + 1 ∧
          (Doc.rsunMonthDaysLeapN (m + 1)).1 = (Doc.rsunMonthDaysLeapN m).2 + 1) ∧
      ∀ m, 1 ≤ m → m ≤ 12 →
        Doc.rsunMonthDaysN m = (monthStartN .nonLeap m, monthEndN .nonLeap m) ∧
          Doc.rsunMonthDaysLeapN m = (monthStartN .leap m, monthEndN .leap m) := by
  have k1 : ∀ m, m < 12 → 1 ≤ m →
      (Doc.rsunMonthDaysN (m + 1)).1 = (Doc.rsunMonthDaysN m).2 + 1 ∧
        (Doc.rsunMonthDaysLeapN (m + 1)).1 = (Doc.rsunMonthDaysLeapN m).2 + 1 := by
    decide +kernel
  have k2 : ∀ m, m ≤ 12 → 1 ≤ m →
      Doc.rsunMonthDaysN m = (monthStartN .nonLeap m, monthEndN .nonLeap m) ∧
        Doc.rsunMonthDaysLeapN m = (monthStartN .leap m, monthEndN .leap m) := by
    decide +kernel
  exact ⟨fun m h1 h2 => k1 m h2 h1, fun m h1 h2 => k2 m h2 h1⟩

/-- Each month's inclusive range has its table length. -/
theorem monthRange_length (c : Cal) :
    ∀ m, 1 ≤ m → m ≤ 12 → monthEndN c m + 1 = monthStartN c m + monthDaysN c m := by
  have key : ∀ m, m ≤ 12 → 1 ≤ m → monthEndN c m + 1 = monthStartN c m + monthDaysN c m := by
    cases c <;> decide +kernel
  exact fun m h1 h2 => key m h2 h1

/-- Calendar partition: every day 1..N lies in exactly one month's inclusive range. -/
theorem monthRange_partition (c : Cal) :
    ∀ d, 1 ≤ d → d ≤ daysInYearN c →
      ((List.range' 1 12).filter
        (fun m => decide (monthStartN c m ≤ d ∧ d ≤ monthEndN c m))).length = 1 := by
  have key : ∀ d, d ≤ 366 → 1 ≤ d → d ≤ daysInYearN c →
      ((List.range' 1 12).filter
        (fun m => decide (monthStartN c m ≤ d ∧ d ≤ monthEndN c m))).length = 1 := by
    cases c <;> decide +kernel
  intro d h1 h2
  exact key d (le_trans h2 (by cases c <;> decide)) h1 h2

/-- Documented = implemented: the half-open Python ranges of docs/grass-gis/index.md:304-307 are
`(s_m, e_m + 1)` of the non-leap table and denote the same days. -/
theorem monthRange_halfopen :
    ∀ m, 1 ≤ m → m ≤ 12 →
      Doc.grassGisMonthRangesN m = (monthStartN .nonLeap m, monthEndN .nonLeap m + 1) ∧
        List.range' (Doc.grassGisMonthRangesN m).1
            ((Doc.grassGisMonthRangesN m).2 - (Doc.grassGisMonthRangesN m).1) =
          monthDayList .nonLeap m := by
  have key : ∀ m, m ≤ 12 → 1 ≤ m →
      Doc.grassGisMonthRangesN m = (monthStartN .nonLeap m, monthEndN .nonLeap m + 1) ∧
        List.range' (Doc.grassGisMonthRangesN m).1
            ((Doc.grassGisMonthRangesN m).2 - (Doc.grassGisMonthRangesN m).1) =
          monthDayList .nonLeap m := by
    decide +kernel
  exact fun m h1 h2 => key m h2 h1

/-- Legacy (SDR-018): in the pairs of sol/sol/run-workflow:32 no month contains day 151, and
every other day 1..365 lies in exactly one month. -/
@[eemt_divergence] theorem legacyMonthRanges_miss_151 :
    (∀ m, 1 ≤ m → m ≤ 12 →
        ¬ ((Legacy.monthRangeSolN m).1 ≤ 151 ∧ 151 ≤ (Legacy.monthRangeSolN m).2)) ∧
      ∀ d, 1 ≤ d → d ≤ 365 → d ≠ 151 →
        ((List.range' 1 12).filter (fun m => decide
          ((Legacy.monthRangeSolN m).1 ≤ d ∧ d ≤ (Legacy.monthRangeSolN m).2))).length = 1 := by
  have k1 : ∀ m, m ≤ 12 → 1 ≤ m →
      ¬ ((Legacy.monthRangeSolN m).1 ≤ 151 ∧ 151 ≤ (Legacy.monthRangeSolN m).2) := by
    decide +kernel
  have k2 : ∀ d, d ≤ 365 → 1 ≤ d → d ≠ 151 →
      ((List.range' 1 12).filter (fun m => decide
        ((Legacy.monthRangeSolN m).1 ≤ d ∧ d ≤ (Legacy.monthRangeSolN m).2))).length = 1 := by
    decide +kernel
  exact ⟨fun m h1 h2 => k1 m h2 h1, fun d h1 h2 h3 => k2 d h2 h1 h3⟩

/-! ## `time.doy_to_month` -/

/-- W: on 1..N the lookup returns a month in 1..12 (the `find?` never fails there). -/
theorem doyToMonth_total (c : Cal) :
    ∀ d, 1 ≤ d → d ≤ daysInYearN c → 1 ≤ doyToMonthN c d ∧ doyToMonthN c d ≤ 12 := by
  have key : ∀ d, d ≤ 366 → 1 ≤ d → d ≤ daysInYearN c →
      1 ≤ doyToMonthN c d ∧ doyToMonthN c d ≤ 12 := by
    cases c <;> decide +kernel
  intro d h1 h2
  exact key d (le_trans h2 (by cases c <;> decide)) h1 h2

/-- `doyToMonth d = m` iff `s_m ≤ d ≤ e_m` (days 1..N, months 1..12). -/
theorem doyToMonth_iff_range (c : Cal) :
    ∀ d, 1 ≤ d → d ≤ daysInYearN c → ∀ m, 1 ≤ m → m ≤ 12 →
      (doyToMonthN c d = m ↔ monthStartN c m ≤ d ∧ d ≤ monthEndN c m) := by
  have key : ∀ d, d ≤ 366 → ∀ m, m ≤ 12 → 1 ≤ d → d ≤ daysInYearN c → 1 ≤ m →
      decide (doyToMonthN c d = m) = decide (monthStartN c m ≤ d ∧ d ≤ monthEndN c m) := by
    cases c <;> decide +kernel
  intro d h1 h2 m h3 h4
  exact decide_eq_decide.mp (key d (le_trans h2 (by cases c <;> decide)) m h4 h1 h2 h3)

/-- M: the lookup is monotone on 1..N. -/
theorem doyToMonth_mono (c : Cal) :
    ∀ d d', 1 ≤ d → d ≤ d' → d' ≤ daysInYearN c → doyToMonthN c d ≤ doyToMonthN c d' := by
  have step : ∀ d, d ≤ 366 → 1 ≤ d → d < daysInYearN c →
      doyToMonthN c d ≤ doyToMonthN c (d + 1) := by
    cases c <;> decide +kernel
  have hN : daysInYearN c ≤ 366 := by cases c <;> decide
  intro d d' h1 hdd'
  induction d', hdd' using Nat.le_induction with
  | base => intro _; exact le_rfl
  | succ k hk ih =>
    intro hk1
    exact le_trans (ih (by omega)) (step k (by omega) (by omega) (by omega))

/-- B: month `m` receives exactly `D_m` days of 1..N. -/
theorem doyToMonth_fibre_card (c : Cal) :
    ∀ m, 1 ≤ m → m ≤ 12 →
      ((List.range' 1 (daysInYearN c)).filter (fun d => doyToMonthN c d == m)).length =
        monthDaysN c m := by
  have key : ∀ m, m ≤ 12 → 1 ≤ m →
      ((List.range' 1 (daysInYearN c)).filter (fun d => doyToMonthN c d == m)).length =
        monthDaysN c m := by
    cases c <;> decide +kernel
  exact fun m h1 h2 => key m h2 h1

/-- L: day 1 is in January and day N in December; in a Daymet leap year day 60 is February 29
and day 365 is December 30. -/
theorem doyToMonth_ends (c : Cal) :
    doyToMonthN c 1 = 1 ∧ doyToMonthN c (daysInYearN c) = 12 ∧
      dateOfN .daymetLeap 60 = (2, 29) ∧ dateOfN .daymetLeap 365 = (12, 30) := by
  cases c <;> decide

/-- Legacy (SDR-018): the non-leap lookup that the Python paths apply to every Daymet year
differs from the Daymet leap-year lookup on exactly ten days of 1..365, and on each of them it
returns the following month. -/
@[eemt_divergence] theorem doyToMonth_leap_shift :
    (List.range' 1 365).filter (fun d => doyToMonthN .nonLeap d != doyToMonthN .daymetLeap d) =
        [60, 91, 121, 152, 182, 213, 244, 274, 305, 335] ∧
      ∀ d ∈ [60, 91, 121, 152, 182, 213, 244, 274, 305, 335],
        doyToMonthN .nonLeap d = doyToMonthN .daymetLeap d + 1 := by
  decide +kernel

/-- Index bridge: the 0-based Python list `day_to_month` (scripts/eemt_smoke_test.py:717-719)
has 365 entries and `day_to_month[d-1] = doyToMonth d - 1` for the non-leap table. -/
theorem doyToMonth_zero_based :
    Legacy.dayToMonthList.length = 365 ∧
      ∀ d, 1 ≤ d → d ≤ 365 → Legacy.dayToMonthList.getD (d - 1) 0 = doyToMonthN .nonLeap d - 1 := by
  have key : ∀ d, d ≤ 365 → 1 ≤ d →
      Legacy.dayToMonthList.getD (d - 1) 0 = doyToMonthN .nonLeap d - 1 := by
    decide +kernel
  exact ⟨by decide +kernel, fun d h1 h2 => key d h2 h1⟩

/-! ## `time.solar_day_index` -/

/-- For real `d` in [1, 365] the r.sun day angle `2π d / 365.25` lies strictly inside one
revolution (used by `solarDayOfYday_range`; `rsunDayAngle` is not a registry kernel). -/
@[eemt_helper] theorem dayAngle_le_two_pi (d : ℝ) (h1 : 1 ≤ d) (h2 : d ≤ 365) :
    0 < rsunDayAngle d ∧ rsunDayAngle d < 2 * Real.pi := by
  rw [rsunDayAngle_real]
  have hp := Real.pi_pos
  constructor
  · positivity
  · rw [div_lt_iff₀ (by norm_num)]
    nlinarith

/-- B (through the kernel): for every Daymet yday in 1..365 the r.sun day number
`solarDayOfYday yday` lies in 1..365 (the range r.sun accepts, GRASS 8.5.0 main.c:454-455) and
its day angle `2π d / 365.25` lies strictly inside one revolution. -/
theorem solarDayOfYday_range (yday : ℕ) (h1 : 1 ≤ yday) (h2 : yday ≤ 365) :
    (1 : ℝ) ≤ solarDayOfYday yday ∧ (solarDayOfYday yday : ℝ) ≤ 365 ∧
      0 < rsunDayAngle (solarDayOfYday yday : ℝ) ∧
      rsunDayAngle (solarDayOfYday yday : ℝ) < 2 * Real.pi := by
  rw [solarDayOfYday_real]
  have a : (1 : ℝ) ≤ yday := by exact_mod_cast h1
  have b : (yday : ℝ) ≤ 365 := by exact_mod_cast h2
  exact ⟨a, b, dayAngle_le_two_pi _ a b⟩

/-- L: by calendar date, the Daymet leap year equals the non-leap year up to February 28,
inserts February 29 (a date no non-leap day has) at day 60, and is one day behind afterwards. -/
theorem leapDate_shift :
    (∀ d, 1 ≤ d → d ≤ 59 → dateOfN .daymetLeap d = dateOfN .nonLeap d) ∧
      dateOfN .daymetLeap 60 = (2, 29) ∧
      (∀ d, 1 ≤ d → d ≤ 365 → dateOfN .nonLeap d ≠ (2, 29)) ∧
      (∀ d, 61 ≤ d → d ≤ 365 → dateOfN .daymetLeap d = dateOfN .nonLeap (d - 1)) := by
  have k1 : ∀ d, d ≤ 59 → 1 ≤ d → dateOfN .daymetLeap d = dateOfN .nonLeap d := by
    decide +kernel
  have k3 : ∀ d, d ≤ 365 → 1 ≤ d → dateOfN .nonLeap d ≠ (2, 29) := by decide +kernel
  have k4 : ∀ d, d ≤ 365 → 61 ≤ d → dateOfN .daymetLeap d = dateOfN .nonLeap (d - 1) := by
    decide +kernel
  exact ⟨fun d h1 h2 => k1 d h2 h1, by decide, fun d h1 h2 => k3 d h2 h1,
    fun d h1 h2 => k4 d h2 h1⟩

end EEMT.Time
