-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTVerify.Time.Calendar
import EEMTVerify.NppEemt.LiethTemp
/-!
# `time` family: aggregation rows

Rows `time.monthly_sum`, `time.monthly_mean`, `time.annual_sum`, `time.annual_mean_weighted`,
`time.annual_rate_to_period`. Statements are over ℝ (`foldSum` is the list sum there); the
complete-period convention of SDR-041 A is built in, because a kernel sums every day of the
month's index set. SDR-041 A (approved) also fixes what a missing day does: the period result is
NaN (NULL), never a partial sum. ℝ has no NaN, so that rule is not a theorem here; it is recorded
on the rows as the open consumer-test property `nanPropagation_sdr041` (status `unproved`).
Nodata handling beyond complete periods is SDR-070 (proposed).
-/
namespace EEMT.Time
open EEMT.Units

/-! ## Helpers -/

@[eemt_helper] theorem length_monthDayList (c : Cal) (m : ℕ) :
    (monthDayList c m).length = monthDaysN c m := by
  simp [monthDayList]

@[eemt_helper] theorem monthDaysN_ge (c : Cal) :
    ∀ m, 1 ≤ m → m ≤ 12 → 28 ≤ monthDaysN c m := by
  have key : ∀ m, m ≤ 12 → 1 ≤ m → 28 ≤ monthDaysN c m := by cases c <;> decide +kernel
  exact fun m h1 h2 => key m h2 h1

@[eemt_helper] theorem monthDays_pos (c : Cal) (m : ℕ) (h1 : 1 ≤ m) (h2 : m ≤ 12) :
    0 < (monthDays c m : ℝ) := by
  rw [monthDays_real]
  have := monthDaysN_ge c m h1 h2
  exact_mod_cast (by omega : 0 < monthDaysN c m)

@[eemt_helper] theorem daysInYear_pos (c : Cal) : 0 < (daysInYearN c : ℝ) := by
  cases c <;> norm_num [daysInYearN]

/-- The twelve month lengths sum to the year length. -/
@[eemt_helper] theorem sum_monthDaysN (c : Cal) :
    ((List.range' 1 12).map (monthDaysN c)).sum = daysInYearN c := by
  cases c <;> decide

@[eemt_helper] theorem sum_monthDays_real (c : Cal) :
    ((List.range' 1 12).map (fun m => (monthDays c m : ℝ))).sum = daysInYearN c := by
  simp only [monthDays_real]
  rw [← sum_monthDaysN c]
  push_cast [List.map_map]
  rfl

/-- A sum over the months as twelve explicit terms. -/
@[eemt_helper] theorem sum_range12 (f : ℕ → ℝ) :
    ((List.range' 1 12).map f).sum =
      f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 := by
  simp [List.range'_succ]; ring

/-- The months' day lists concatenate to the days of the year. -/
@[eemt_helper] theorem flatMap_monthDayList (c : Cal) :
    (List.range' 1 12).flatMap (monthDayList c) = List.range' 1 (daysInYearN c) := by
  cases c <;> decide +kernel

@[eemt_helper] theorem sum_sum_flatMap (L : List ℕ) (f : ℕ → List ℕ) (x : ℕ → ℝ) :
    (L.map fun m => ((f m).map x).sum).sum = ((L.flatMap f).map x).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [List.flatMap_cons, List.sum_append, ih]

@[eemt_helper] theorem sum_range'_eq_finset (x : ℕ → ℝ) (s n : ℕ) :
    ((List.range' s n).map x).sum = ∑ i ∈ Finset.range n, x (s + i) := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    rw [List.range'_succ, List.map_cons, List.sum_cons, ih, Finset.sum_range_succ']
    simp only [add_zero]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1; omega

@[eemt_helper] theorem of_mul_of {a b : Dim} (x y : ℝ) (u : Unit a) (v : Unit b) :
    (Qty.of x u * Qty.of y v : Qty (a + b)) = Qty.of (x * y) (u * v) := by
  ext; simp only [Qty.mul_si, Qty.of_si, Unit.mul_factor]; ring

@[eemt_helper] theorem of_div_of {a b : Dim} (x y : ℝ) (u : Unit a) (v : Unit b) :
    (Qty.of x u / Qty.of y v : Qty (a - b)) = Qty.of (x / y) (u / v) := by
  ext; simp only [Qty.div_si, Qty.of_si, Unit.div_factor]
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  · have := v.pos.ne'; field_simp

/-! ## `time.monthly_sum` -/

@[eemt_bridge] theorem monthlySum_real' (c : Cal) (x : ℕ → ℝ) (m : ℕ) :
    monthlySum c x m = foldSum x (monthDayList c m) := rfl
@[eemt_bridge] theorem monthlySum_real (c : Cal) (x : ℕ → ℝ) (m : ℕ) :
    monthlySum c x m = ((monthDayList c m).map x).sum := foldSum_real _ _

/-- W: over ℝ the fold kernel is the documented sum `Σ_{d = s_m}^{e_m} x_d` (months 1..12). -/
theorem monthlySum_eq_Icc (c : Cal) (x : ℕ → ℝ) (m : ℕ) (h1 : 1 ≤ m) (h2 : m ≤ 12) :
    monthlySum c x m = ∑ d ∈ Finset.Icc (monthStartN c m) (monthEndN c m), x d := by
  have hl := monthRange_length c m h1 h2
  rw [monthlySum_real, monthDayList, sum_range'_eq_finset]
  have : Finset.Icc (monthStartN c m) (monthEndN c m) =
      Finset.Ico (monthStartN c m) (monthStartN c m + monthDaysN c m) := by
    ext d; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [this, Finset.sum_Ico_eq_sum_range]
  simp

/-- B: a non-negative series has a non-negative monthly total. -/
theorem monthlySum_nonneg (c : Cal) (x : ℕ → ℝ) (m : ℕ) (hx : ∀ d, 0 ≤ x d) :
    0 ≤ monthlySum c x m := by
  rw [monthlySum_real]
  exact List.sum_nonneg (by simp only [List.mem_map]; rintro _ ⟨d, _, rfl⟩; exact hx d)

/-- B: `a ≤ x_d ≤ b` gives `D_m a ≤ X_m ≤ D_m b`. -/
theorem monthlySum_bounds (c : Cal) (x : ℕ → ℝ) (m : ℕ) (a b : ℝ)
    (hx : ∀ d, a ≤ x d ∧ x d ≤ b) :
    (monthDaysN c m : ℝ) * a ≤ monthlySum c x m ∧ monthlySum c x m ≤ (monthDaysN c m : ℝ) * b := by
  rw [monthlySum_real]
  constructor
  · have := List.length_nsmul_le_sum ((monthDayList c m).map x) a
      (by simp only [List.mem_map]; rintro _ ⟨d, _, rfl⟩; exact (hx d).1)
    simpa [length_monthDayList, nsmul_eq_mul] using this
  · have := List.sum_le_length_nsmul ((monthDayList c m).map x) b
      (by simp only [List.mem_map]; rintro _ ⟨d, _, rfl⟩; exact (hx d).2)
    simpa [length_monthDayList, nsmul_eq_mul] using this

/-- Linearity: `Σ (k x_d + y_d) = k Σ x_d + Σ y_d`. -/
theorem monthlySum_linear (c : Cal) (x y : ℕ → ℝ) (k : ℝ) (m : ℕ) :
    monthlySum c (fun d => k * x d + y d) m = k * monthlySum c x m + monthlySum c y m := by
  simp only [monthlySum_real, List.sum_map_add, List.sum_map_mul_left]

/-- M: the monthly total is monotone in the series. -/
theorem monthlySum_mono (c : Cal) (x y : ℕ → ℝ) (m : ℕ) (h : ∀ d, x d ≤ y d) :
    monthlySum c x m ≤ monthlySum c y m := by
  have hl := monthlySum_linear c x (fun d => y d - x d) 1 m
  have hn := monthlySum_nonneg c (fun d => y d - x d) m (fun d => sub_nonneg.mpr (h d))
  have e : (fun d => 1 * x d + (y d - x d)) = y := by funext d; ring
  rw [e] at hl
  linarith

/-- Legacy (SDR-007): a form quadratic in daylight hours fed the monthly SUM of a constant daily
`H` gives `D_m` times the monthly total: `k (Σ H)² = D_m (D_m k H²)`. -/
@[eemt_divergence] theorem hamonQuadratic_summed_hours (c : Cal) (m : ℕ) (k H : ℝ) :
    monthlySum c (fun _ => H) m = (monthDaysN c m : ℝ) * H ∧
      k * (monthlySum c (fun _ => H) m) ^ 2 =
        (monthDaysN c m : ℝ) * ((monthDaysN c m : ℝ) * (k * H ^ 2)) := by
  have hs : monthlySum c (fun _ => H) m = (monthDaysN c m : ℝ) * H := by
    rw [monthlySum_real]; simp [List.map_const', length_monthDayList]
  exact ⟨hs, by rw [hs]; ring⟩

/-- U: daily amounts of one dimension (any unit `u`) summed over the month are an amount of the
same dimension, and its value in `u` is the kernel. -/
@[eemt_unit_bridge] theorem monthlySum_units {d : Dim} (u : Unit d) (c : Cal) (x : ℕ → ℝ) (m : ℕ) :
    (qtySum ((monthDayList c m).map fun i => Qty.of (x i) u)).valIn u = monthlySum c x m := by
  rw [qtySum_valIn, monthlySum_real]

/-! ## `time.monthly_mean` -/

@[eemt_bridge] theorem monthlyMean_real' (c : Cal) (x : ℕ → ℝ) (m : ℕ) :
    monthlyMean c x m = monthlySum c x m / monthDays c m := rfl
@[eemt_bridge] theorem monthlyMean_real (c : Cal) (x : ℕ → ℝ) (m : ℕ) :
    monthlyMean c x m = ((monthDayList c m).map x).sum / (monthDaysN c m : ℝ) := by
  rw [monthlyMean_real', monthlySum_real, monthDays_real]

/-- W: the divisor `D_m` is at least 28, so the mean is a true division (months 1..12). -/
theorem monthlyMean_welldefined (c : Cal) (m : ℕ) (h1 : 1 ≤ m) (h2 : m ≤ 12) :
    28 ≤ (monthDays c m : ℝ) := by
  rw [monthDays_real]; exact_mod_cast monthDaysN_ge c m h1 h2

/-- The documented inverse: monthly total = daily mean × days in month. -/
theorem monthlyMean_mul_days (c : Cal) (x : ℕ → ℝ) (m : ℕ) (h1 : 1 ≤ m) (h2 : m ≤ 12) :
    monthlyMean c x m * monthDays c m = monthlySum c x m := by
  have := (monthDays_pos c m h1 h2).ne'
  rw [monthlyMean_real']; field_simp

/-- B: the mean lies within the bounds of the series. -/
theorem monthlyMean_bounds (c : Cal) (x : ℕ → ℝ) (m : ℕ) (a b : ℝ) (h1 : 1 ≤ m) (h2 : m ≤ 12)
    (hx : ∀ d, a ≤ x d ∧ x d ≤ b) : a ≤ monthlyMean c x m ∧ monthlyMean c x m ≤ b := by
  have hD := monthDays_pos c m h1 h2
  have hb := monthlySum_bounds c x m a b hx
  rw [monthDays_real] at hD
  rw [monthlyMean_real', monthDays_real]
  constructor
  · rw [le_div_iff₀ hD]; linarith [hb.1]
  · rw [div_le_iff₀ hD]; linarith [hb.2]

/-- L: the mean of a constant series is the constant. -/
theorem monthlyMean_const (c : Cal) (k : ℝ) (m : ℕ) (h1 : 1 ≤ m) (h2 : m ≤ 12) :
    monthlyMean c (fun _ => k) m = k := by
  have hD := monthDays_pos c m h1 h2
  rw [monthDays_real] at hD
  rw [monthlyMean_real (x := fun _ => k)]
  simp only [List.map_const', List.sum_replicate, length_monthDayList, nsmul_eq_mul]
  field_simp

@[eemt_bridge] theorem Legacy.monthlySumSol_real (x : ℕ → ℝ) (m : ℕ) :
    Legacy.monthlySumSol x m = ((Legacy.monthDayListSol m).map x).sum := foldSum_real _ _

/-- Legacy (SDR-018, scripts/eemt_smoke_test.py:748): the May total over the legacy range
121..150 divided by 31 turns a constant series `k` into `(30/31) k`. -/
@[eemt_divergence] theorem legacyFlatProxy_may (k : ℝ) :
    Legacy.flatProxyMean (fun _ => k) 5 = 30 / 31 * k ∧ monthlyMean .nonLeap (fun _ => k) 5 = k := by
  refine ⟨?_, monthlyMean_const .nonLeap k 5 (by norm_num) (by norm_num)⟩
  have hl : (Legacy.monthDayListSol 5).length = 30 := by decide
  rw [Legacy.flatProxyMean, Legacy.monthlySumSol_real, monthDaysNonLeap_real]
  simp only [List.map_const', List.sum_replicate, hl, nsmul_eq_mul]
  norm_num [monthDaysNonLeapN]
  ring

/-- U: an additive amount over the month divided by `D_m` days is a mean amount per day (value
in `u / day`); a state variable's mean `(1/D_m) Σ x_d` keeps the unit `u`. -/
@[eemt_unit_bridge] theorem monthlyMean_units {d : Dim} (u : Unit d) (c : Cal) (x : ℕ → ℝ) (m : ℕ) :
    ((qtySum ((monthDayList c m).map fun i => Qty.of (x i) u)) / Qty.of (monthDays c m) day :
        Qty (d - Dim.time)).valIn (u / day) = monthlyMean c x m ∧
      ((1 / (monthDays c m : ℝ)) • qtySum ((monthDayList c m).map fun i => Qty.of (x i) u)).valIn u
        = monthlyMean c x m := by
  have hu := u.pos.ne'
  have hs := monthlySum_units u c x m
  rw [← Qty.of_valIn (qtySum _) u, hs]
  constructor
  · rw [of_div_of, Qty.valIn_of, monthlyMean_real']
  · simp only [Qty.valIn, Qty.smul_si, Qty.of_si, monthlyMean_real']
    field_simp

/-! ## `time.annual_sum` -/

@[eemt_bridge] theorem annualSum_real' (c : Cal) (x : ℕ → ℝ) :
    annualSum c x = foldSum (monthlySum c x) (List.range' 1 12) := rfl
@[eemt_bridge] theorem annualSum_real (c : Cal) (x : ℕ → ℝ) :
    annualSum c x = ((List.range' 1 12).map fun m => ((monthDayList c m).map x).sum).sum := by
  rw [annualSum_real', foldSum_real]
  exact congrArg List.sum (List.map_congr_left fun m _ => monthlySum_real c x m)

/-- The sum of the twelve monthly totals is the sum of the daily values over 1..N. -/
theorem annualSum_eq_daily (c : Cal) (x : ℕ → ℝ) :
    annualSum c x = ((List.range' 1 (daysInYearN c)).map x).sum := by
  rw [annualSum_real, sum_sum_flatMap, flatMap_monthDayList]

/-- B: non-negative daily values give a non-negative annual total. -/
theorem annualSum_nonneg (c : Cal) (x : ℕ → ℝ) (hx : ∀ d, 0 ≤ x d) : 0 ≤ annualSum c x := by
  rw [annualSum_eq_daily]
  exact List.sum_nonneg (by simp only [List.mem_map]; rintro _ ⟨d, _, rfl⟩; exact hx d)

/-- M: the annual total is monotone in the series. -/
theorem annualSum_mono (c : Cal) (x y : ℕ → ℝ) (h : ∀ d, x d ≤ y d) :
    annualSum c x ≤ annualSum c y := by
  rw [annualSum_eq_daily, annualSum_eq_daily]
  exact List.sum_le_sum (fun d _ => h d)

@[eemt_bridge] theorem Legacy.annualSumSol_real (x : ℕ → ℝ) :
    Legacy.annualSumSol x =
      ((List.range' 1 12).map fun m => ((Legacy.monthDayListSol m).map x).sum).sum := by
  rw [Legacy.annualSumSol, foldSum_real]
  exact congrArg List.sum (List.map_congr_left fun m _ => Legacy.monthlySumSol_real x m)

/-- Legacy (SDR-018): the annual total over the legacy ranges is the daily total minus day 151. -/
@[eemt_divergence] theorem legacyAnnualSum_deficit (x : ℕ → ℝ) :
    Legacy.annualSumSol x = ((List.range' 1 365).map x).sum - x 151 := by
  have h1 : (List.range' 1 12).flatMap Legacy.monthDayListSol =
      List.range' 1 150 ++ List.range' 152 214 := by decide +kernel
  have h2 : List.range' 1 365 = List.range' 1 150 ++ [151] ++ List.range' 152 214 := by
    decide +kernel
  rw [Legacy.annualSumSol_real, sum_sum_flatMap, h1, h2]
  simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil]
  ring

/-- U: a sum of `N` daily amounts of one dimension is an amount of that dimension. -/
@[eemt_unit_bridge] theorem annualSum_units {d : Dim} (u : Unit d) (c : Cal) (x : ℕ → ℝ) :
    (qtySum ((List.range' 1 (daysInYearN c)).map fun i => Qty.of (x i) u)).valIn u =
      annualSum c x := by
  rw [qtySum_valIn, annualSum_eq_daily]

/-! ## `time.annual_mean_weighted` -/

@[eemt_bridge] theorem annualMeanWeighted_real' (c : Cal) (xbar : ℕ → ℝ) :
    annualMeanWeighted c xbar =
      foldSum (fun m => monthDays c m * xbar m) (List.range' 1 12) / natE (daysInYearN c) := rfl
@[eemt_bridge] theorem annualMeanWeighted_real (c : Cal) (xbar : ℕ → ℝ) :
    annualMeanWeighted c xbar =
      ((List.range' 1 12).map fun m => (monthDaysN c m : ℝ) * xbar m).sum / (daysInYearN c : ℝ) := by
  rw [annualMeanWeighted_real', foldSum_real, natE_real]
  simp only [monthDays_real]

/-- Day-weighting the monthly means gives the mean of the daily values. -/
theorem annualMeanWeighted_eq_dailyMean (c : Cal) (x : ℕ → ℝ) :
    annualMeanWeighted c (monthlyMean c x) =
      ((List.range' 1 (daysInYearN c)).map x).sum / (daysInYearN c : ℝ) := by
  rw [annualMeanWeighted_real, ← annualSum_eq_daily, annualSum_real]
  congr 1
  refine congrArg List.sum (List.map_congr_left fun m hm => ?_)
  have hm' := List.mem_range'_1.mp hm
  have hD := monthDays_pos c m hm'.1 (by omega)
  rw [monthDays_real] at hD
  rw [monthlyMean_real]
  field_simp

/-- B: monthly means within `[a, b]` give a weighted mean within `[a, b]` (a convex combination
with weights `D_m / N`; with `a = min`, `b = max` this is the min/max bound). -/
theorem annualMeanWeighted_bounds (c : Cal) (xbar : ℕ → ℝ) (a b : ℝ)
    (hx : ∀ m, 1 ≤ m → m ≤ 12 → a ≤ xbar m ∧ xbar m ≤ b) :
    a ≤ annualMeanWeighted c xbar ∧ annualMeanWeighted c xbar ≤ b := by
  have hN := daysInYear_pos c
  have hsum := sum_monthDays_real c
  simp only [monthDays_real] at hsum
  rw [annualMeanWeighted_real]
  have hD : ∀ m ∈ List.range' 1 12, 0 ≤ (monthDaysN c m : ℝ) := fun m _ => by positivity
  have hmem : ∀ m ∈ List.range' 1 12, 1 ≤ m ∧ m ≤ 12 := fun m hm => by
    have := List.mem_range'_1.mp hm; omega
  constructor
  · rw [le_div_iff₀ hN]
    have := List.sum_le_sum (l := List.range' 1 12) (f := fun m => (monthDaysN c m : ℝ) * a)
      (g := fun m => (monthDaysN c m : ℝ) * xbar m)
      (fun m hm => mul_le_mul_of_nonneg_left (hx m (hmem m hm).1 (hmem m hm).2).1 (hD m hm))
    rw [List.sum_map_mul_right, hsum] at this
    linarith
  · rw [div_le_iff₀ hN]
    have := List.sum_le_sum (l := List.range' 1 12) (f := fun m => (monthDaysN c m : ℝ) * xbar m)
      (g := fun m => (monthDaysN c m : ℝ) * b)
      (fun m hm => mul_le_mul_of_nonneg_left (hx m (hmem m hm).1 (hmem m hm).2).2 (hD m hm))
    rw [List.sum_map_mul_right, hsum] at this
    linarith

@[eemt_bridge] theorem Legacy.annualMeanUnweighted_real (xbar : ℕ → ℝ) :
    Legacy.annualMeanUnweighted xbar = ((List.range' 1 12).map xbar).sum / 12 := by
  rw [Legacy.annualMeanUnweighted, foldSum_real]; norm_num

/-- Legacy (SDR-039): with `x̄ = 1` in February and 0 elsewhere the unweighted mean of
scripts/eemt_multiyear_report.py:84 is 1/12, the day-weighted mean 28/365. -/
@[eemt_divergence] theorem annualMean_unweighted_ne :
    Legacy.annualMeanUnweighted (fun m => if m = 2 then (1 : ℝ) else 0) = 1 / 12 ∧
      annualMeanWeighted .nonLeap (fun m => if m = 2 then (1 : ℝ) else 0) = 28 / 365 ∧
      (1 / 12 : ℝ) ≠ 28 / 365 := by
  refine ⟨?_, ?_, by norm_num⟩
  · rw [Legacy.annualMeanUnweighted_real, sum_range12]; norm_num
  · rw [annualMeanWeighted_real, sum_range12]
    norm_num [monthDaysN, monthDaysNonLeapN, daysInYearN]

/-- B (non-leap table): `|unweighted − weighted| ≤ (49/4380)(b − a)` when every monthly mean lies
in `[a, b]`, because `Σ_m |1/12 − D_m/365| = 49/2190`. -/
theorem annualMean_unweighted_bound (xbar : ℕ → ℝ) (a b : ℝ)
    (hx : ∀ m, 1 ≤ m → m ≤ 12 → a ≤ xbar m ∧ xbar m ≤ b) :
    |Legacy.annualMeanUnweighted xbar - annualMeanWeighted .nonLeap xbar| ≤ 49 / 4380 * (b - a) := by
  rw [Legacy.annualMeanUnweighted_real, annualMeanWeighted_real, sum_range12, sum_range12]
  norm_num [monthDaysN, monthDaysNonLeapN, daysInYearN]
  have h1 := hx 1 (by norm_num) (by norm_num); have h2 := hx 2 (by norm_num) (by norm_num)
  have h3 := hx 3 (by norm_num) (by norm_num); have h4 := hx 4 (by norm_num) (by norm_num)
  have h5 := hx 5 (by norm_num) (by norm_num); have h6 := hx 6 (by norm_num) (by norm_num)
  have h7 := hx 7 (by norm_num) (by norm_num); have h8 := hx 8 (by norm_num) (by norm_num)
  have h9 := hx 9 (by norm_num) (by norm_num); have h10 := hx 10 (by norm_num) (by norm_num)
  have h11 := hx 11 (by norm_num) (by norm_num); have h12 := hx 12 (by norm_num) (by norm_num)
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2, h6.1,
    h6.2, h7.1, h7.2, h8.1, h8.2, h9.1, h9.2, h10.1, h10.2, h11.1, h11.2, h12.1, h12.2]

/-- Monthly means strictly inside `(a, b)` give a weighted mean strictly inside (used by
`nppShare_annual_bounds`). -/
@[eemt_helper] theorem annualMeanWeighted_strict_bounds (c : Cal) (xbar : ℕ → ℝ) (a b : ℝ)
    (hx : ∀ m, 1 ≤ m → m ≤ 12 → a < xbar m ∧ xbar m < b) :
    a < annualMeanWeighted c xbar ∧ annualMeanWeighted c xbar < b := by
  have h1 := hx 1 (by norm_num) (by norm_num); have h2 := hx 2 (by norm_num) (by norm_num)
  have h3 := hx 3 (by norm_num) (by norm_num); have h4 := hx 4 (by norm_num) (by norm_num)
  have h5 := hx 5 (by norm_num) (by norm_num); have h6 := hx 6 (by norm_num) (by norm_num)
  have h7 := hx 7 (by norm_num) (by norm_num); have h8 := hx 8 (by norm_num) (by norm_num)
  have h9 := hx 9 (by norm_num) (by norm_num); have h10 := hx 10 (by norm_num) (by norm_num)
  have h11 := hx 11 (by norm_num) (by norm_num); have h12 := hx 12 (by norm_num) (by norm_num)
  rw [annualMeanWeighted_real, sum_range12]
  cases c <;>
  · norm_num [monthDaysN, monthDaysNonLeapN, monthDaysLeapN, monthDaysDaymetLeapN, daysInYearN]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2, h6.1,
      h6.2, h7.1, h7.2, h8.1, h8.2, h9.1, h9.2, h10.1, h10.2, h11.1, h11.2, h12.1, h12.2]

/-- B (merged record `support.annual_tmean`): monthly means within `[a, b]` give an annual mean
within `[a, b]` for both the day-weighted kernel and the unweighted legacy form
(scripts/eemt_multiyear_report.py:84); with `a = min`, `b = max` this is the min/max bound. -/
theorem annualMean_both_bounds (c : Cal) (xbar : ℕ → ℝ) (a b : ℝ)
    (hx : ∀ m, 1 ≤ m → m ≤ 12 → a ≤ xbar m ∧ xbar m ≤ b) :
    (a ≤ annualMeanWeighted c xbar ∧ annualMeanWeighted c xbar ≤ b) ∧
      (a ≤ Legacy.annualMeanUnweighted xbar ∧ Legacy.annualMeanUnweighted xbar ≤ b) := by
  refine ⟨annualMeanWeighted_bounds c xbar a b hx, ?_⟩
  have h1 := hx 1 (by norm_num) (by norm_num); have h2 := hx 2 (by norm_num) (by norm_num)
  have h3 := hx 3 (by norm_num) (by norm_num); have h4 := hx 4 (by norm_num) (by norm_num)
  have h5 := hx 5 (by norm_num) (by norm_num); have h6 := hx 6 (by norm_num) (by norm_num)
  have h7 := hx 7 (by norm_num) (by norm_num); have h8 := hx 8 (by norm_num) (by norm_num)
  have h9 := hx 9 (by norm_num) (by norm_num); have h10 := hx 10 (by norm_num) (by norm_num)
  have h11 := hx 11 (by norm_num) (by norm_num); have h12 := hx 12 (by norm_num) (by norm_num)
  rw [Legacy.annualMeanUnweighted_real, sum_range12]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2, h6.1,
    h6.2, h7.1, h7.2, h8.1, h8.2, h9.1, h9.2, h10.1, h10.2, h11.1, h11.2, h12.1, h12.2]

/-- Legacy (SDR-039, merged record `support.annual_tmean`): for the monthly means
`(-5, -4, 0, 4, 9, 14, 17, 16, 12, 6, 0, -4)` °C the unweighted mean is `65/12 ≈ 5.417`, the
day-weighted (non-leap) mean `1997/365 ≈ 5.471`; they differ by `239/4380 ≈ 0.055` °C. -/
@[eemt_divergence] theorem annualMean_seasonal_example :
    let xbar : ℕ → ℝ := fun m =>
      if m = 1 then -5 else if m = 2 then -4 else if m = 3 then 0 else if m = 4 then 4
      else if m = 5 then 9 else if m = 6 then 14 else if m = 7 then 17 else if m = 8 then 16
      else if m = 9 then 12 else if m = 10 then 6 else if m = 11 then 0 else -4
    Legacy.annualMeanUnweighted xbar = 65 / 12 ∧ annualMeanWeighted .nonLeap xbar = 1997 / 365 ∧
      annualMeanWeighted .nonLeap xbar - Legacy.annualMeanUnweighted xbar = 239 / 4380 := by
  intro xbar
  have hu : Legacy.annualMeanUnweighted xbar = 65 / 12 := by
    rw [Legacy.annualMeanUnweighted_real, sum_range12]; norm_num [xbar]
  have hw : annualMeanWeighted .nonLeap xbar = 1997 / 365 := by
    rw [annualMeanWeighted_real, sum_range12]
    norm_num [xbar, monthDaysN, monthDaysNonLeapN, daysInYearN]
  exact ⟨hu, hw, by rw [hu, hw]; norm_num⟩

/-- The documented general form `Σ d_m x̄_m / Σ d_m` (merged record `support.annual_tmean`) with
the calendar's month lengths as weights is the kernel (whose denominator is the year length). -/
theorem weightedMeanGen_days_eq_kernel (c : Cal) (xbar : ℕ → ℝ) :
    Doc.weightedMeanGen (fun m => monthDays c m) xbar = annualMeanWeighted c xbar := by
  have hsum := sum_monthDays_real c
  rw [Doc.weightedMeanGen, foldSum_real, foldSum_real, hsum, annualMeanWeighted_real']
  rw [foldSum_real, natE_real]

/-- L (merged record `support.annual_tmean`): if all twelve weights are equal (and non-zero),
the weighted form is the unweighted mean. -/
theorem weightedMeanGen_equal_weights (k : ℝ) (hk : k ≠ 0) (xbar : ℕ → ℝ) :
    Doc.weightedMeanGen (fun _ => k) xbar = Legacy.annualMeanUnweighted xbar := by
  rw [Doc.weightedMeanGen, foldSum_real, foldSum_real, Legacy.annualMeanUnweighted_real,
    sum_range12, sum_range12, sum_range12]
  field_simp
  ring

/-- L: twelve equal monthly means give that value, weighted or not. -/
theorem annualMean_const (c : Cal) (k : ℝ) :
    annualMeanWeighted c (fun _ => k) = k ∧ Legacy.annualMeanUnweighted (fun _ => k) = k := by
  have hN := (daysInYear_pos c).ne'
  have hsum := sum_monthDays_real c
  simp only [monthDays_real] at hsum
  constructor
  · rw [annualMeanWeighted_real, List.sum_map_mul_right, hsum]; field_simp
  · rw [Legacy.annualMeanUnweighted_real, sum_range12]; ring

/-- U: the weights `D_m / N` are day counts over day counts, so the weighted mean of quantities in
unit `u` has the SI value of the kernel read in `u`. -/
@[eemt_unit_bridge] theorem annualMeanWeighted_units {d : Dim} (u : Unit d) (c : Cal) (xbar : ℕ → ℝ) :
    let q : Qty (Dim.time + d - Dim.time) :=
      qtySum ((List.range' 1 12).map fun m => Qty.of (monthDays c m) day * Qty.of (xbar m) u) /
        Qty.of (daysInYearN c : ℝ) day
    q.valIn (day * u / day) = annualMeanWeighted c xbar ∧
      q.si = (Qty.of (annualMeanWeighted c xbar) u).si := by
  intro q
  have hq : q = Qty.of (annualMeanWeighted c xbar) (day * u / day) := by
    simp only [q, of_mul_of]
    rw [← Qty.of_valIn (qtySum _) (day * u), qtySum_valIn, of_div_of, annualMeanWeighted_real']
    rw [foldSum_real, natE_real]
  refine ⟨by rw [hq, Qty.valIn_of], ?_⟩
  rw [hq]
  simp only [Qty.of_si, Unit.div_factor, Unit.mul_factor]
  have := (day : Unit Dim.time).pos.ne'
  field_simp

/-! ## `time.annual_rate_to_period` -/

@[eemt_bridge] theorem annualRateToPeriod_real' (R n N : ℝ) :
    annualRateToPeriod R n N = R * n / N := rfl
@[eemt_bridge] theorem annualRateToPeriod_real (R n N : ℝ) :
    annualRateToPeriod R n N = R * (n / N) := by
  rw [annualRateToPeriod_real']; ring

/-- W: for `N ≠ 0` (365 or 366) the kernel is a true quotient: times `N` it is `R n`. -/
theorem annualRateToPeriod_welldefined (R n N : ℝ) (hN : N ≠ 0) :
    annualRateToPeriod R n N * N = R * n := by
  rw [annualRateToPeriod_real']; field_simp

/-- B: non-negative, and at most `R` when `n ≤ N`. -/
theorem annualRateToPeriod_nonneg (R n N : ℝ) (hR : 0 ≤ R) (hn : 0 ≤ n) (hN : 0 < N) :
    0 ≤ annualRateToPeriod R n N ∧ (n ≤ N → annualRateToPeriod R n N ≤ R) := by
  rw [annualRateToPeriod_real]
  refine ⟨by positivity, fun h => ?_⟩
  have : n / N ≤ 1 := (div_le_one hN).mpr h
  nlinarith [div_nonneg hn hN.le]

/-- L: for a constant rate the twelve monthly shares of each calendar sum to the annual rate. -/
theorem annualRateToPeriod_sum_partition (c : Cal) (R : ℝ) :
    ((List.range' 1 12).map fun m =>
      annualRateToPeriod R (monthDays c m) (natE (daysInYearN c))).sum = R := by
  have hN := (daysInYear_pos c).ne'
  have hsum := sum_monthDays_real c
  have e : ∀ m ∈ List.range' 1 12, annualRateToPeriod R (monthDays c m) (natE (daysInYearN c))
      = R / (daysInYearN c : ℝ) * (monthDays c m : ℝ) := by
    intro m _; rw [annualRateToPeriod_real', natE_real]; ring
  rw [List.map_congr_left e, List.sum_map_mul_left, hsum]; field_simp

/-- The day-weighted annual mean is the sum of the monthly shares of monthly rates. -/
@[eemt_helper] theorem sum_shares_eq_weighted (c : Cal) (R : ℕ → ℝ) :
    ((List.range' 1 12).map fun m =>
      annualRateToPeriod (R m) (monthDays c m) (natE (daysInYearN c))).sum =
      annualMeanWeighted c R := by
  rw [annualMeanWeighted_real', foldSum_real, div_eq_mul_inv, ← List.sum_map_mul_right]
  refine congrArg List.sum (List.map_congr_left fun m _ => ?_)
  rw [annualRateToPeriod_real']; ring

/-- B: monthly rates within `[a, b]` give an annual amount within `[a, b]`. -/
theorem annualRateToPeriod_convex (c : Cal) (R : ℕ → ℝ) (a b : ℝ)
    (hR : ∀ m, 1 ≤ m → m ≤ 12 → a ≤ R m ∧ R m ≤ b) :
    a ≤ ((List.range' 1 12).map fun m =>
        annualRateToPeriod (R m) (monthDays c m) (natE (daysInYearN c))).sum ∧
      ((List.range' 1 12).map fun m =>
        annualRateToPeriod (R m) (monthDays c m) (natE (daysInYearN c))).sum ≤ b := by
  rw [sum_shares_eq_weighted]
  exact annualMeanWeighted_bounds c R a b hR

/-- B (merged record `npp_eemt.period_share`): the twelve monthly shares of the Lieth rates
`nppTemp T_m` (any monthly temperatures) sum to an annual NPP strictly inside `(0, 3000)`
g m⁻² yr⁻¹, in each of the three calendars. -/
theorem nppShare_annual_bounds (c : Cal) (T : ℕ → ℝ) :
    0 < ((List.range' 1 12).map fun m =>
        annualRateToPeriod (nppTemp (T m)) (monthDays c m) (natE (daysInYearN c))).sum ∧
      ((List.range' 1 12).map fun m =>
        annualRateToPeriod (nppTemp (T m)) (monthDays c m) (natE (daysInYearN c))).sum < 3000 := by
  rw [sum_shares_eq_weighted]
  exact annualMeanWeighted_strict_bounds c _ 0 3000 fun m _ _ => nppTemp_bounds (T m)

/-- The daily form `R / N` summed over the days of month `m` is the monthly form `R D_m / N`. -/
theorem dailyRate_sum_month (c : Cal) (R N : ℝ) (m : ℕ) :
    monthlySum c (fun _ => R / N) m = annualRateToPeriod R (monthDays c m) N := by
  rw [(hamonQuadratic_summed_hours c m 0 (R / N)).1, annualRateToPeriod_real', monthDays_real]
  ring

/-- Legacy (SDR-002, eemt/eemt/reemt.sh:200): using the annual rate as each month's amount
gives `12 R` over the year, twelve times the canonical annual amount `R`. -/
@[eemt_divergence] theorem legacyMonthlyRate_twelvefold (c : Cal) (R : ℝ) :
    ((List.range' 1 12).map fun _ => Legacy.monthlyRateNoWeight R).sum = 12 * R ∧
      ((List.range' 1 12).map fun _ => Legacy.monthlyRateNoWeight R).sum =
        12 * ((List.range' 1 12).map fun m =>
          annualRateToPeriod R (monthDays c m) (natE (daysInYearN c))).sum := by
  have h12 : ((List.range' 1 12).map fun _ => Legacy.monthlyRateNoWeight R).sum = 12 * R := by
    rw [sum_range12]; simp only [Legacy.monthlyRateNoWeight]; ring
  exact ⟨h12, by rw [h12, annualRateToPeriod_sum_partition]⟩

/-- Legacy (SDR-002, SDR-018): with the 366-day table and the divisor 365 the shares sum to
366/365; with the Daymet leap table they sum to 1. -/
@[eemt_divergence] theorem leapDenominator_365 :
    ((List.range' 1 12).map fun m => annualRateToPeriod (1 : ℝ) (monthDays .leap m) 365).sum =
        366 / 365 ∧
      ((List.range' 1 12).map fun m =>
        annualRateToPeriod (1 : ℝ) (monthDays .daymetLeap m) 365).sum = 1 := by
  constructor <;>
  · rw [sum_range12]
    simp only [annualRateToPeriod_real', monthDays_real]
    norm_num [monthDaysN, monthDaysLeapN, monthDaysDaymetLeapN]

/-- U: an annual rate [g m⁻² yr⁻¹] times `n` days is an amount [g m⁻²]; the value is the kernel
with `N = 365` because the year unit is the 365-day year. -/
@[eemt_unit_bridge] theorem annualRateToPeriod_units (R n : ℝ) :
    (Qty.of R gPerM2PerYr * Qty.of n day : Qty (Dim.massFlux + Dim.time)).valIn
      (gram / (meter * meter)) = annualRateToPeriod R n 365 := by
  rw [of_mul_of]
  simp only [Qty.valIn, Qty.of_si, Unit.mul_factor, Unit.div_factor, gPerM2PerYr, gram, meter,
    year365, day, annualRateToPeriod_real']
  field_simp

end EEMT.Time
