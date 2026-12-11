-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTVerify.Radiation.Incidence
/-!
# Daily integration (r.sun mode 2): sample times, daily irradiation, insolation time

Kernels in `EEMTKernel.RadiationDaily`: the GRASS half-step-centred first sample (SDR-030 A), the
do-while loop with the step in decimal hours (SDR-017 A), the sums of r.sun main.c:1403-1442.
Legacy: rsun's ceil first sample (`Legacy.rsunFirstSampleTime`) and the legacy pipelines' step
(`Legacy.stepHoursAsPassed`).
-/
namespace EEMT.Radiation
open Real

/-! ## Bridges -/

@[eemt_bridge] theorem firstSampleTime_real' (dt tsr : ℝ) :
    firstSampleTime dt tsr =
      if 0.5 * dt < tsr - Rounding.floor (tsr / dt) * dt then (Rounding.floor (tsr / dt) + 1.5) * dt
      else (Rounding.floor (tsr / dt) + 0.5) * dt := rfl

@[eemt_bridge] theorem firstSampleTime_real (dt tsr : ℝ) :
    firstSampleTime dt tsr =
      if 0.5 * dt < tsr - (⌊tsr / dt⌋ : ℝ) * dt then ((⌊tsr / dt⌋ : ℝ) + 1.5) * dt
      else ((⌊tsr / dt⌋ : ℝ) + 0.5) * dt := rfl

@[eemt_helper] theorem sampleTimesFrom_zero (dt tss t : ℝ) : sampleTimesFrom dt tss 0 t = [] := rfl

@[eemt_helper] theorem sampleTimesFrom_succ (dt tss t : ℝ) (f : ℕ) :
    sampleTimesFrom dt tss (f + 1) t =
      t :: (if tss < t + dt then [] else sampleTimesFrom dt tss f (t + dt)) := rfl

@[eemt_bridge] theorem sampleTimes_real' (dt tsr tss : ℝ) :
    sampleTimes dt tsr tss = sampleTimesFrom dt tss sampleFuel (firstSampleTime dt tsr) := rfl

@[eemt_bridge] theorem sampleTimes_real (dt tsr tss : ℝ) :
    sampleTimes dt tsr tss = sampleTimesFrom dt tss 100000 (firstSampleTime dt tsr) := rfl

@[eemt_helper] theorem sampleCount_eq (dt tsr tss : ℝ) : sampleCount dt tsr tss = (sampleTimes dt tsr tss).length := by
  show sumOver (fun _ => (1.0 : ℝ)) _ = _
  rw [sumOver_const]; norm_num

@[eemt_bridge] theorem dailyIrradiation_real' (dt : ℝ) (alt g : ℝ → ℝ) (ts : List ℝ) :
    dailyIrradiation dt alt g ts = sumOver (fun t => if 0.0 < alt t then dt * g t else 0.0) ts := rfl

@[eemt_bridge] theorem dailyIrradiation_real (dt : ℝ) (alt g : ℝ → ℝ) (ts : List ℝ) :
    dailyIrradiation dt alt g ts = (ts.map fun t => if 0 < alt t then dt * g t else 0).sum := by
  rw [dailyIrradiation_real', sumOver_eq, show (0.0 : ℝ) = 0 by norm_num]

@[eemt_bridge] theorem insolationTime_real' (dt : ℝ) (alt s0 vis : ℝ → ℝ) (ts : List ℝ) :
    insolationTime dt alt s0 vis ts =
      sumOver (fun t => if 0.0 < alt t ∧ 0.0 < vis t ∧ 0.0 < s0 t then dt else 0.0) ts := rfl

@[eemt_bridge] theorem insolationTime_real (dt : ℝ) (alt s0 vis : ℝ → ℝ) (ts : List ℝ) :
    insolationTime dt alt s0 vis ts =
      (ts.map fun t => if 0 < alt t ∧ 0 < vis t ∧ 0 < s0 t then dt else 0).sum := by
  rw [insolationTime_real', sumOver_eq, show (0.0 : ℝ) = 0 by norm_num]

@[eemt_bridge] theorem docSampleCount_real' (dt tsr tss : ℝ) :
    docSampleCount dt tsr tss = Rounding.ceil ((tss - tsr) / dt) := rfl
@[eemt_bridge] theorem docSampleCount_real (dt tsr tss : ℝ) :
    docSampleCount dt tsr tss = (⌈(tss - tsr) / dt⌉ : ℝ) := rfl

@[eemt_bridge] theorem stepHoursOfMinutes_real' (m : ℝ) : stepHoursOfMinutes m = m / 60.0 := rfl
@[eemt_bridge] theorem stepHoursOfMinutes_real (m : ℝ) : stepHoursOfMinutes m = m / 60 := by
  rw [stepHoursOfMinutes_real']; norm_num

/-! ## The first sample (`radiation.daily_sample_times`, SDR-030 A) -/

/-- B: for `Δt > 0`: `t_sr ≤ t₁ < t_sr + Δt`. -/
theorem firstSampleTime_bounds {dt : ℝ} (tsr : ℝ) (hdt : 0 < dt) :
    tsr ≤ firstSampleTime dt tsr ∧ firstSampleTime dt tsr < tsr + dt := by
  have h1 := Int.floor_le (tsr / dt)
  have h2 := Int.lt_floor_add_one (tsr / dt)
  set n : ℝ := (⌊tsr / dt⌋ : ℝ)
  have hlo : n * dt ≤ tsr := by rwa [le_div_iff₀ hdt] at h1
  have hhi : tsr < (n + 1) * dt := by rwa [div_lt_iff₀ hdt] at h2
  rw [firstSampleTime_real]
  split_ifs with h
  · constructor <;> nlinarith
  · constructor <;> nlinarith

/-- E: `t₁` is the least half-step mid-point `(j + 1/2) Δt`, `j ∈ ℤ`, that is `≥ t_sr`; for
`t_sr ≥ 0` its index is a natural number. -/
theorem firstSampleTime_least_midpoint {dt : ℝ} (tsr : ℝ) (hdt : 0 < dt) :
    (∃ m : ℤ, firstSampleTime dt tsr = (m + 1 / 2) * dt ∧ (0 ≤ tsr → 0 ≤ m)) ∧
      ∀ j : ℤ, tsr ≤ (j + 1 / 2) * dt → firstSampleTime dt tsr ≤ (j + 1 / 2) * dt := by
  obtain ⟨hlo, hhi⟩ := firstSampleTime_bounds tsr hdt
  have hm : ∃ m : ℤ, firstSampleTime dt tsr = (m + 1 / 2) * dt ∧ (0 ≤ tsr → 0 ≤ m) := by
    rw [firstSampleTime_real]
    split_ifs with h
    · refine ⟨⌊tsr / dt⌋ + 1, by push_cast; ring, fun ht => ?_⟩
      have : 0 ≤ ⌊tsr / dt⌋ := Int.floor_nonneg.2 (div_nonneg ht hdt.le)
      omega
    · exact ⟨⌊tsr / dt⌋, by ring, fun ht => Int.floor_nonneg.2 (div_nonneg ht hdt.le)⟩
  refine ⟨hm, fun j hj => ?_⟩
  obtain ⟨m, hmeq, -⟩ := hm
  rw [hmeq] at hlo hhi ⊢
  by_contra hlt
  rw [not_le] at hlt
  -- (j + 1/2) dt < (m + 1/2) dt, so j < m, so j ≤ m - 1, so (j + 1/2) dt ≤ (m + 1/2) dt - dt < t_sr
  have hjm : (j : ℝ) < m := by nlinarith
  have hjm' : j ≤ m - 1 := by
    have : j < m := by exact_mod_cast hjm
    omega
  have : (j : ℝ) ≤ m - 1 := by exact_mod_cast hjm'
  nlinarith

/-! ## Sample count -/

/-- The loop runs at most until one step past sunset: `L Δt ≤ max(0, t_ss - t) + Δt`. -/
theorem sampleTimesFrom_length_le {dt tss : ℝ} (hdt : 0 < dt) :
    ∀ (f : ℕ) (t : ℝ), ((sampleTimesFrom dt tss f t).length : ℝ) * dt ≤ max 0 (tss - t) + dt := by
  intro f
  induction f with
  | zero => intro t; rw [sampleTimesFrom_zero]; simp; positivity
  | succ f ih =>
    intro t
    rw [sampleTimesFrom_succ]
    by_cases h : tss < t + dt
    · rw [ite_eq_left h]; simp
    · rw [ite_eq_right h, List.length_cons]
      have := ih (t + dt)
      have hm : max 0 (tss - (t + dt)) = tss - (t + dt) := max_eq_right (by linarith [not_lt.1 h])
      have hm2 : max 0 (tss - t) = tss - t := max_eq_right (by linarith [not_lt.1 h])
      rw [hm] at this
      rw [hm2]
      push_cast
      nlinarith

/-- The loop runs at least as long as the fuel or the remaining day allows:
`L ≥ min(fuel, (t_ss - t)/Δt)`. -/
theorem sampleTimesFrom_length_ge {dt tss : ℝ} (hdt : 0 < dt) :
    ∀ (f : ℕ) (t : ℝ), min (f : ℝ) ((tss - t) / dt) ≤ ((sampleTimesFrom dt tss f t).length : ℝ) := by
  intro f
  induction f with
  | zero => intro t; rw [sampleTimesFrom_zero]; simp
  | succ f ih =>
    intro t
    rw [sampleTimesFrom_succ]
    by_cases h : tss < t + dt
    · rw [ite_eq_left h]; simp
      right
      rw [div_le_one hdt]; linarith
    · rw [ite_eq_right h, List.length_cons]
      have := ih (t + dt)
      push_cast
      have e : (tss - (t + dt)) / dt = (tss - t) / dt - 1 := by field_simp; ring
      rw [e] at this
      rcases le_total (f : ℝ) ((tss - t) / dt - 1) with h1 | h1
      · rw [min_eq_left h1] at this
        exact le_trans (min_le_left _ _) (by linarith)
      · rw [min_eq_right h1] at this
        exact le_trans (min_le_right _ _) (by linarith)

/-- B: the number `K` of samples satisfies `(K - 1) Δt ≤ max(0, t_ss - t_sr)`; for `t_ss ≥ t_sr`,
`K ≤ ⌊(t_ss - t_sr)/Δt⌋ + 1`. -/
theorem sampleCount_bound {dt : ℝ} (tsr tss : ℝ) (hdt : 0 < dt) :
    (sampleCount dt tsr tss - 1) * dt ≤ max 0 (tss - tsr) ∧
      (tsr ≤ tss → sampleCount dt tsr tss ≤ ⌊(tss - tsr) / dt⌋ + 1) := by
  have hL := sampleTimesFrom_length_le (tss := tss) hdt sampleFuel (firstSampleTime dt tsr)
  have hf := (firstSampleTime_bounds tsr hdt).1
  have hmax : max 0 (tss - firstSampleTime dt tsr) ≤ max 0 (tss - tsr) :=
    max_le_max le_rfl (by linarith)
  rw [sampleCount_eq, sampleTimes_real']
  have h1 : ((sampleTimesFrom dt tss sampleFuel (firstSampleTime dt tsr)).length - 1 : ℝ) * dt ≤
      max 0 (tss - tsr) := by nlinarith
  refine ⟨h1, fun hle => ?_⟩
  rw [max_eq_right (by linarith)] at h1
  have h2 : ((sampleTimesFrom dt tss sampleFuel (firstSampleTime dt tsr)).length - 1 : ℝ) ≤ (tss - tsr) / dt := by
    rw [le_div_iff₀ hdt]; exact h1
  have h3 : ((sampleTimesFrom dt tss sampleFuel (firstSampleTime dt tsr)).length - 1 : ℤ) ≤ ⌊(tss - tsr) / dt⌋ :=
    Int.le_floor.2 (by push_cast; exact h2)
  have h4 : (((sampleTimesFrom dt tss sampleFuel (firstSampleTime dt tsr)).length : ℤ) : ℝ) - 1 ≤
      (⌊(tss - tsr) / dt⌋ : ℝ) := by exact_mod_cast h3
  push_cast at h4
  linarith

/-- L: with the legacy `step = 15` read as hours, `0 ≤ t_sr ≤ 7.5` and `t_ss < 22.5`, there is
exactly one sample, at 07:30 (the S1 observation). -/
theorem sampleTimes_step15 {tsr tss : ℝ} (h0 : 0 ≤ tsr) (h1 : tsr ≤ 7.5) (h2 : tss < 22.5) :
    sampleTimes 15 tsr tss = [7.5] := by
  have hfl : ⌊tsr / 15⌋ = 0 := by
    rw [Int.floor_eq_zero_iff]; constructor
    · positivity
    · rw [div_lt_one (by norm_num)]; linarith
  have hfirst : firstSampleTime 15 tsr = 7.5 := by
    rw [firstSampleTime_real, hfl]
    push_cast
    rw [ite_eq_right (by linarith)]; norm_num
  rw [sampleTimes_real, hfirst, show (100000 : ℕ) = 99999 + 1 from rfl, sampleTimesFrom_succ,
    ite_eq_left (by linarith)]

/-! ## Step contract (SDR-017 A) -/

/-- U: `--step-minutes` to r.sun's decimal hours: the quantity `m` minutes, read in hours, is
`m / 60`; 15 minutes is 0.25 h. -/
@[eemt_unit_bridge] theorem stepHoursOfMinutes_units (m : ℝ) :
    (EEMT.Units.Qty.of m Units.minute).valIn EEMT.Units.hour = stepHoursOfMinutes m ∧
      stepHoursOfMinutes (15 : ℝ) = 0.25 := by
  refine ⟨?_, by rw [stepHoursOfMinutes_real]; norm_num⟩
  simp only [EEMT.Units.Qty.valIn, EEMT.Units.Qty.of_si, Units.minute, EEMT.Units.hour,
    stepHoursOfMinutes_real]
  ring

/-- SDR-017 A, by definition: the legacy pipelines hand r.sun the minutes value as hours
(`Legacy.stepHoursAsPassed` is the identity), a step 60 times too long. True by unfolding and
arithmetic, so a bridge, not a counted divergence; the counted consequence is
`sampleTimes_step15` (step 15 h gives one sample, at 07:30) and the legacy vectors. -/
@[eemt_bridge] theorem legacy_step_ratio (m : ℝ) :
    Legacy.stepHoursAsPassed m = 60 * stepHoursOfMinutes m := by
  show m = _
  rw [stepHoursOfMinutes_real]; ring

/-! ## CPU/CUDA first-sample rule (SDR-030 A) -/

@[eemt_bridge] theorem rsunFirstSampleTime_real (dt tsr : ℝ) :
    Legacy.rsunFirstSampleTime dt tsr = if tsr ≤ 0 then dt else (⌈tsr / dt⌉ : ℝ) * dt := by
  show (if tsr ≤ (0.0 : ℝ) then dt else Rounding.ceil (tsr / dt) * dt) = _
  rw [show (0.0 : ℝ) = 0 by norm_num]; rfl

/-- Divergence (SDR-030 A): for `t_sr > 0` the rsun CPU/CUDA rule `⌈t_sr/Δt⌉ Δt` (lib.rs:93-98)
is exactly half a step away from the GRASS rule. -/
@[eemt_divergence] theorem rsunFirstSampleTime_half_step {dt tsr : ℝ} (hdt : 0 < dt) (htsr : 0 < tsr) :
    Legacy.rsunFirstSampleTime dt tsr - firstSampleTime dt tsr = dt / 2 ∨
      Legacy.rsunFirstSampleTime dt tsr - firstSampleTime dt tsr = -(dt / 2) := by
  rw [rsunFirstSampleTime_real, ite_eq_right (not_le.2 htsr), firstSampleTime_real]
  set x := tsr / dt with hx
  have h1 := Int.floor_le x
  have h2 := Int.lt_floor_add_one x
  have htx : tsr = x * dt := by rw [hx]; field_simp
  by_cases hint : (⌊x⌋ : ℝ) = x
  · have hc : (⌈x⌉ : ℝ) = (⌊x⌋ : ℝ) := by
      have : ⌈x⌉ = ⌊x⌋ := by rw [Int.ceil_eq_iff]; constructor <;> linarith
      rw [this]
    rw [hc, ite_eq_right (not_lt.2 (by rw [htx, hint]; linarith))]
    right; ring
  · have hlt : (⌊x⌋ : ℝ) < x := lt_of_le_of_ne h1 hint
    have hc : (⌈x⌉ : ℝ) = (⌊x⌋ : ℝ) + 1 := by
      have : ⌈x⌉ = ⌊x⌋ + 1 := by
        rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith
      rw [this]; push_cast; ring
    rw [hc]
    split_ifs with h
    · right; ring
    · left; ring

/-- Divergence witness (SDR-030 A): `Δt = 1 h`, sunrise 06:24: GRASS samples first at 06:30,
rsun CPU/CUDA at 07:00. -/
@[eemt_divergence] theorem rsunFirstSampleTime_witness :
    firstSampleTime (1 : ℝ) 6.4 = 6.5 ∧ Legacy.rsunFirstSampleTime (1 : ℝ) 6.4 = 7 := by
  have hfl : ⌊(6.4 : ℝ) / 1⌋ = 6 := by rw [Int.floor_eq_iff]; norm_num
  have hcl : ⌈(6.4 : ℝ) / 1⌉ = 7 := by rw [Int.ceil_eq_iff]; norm_num
  constructor
  · rw [firstSampleTime_real, hfl]; push_cast; rw [ite_eq_right (by norm_num)]; norm_num
  · rw [rsunFirstSampleTime_real, ite_eq_right (by norm_num), hcl]; norm_num

/-! ## Daily irradiation (`radiation.daily_irradiation`) -/

/-- U (SDR-022 A): a step in hours times an irradiance in W m⁻² is an irradiation in Wh m⁻²
(`[T] · [M T⁻³] = [M T⁻²]`); the same quantity is `3600 ×` that in J m⁻² and `0.0036 ×` in
MJ m⁻². -/
@[eemt_unit_bridge] theorem dailyIrradiation_units (dt g : ℝ) (alt : ℝ → ℝ) (ts : List ℝ) :
    ((EEMT.Units.Qty.of dt EEMT.Units.hour * EEMT.Units.Qty.of g EEMT.Units.wPerM2).cast
        (d' := EEMT.Units.Dim.energyPerArea)).valIn EEMT.Units.whPerM2 = dt * g ∧
      (EEMT.Units.Qty.of (dailyIrradiation dt alt (fun _ => g) ts) EEMT.Units.whPerM2).valIn
        EEMT.Units.jPerM2 = 3600 * dailyIrradiation dt alt (fun _ => g) ts ∧
      (EEMT.Units.Qty.of (dailyIrradiation dt alt (fun _ => g) ts) EEMT.Units.whPerM2).valIn
        EEMT.Units.mjPerM2 = 0.0036 * dailyIrradiation dt alt (fun _ => g) ts := by
  refine ⟨?_, ?_, ?_⟩
  · show (dt * EEMT.Units.hour.factor * (g * EEMT.Units.wPerM2.factor)) / EEMT.Units.whPerM2.factor = _
    simp only [EEMT.Units.hour, EEMT.Units.wPerM2, EEMT.Units.whPerM2, EEMT.Units.watt, EEMT.Units.wattHour,
      EEMT.Units.meter, EEMT.Units.Unit.div_factor, EEMT.Units.Unit.mul_factor]
    field_simp
  · simp only [EEMT.Units.Qty.valIn, EEMT.Units.Qty.of_si, EEMT.Units.whPerM2, EEMT.Units.jPerM2,
      EEMT.Units.wattHour, EEMT.Units.joule, EEMT.Units.meter, EEMT.Units.Unit.div_factor,
      EEMT.Units.Unit.mul_factor]
    ring
  · simp only [EEMT.Units.Qty.valIn, EEMT.Units.Qty.of_si, EEMT.Units.whPerM2, EEMT.Units.mjPerM2,
      EEMT.Units.wattHour, EEMT.Units.megajoule, EEMT.Units.meter, EEMT.Units.Unit.div_factor,
      EEMT.Units.Unit.mul_factor]
    ring

/-- B: if `G ≥ 0` at every sample then `H_d ≥ 0`; if `G ≤ G_max` (with `G_max ≥ 0`) at every
sample then `H_d ≤ K Δt G_max ≤ (max(0, t_ss - t_sr) + Δt) G_max`. -/
theorem dailyIrradiation_bounds {dt gmax tsr tss : ℝ} {alt g : ℝ → ℝ} (hdt : 0 < dt) (hgm : 0 ≤ gmax) :
    ((∀ t ∈ sampleTimes dt tsr tss, 0 ≤ g t) → 0 ≤ dailyIrradiation dt alt g (sampleTimes dt tsr tss)) ∧
    ((∀ t ∈ sampleTimes dt tsr tss, g t ≤ gmax) →
      dailyIrradiation dt alt g (sampleTimes dt tsr tss) ≤ sampleCount dt tsr tss * dt * gmax ∧
      sampleCount dt tsr tss * dt * gmax ≤ (max 0 (tss - tsr) + dt) * gmax) := by
  refine ⟨fun hg => ?_, fun hg => ⟨?_, ?_⟩⟩
  · rw [dailyIrradiation_real']
    apply sumOver_nonneg
    intro t ht
    split_ifs
    · exact mul_nonneg hdt.le (hg t ht)
    · norm_num
  · rw [dailyIrradiation_real', sampleCount_eq, mul_assoc, ← sumOver_const]
    apply sumOver_le_sumOver
    intro t ht
    split_ifs
    · exact mul_le_mul_of_nonneg_left (hg t ht) hdt.le
    · norm_num; positivity
  · have h := (sampleCount_bound tsr tss hdt).1
    nlinarith

/-- L: one sample: `H_d = Δt G(t₁)` (if the sun is up): the integral is linear in the step (the
`step = 15` collapse). -/
theorem dailyIrradiation_single (dt t1 : ℝ) (alt g : ℝ → ℝ) :
    dailyIrradiation dt alt g [t1] = if 0 < alt t1 then dt * g t1 else 0 := by
  rw [dailyIrradiation_real]; simp

/-- E: summing `Δt (B + D + R)` per sample (rsun) equals the sum of the three component sums
(GRASS), in exact arithmetic. -/
theorem dailyIrradiation_add (dt : ℝ) (alt b d r : ℝ → ℝ) (ts : List ℝ) :
    dailyIrradiation dt alt (fun t => b t + d t + r t) ts =
      dailyIrradiation dt alt b ts + dailyIrradiation dt alt d ts + dailyIrradiation dt alt r ts := by
  simp only [dailyIrradiation_real]
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    split_ifs <;> ring

/-! ## Insolation time (`radiation.insolation_time`, SDR-033 A) -/

/-- W: the insolation time is a whole number of steps: `t_ins = n Δt` with `n ≤ K`. -/
theorem insolationTime_steps (dt : ℝ) (alt s0 vis : ℝ → ℝ) (ts : List ℝ) :
    ∃ n : ℕ, n ≤ ts.length ∧ insolationTime dt alt s0 vis ts = n * dt := by
  rw [insolationTime_real]
  induction ts with
  | nil => exact ⟨0, le_rfl, by simp⟩
  | cons t ts ih =>
    obtain ⟨n, hn, he⟩ := ih
    simp only [List.map_cons, List.sum_cons, he, List.length_cons]
    split_ifs
    · exact ⟨n + 1, by omega, by push_cast; ring⟩
    · exact ⟨n, by omega, by ring⟩

/-- B (SDR-033 A): `0 ≤ t_ins ≤ K Δt ≤ max(0, t_ss - t_sr) + Δt`: one step more than the day
length, not the day length. -/
theorem insolationTime_bounds {dt tsr tss : ℝ} (alt s0 vis : ℝ → ℝ) (hdt : 0 < dt) :
    0 ≤ insolationTime dt alt s0 vis (sampleTimes dt tsr tss) ∧
      insolationTime dt alt s0 vis (sampleTimes dt tsr tss) ≤ sampleCount dt tsr tss * dt ∧
      sampleCount dt tsr tss * dt ≤ max 0 (tss - tsr) + dt := by
  obtain ⟨n, hn, he⟩ := insolationTime_steps dt alt s0 vis (sampleTimes dt tsr tss)
  have hb := (sampleCount_bound tsr tss hdt).1
  rw [sampleCount_eq] at hb
  rw [he, sampleCount_eq]
  refine ⟨by positivity, ?_, by nlinarith⟩
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hdt.le

/-- L: no cast shadow and every sample lit (`h₀ > 0`, `s₀ > 0`): `t_ins = K Δt`. -/
theorem insolationTime_all_lit (dt : ℝ) {alt s0 vis : ℝ → ℝ} (ts : List ℝ)
    (h : ∀ t ∈ ts, 0 < alt t ∧ 0 < vis t ∧ 0 < s0 t) :
    insolationTime dt alt s0 vis ts = ts.length * dt := by
  rw [insolationTime_real]
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [ite_eq_left (h t (by simp)), ih (fun x hx => h x (by simp [hx]))]
    push_cast; ring

/-- The two samples of the witness day (`Δt = 1 h`, sunrise 06:24, sunset 07:36). -/
theorem sampleTimes_witness : sampleTimes (1 : ℝ) 6.4 7.6 = [6.5, 7.5] := by
  have h := rsunFirstSampleTime_witness.1
  rw [sampleTimes_real, h, show (100000 : ℕ) = 99998 + 1 + 1 from rfl, sampleTimesFrom_succ,
    ite_eq_right (by norm_num), sampleTimesFrom_succ, ite_eq_left (by norm_num)]
  norm_num

/-- Divergence (SDR-033 A): the documented `t_ins ≤ day length`
(docs/algorithms/rsun-rust-implementation.md:104, legacy Lean) is false: a 1.2 h day lit
throughout gives `t_ins = 2 h` at `Δt = 1 h`. -/
@[eemt_divergence] theorem insolationTime_exceeds_day_length :
    insolationTime (1 : ℝ) (fun _ => 1) (fun _ => 1) (fun _ => 1) (sampleTimes 1 6.4 7.6) = 2 ∧
      (7.6 : ℝ) - 6.4 < 2 := by
  rw [sampleTimes_witness, insolationTime_all_lit 1 _ (fun _ _ => ⟨one_pos, one_pos, one_pos⟩)]
  constructor <;> norm_num

/-! ## Documented sample count (`radiation.doc_sample_count`) -/

/-- B (restated: the kernel's loop carries a fuel of 100000 samples, so the statement assumes
`(t_ss - t_sr)/Δt ≤ 99999`, true for every step ≥ 0.00025 h): for `t_ss ≥ t_sr` the r.sun count
`K` and `⌈(t_ss - t_sr)/Δt⌉` differ by at most 1. -/
theorem docSampleCount_close {dt tsr tss : ℝ} (hdt : 0 < dt) (hle : tsr ≤ tss)
    (hfuel : (tss - tsr) / dt ≤ 99999) :
    |sampleCount dt tsr tss - docSampleCount dt tsr tss| ≤ 1 := by
  obtain ⟨-, hup⟩ := sampleCount_bound tsr tss hdt
  have hup := hup hle
  have hfl := Int.floor_le_ceil ((tss - tsr) / dt)
  have hfl' : (⌊(tss - tsr) / dt⌋ : ℝ) ≤ (⌈(tss - tsr) / dt⌉ : ℝ) := by exact_mod_cast hfl
  -- lower bound
  obtain ⟨hlo1, hlo2⟩ := firstSampleTime_bounds tsr hdt
  have hge := sampleTimesFrom_length_ge (tss := tss) hdt sampleFuel (firstSampleTime dt tsr)
  have hK : sampleCount dt tsr tss = ((sampleTimesFrom dt tss sampleFuel (firstSampleTime dt tsr)).length : ℝ) := by
    rw [sampleCount_eq, sampleTimes_real']
  have hx1 : (tss - tsr) / dt - 1 < (tss - firstSampleTime dt tsr) / dt := by
    rw [show (tss - tsr) / dt - 1 = (tss - tsr - dt) / dt by field_simp]
    exact div_lt_div_of_pos_right (by linarith) hdt
  have hfuelR : ((sampleFuel : ℕ) : ℝ) = 100000 := by norm_num [sampleFuel]
  have hlow : (tss - tsr) / dt - 1 < sampleCount dt tsr tss := by
    rw [hK]
    rcases le_total ((sampleFuel : ℕ) : ℝ) ((tss - firstSampleTime dt tsr) / dt) with h | h
    · rw [min_eq_left h, hfuelR] at hge; linarith
    · rw [min_eq_right h] at hge; linarith
  have hceil : (⌈(tss - tsr) / dt⌉ : ℝ) - 1 ≤ sampleCount dt tsr tss := by
    have hc := Int.ceil_lt_add_one ((tss - tsr) / dt)
    -- K is a natural number greater than x - 1, hence at least ⌈x⌉ - 1
    rw [hK] at hlow ⊢
    set K := (sampleTimesFrom dt tss sampleFuel (firstSampleTime dt tsr)).length
    have : ⌈(tss - tsr) / dt - 1⌉ ≤ (K : ℤ) := Int.ceil_le.2 (by exact_mod_cast hlow.le)
    rw [Int.ceil_sub_one] at this
    have : ((⌈(tss - tsr) / dt⌉ - 1 : ℤ) : ℝ) ≤ ((K : ℤ) : ℝ) := by exact_mod_cast this
    push_cast at this
    linarith
  rw [abs_le, docSampleCount_real]
  constructor <;> linarith

end EEMT.Radiation
