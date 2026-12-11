-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTVerify.Time.Aggregate
/-!
# `time` family: unit-conversion rows

Rows `time.seconds_per_period`, `time.period_total_to_flux`, `time.flux_to_period_energy`,
`time.power_time_energy`, `time.step_minutes_to_hours`, `time.wh_to_j`, `time.j_to_mj`,
`time.wh_to_mj`, `time.depth_to_areal_mass`, `time.mm_to_m`, `time.cm_to_mm`, `time.g_to_kg`,
`time.celsius_to_kelvin`, `time.daymet_dayl_hours`, `time.depth_per_period_to_rate`.

Each unit bridge reads the kernel's input as a `Qty` in its unit and states that the kernel's
output is the value of the resulting quantity in the output unit; the dimension of the result is
fixed by the `Qty` arithmetic, so a rate cannot be added to an amount. Statements are exact over
ℝ; nothing here bounds a Float evaluation (a kernel with one or two correctly rounded operations
is reproduced bit for bit by any IEEE-754 implementation that evaluates the same expression in
the same order, which the reference vectors check). For kernels without a decimal literal the
two bridges coincide.
-/
namespace EEMT.Time
open EEMT.Units

/-! ## `time.j_to_mj` -/

@[eemt_bridge] theorem jToMJ_real' (x : ℝ) : jToMJ x = x / 1000000.0 := rfl
@[eemt_bridge] theorem jToMJ_real (x : ℝ) : jToMJ x = x / 1000000 := by
  rw [jToMJ_real']; norm_num

/-- Converting a sum equals summing the converted components (EEMT = E_BIO + E_PPT in J or MJ). -/
theorem jToMJ_add (a b : ℝ) : jToMJ (a + b) = jToMJ a + jToMJ b := by
  simp only [jToMJ_real]; ring

/-- M: strictly increasing, and 0 J is 0 MJ. -/
theorem jToMJ_strictMono : StrictMono (jToMJ : ℝ → ℝ) ∧ jToMJ (0 : ℝ) = 0 := by
  refine ⟨fun a b h => ?_, by rw [jToMJ_real]; norm_num⟩
  simp only [jToMJ_real]; linarith

@[eemt_bridge] theorem Legacy.jToMJTwice_real (x : ℝ) :
    Legacy.jToMJTwice x = x / 1000000 / 1000000 := by
  show x / (1000000.0 : ℝ) / 1000000.0 = _; norm_num

/-- Legacy (SDR-040, scripts/eemt_smoke_test.py:962 in daily mode): dividing by `10^6` twice
gives `jToMJ x / 10^6`, which differs from `jToMJ x` for every `x ≠ 0` (over ℝ; in binary64 the
two agree on subnormal inputs that both flush to 0). -/
@[eemt_divergence] theorem jToMJ_not_idempotent (x : ℝ) (hx : x ≠ 0) :
    Legacy.jToMJTwice x = jToMJ x / 1000000 ∧ Legacy.jToMJTwice x ≠ jToMJ x := by
  rw [Legacy.jToMJTwice_real, jToMJ_real]
  refine ⟨rfl, fun h => hx ?_⟩
  field_simp at h
  linarith

/-- U: mega = 10^6 (SI Brochure Table 7); J m⁻² in MJ m⁻², same dimension. -/
@[eemt_unit_bridge] theorem jToMJ_units (x : ℝ) : (Qty.of x jPerM2).valIn mjPerM2 = jToMJ x := by
  simp only [Qty.valIn, Qty.of_si, jPerM2, mjPerM2, joule, megajoule, meter, Unit.div_factor,
    Unit.mul_factor, jToMJ_real]
  ring

/-! ## `time.seconds_per_period` -/

@[eemt_bridge] theorem secondsPerDays_real' (n : ℝ) : secondsPerDays n = 86400.0 * n := rfl
@[eemt_bridge] theorem secondsPerDays_real (n : ℝ) : secondsPerDays n = 86400 * n := by
  rw [secondsPerDays_real']; norm_num

/-- L: a 365-day year is 31 536 000 s; a day is 24 × 3600 s. -/
theorem secondsPerYear365 : secondsPerDays (365 : ℝ) = 31536000 ∧ (24 : ℝ) * 3600 = 86400 := by
  rw [secondsPerDays_real]; norm_num

/-- L: a 366-day year is 31 622 400 s, 366/365 of the 365-day year. -/
theorem secondsPerYear366 :
    secondsPerDays (366 : ℝ) = 31622400 ∧ secondsPerDays (366 : ℝ) / secondsPerDays 365 = 366 / 365 := by
  simp only [secondsPerDays_real]; norm_num

/-- The month durations of each calendar sum to the year's duration. -/
theorem secondsPerMonth_sum (c : Cal) :
    ((List.range' 1 12).map fun m => secondsPerDays (monthDays c m : ℝ)).sum =
      secondsPerDays (daysInYearN c : ℝ) := by
  simp only [secondsPerDays_real]
  rw [List.sum_map_mul_left, sum_monthDays_real]

/-- Legacy (SDR-023, docs/workflows/index.md:160,452,708): twelve 30.4-day months are 364.8 d,
not a 365-day year. -/
@[eemt_divergence] theorem averageMonth_304 :
    (12 : ℝ) * 30.4 = 364.8 ∧ 12 * secondsPerDays (30.4 : ℝ) ≠ secondsPerDays 365 := by
  simp only [secondsPerDays_real]; norm_num

/-- M: strictly increasing. -/
theorem secondsPerDays_strictMono : StrictMono (secondsPerDays : ℝ → ℝ) := by
  intro a b h; simp only [secondsPerDays_real]; linarith

/-- U: `n` days in seconds (SI Brochure Table 8). -/
@[eemt_unit_bridge] theorem secondsPerDays_units (n : ℝ) :
    (Qty.of n day).valIn second = secondsPerDays n := by
  simp only [Qty.valIn, Qty.of_si, day, second, secondsPerDays_real]; ring

/-! ## `time.period_total_to_flux` -/

@[eemt_bridge] theorem periodTotalToFlux_real' (X n : ℝ) :
    periodTotalToFlux X n = X / secondsPerDays n := rfl
@[eemt_bridge] theorem periodTotalToFlux_real (X n : ℝ) :
    periodTotalToFlux X n = X / (86400 * n) := by
  rw [periodTotalToFlux_real', secondsPerDays_real]

/-- W: for `n > 0` the divisor `86400 n` is positive. -/
theorem periodTotalToFlux_welldefined (n : ℝ) (hn : 0 < n) : 0 < secondsPerDays n := by
  rw [secondsPerDays_real]; positivity

/-- Round trip: flux times duration is the total (over ℝ; not claimed bit-exact in Float). -/
theorem periodTotalToFlux_roundtrip (X n : ℝ) (hn : 0 < n) :
    periodTotalToFlux X n * (86400 * n) = X := by
  rw [periodTotalToFlux_real]; field_simp

/-- The annual mean flux is the duration-weighted mean of the monthly fluxes. -/
theorem annualFlux_eq_weighted_monthly (c : Cal) (X : ℕ → ℝ) :
    periodTotalToFlux ((List.range' 1 12).map X).sum (daysInYearN c : ℝ) =
      ((List.range' 1 12).map fun m =>
        periodTotalToFlux (X m) (monthDays c m) * secondsPerDays (monthDays c m)).sum /
        secondsPerDays (daysInYearN c : ℝ) := by
  rw [periodTotalToFlux_real']
  congr 1
  refine congrArg List.sum (List.map_congr_left fun m hm => ?_)
  have hm' := List.mem_range'_1.mp hm
  have hD := monthDays_pos c m hm'.1 (by omega)
  rw [periodTotalToFlux_real', secondsPerDays_real]
  field_simp

/-- M: for `n > 0` the map `X ↦ X / (86400 n)` is strictly increasing and linear. -/
theorem periodTotalToFlux_mono (n : ℝ) (hn : 0 < n) :
    StrictMono (fun X : ℝ => periodTotalToFlux X n) ∧
      ∀ a X Y : ℝ, periodTotalToFlux (a * X + Y) n = a * periodTotalToFlux X n + periodTotalToFlux Y n := by
  refine ⟨fun X Y h => ?_, fun a X Y => ?_⟩
  · simp only [periodTotalToFlux_real]; exact div_lt_div_of_pos_right h (by positivity)
  · simp only [periodTotalToFlux_real]; ring

/-- U: kg m⁻² over `n` days is a mass flux in kg m⁻² s⁻¹. -/
@[eemt_unit_bridge] theorem periodTotalToFlux_units (X n : ℝ) :
    (Qty.of X kgPerM2 / Qty.of n day : Qty (Dim.arealMass - Dim.time)).valIn (kgPerM2 / second) =
      periodTotalToFlux X n := by
  rw [of_div_of]
  simp only [Qty.valIn, Qty.of_si, Unit.div_factor, Unit.mul_factor, kgPerM2, kilogram, meter,
    day, second, periodTotalToFlux_real]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · field_simp

/-- Legacy (SDR-023, docs/workflows/index.md:452; merged record `npp_eemt.month_flux_30_4`): the
fixed 30.4-day month gives the canonical flux of a `D`-day month times `D / 30.4`; for a non-zero
total the two agree iff `D = 30.4`, and no month of any table has 30.4 days. -/
@[eemt_divergence] theorem monthFlux304_ratio :
    (∀ X D : ℝ, D ≠ 0 → Legacy.monthFlux304 X = periodTotalToFlux X D * (D / 30.4)) ∧
      (∀ X D : ℝ, X ≠ 0 → D ≠ 0 → (Legacy.monthFlux304 X = periodTotalToFlux X D ↔ D = 30.4)) ∧
      ∀ c m, 1 ≤ m → m ≤ 12 → (monthDays c m : ℝ) ≠ 30.4 := by
  have hl : ∀ X : ℝ, Legacy.monthFlux304 X = X / (30.4 * 24 * 3600) := fun X => by
    show X / ((30.4 : ℝ) * 24.0 * 3600.0) = _; norm_num
  refine ⟨fun X D hD => ?_, fun X D hX hD => ?_, fun c m _ _ => ?_⟩
  · rw [hl, periodTotalToFlux_real]; field_simp; ring
  · rw [hl, periodTotalToFlux_real]
    constructor
    · intro h
      rw [div_eq_div_iff (by norm_num) (by positivity)] at h
      have : X * (86400 * D - 30.4 * 24 * 3600) = 0 := by linarith
      rcases mul_eq_zero.mp this with h0 | h0
      · exact absurd h0 hX
      · linarith
    · intro h; rw [h]; norm_num
  · rw [monthDays_real]
    intro h
    have h2 : (monthDaysN c m : ℝ) * 5 = 152 := by rw [h]; norm_num
    have h3 : monthDaysN c m * 5 = 152 := by exact_mod_cast h2
    omega

/-! ## `time.flux_to_period_energy` -/

@[eemt_bridge] theorem fluxToPeriodEnergyMJ_real' (Φ n : ℝ) :
    fluxToPeriodEnergyMJ Φ n = jToMJ (Φ * secondsPerDays n) := rfl
@[eemt_bridge] theorem fluxToPeriodEnergyMJ_real (Φ n : ℝ) :
    fluxToPeriodEnergyMJ Φ n = Φ * (86400 * n) / 1000000 := by
  rw [fluxToPeriodEnergyMJ_real', jToMJ_real, secondsPerDays_real]

/-- L: 1 W m⁻² sustained for a 365-day year is 31.536 MJ m⁻² yr⁻¹. -/
theorem wm2_to_mjm2yr_365 :
    (∀ Φ : ℝ, fluxToPeriodEnergyMJ Φ 365 = 31.536 * Φ) ∧ fluxToPeriodEnergyMJ (1 : ℝ) 365 = 31.536 := by
  refine ⟨fun Φ => ?_, ?_⟩ <;> rw [fluxToPeriodEnergyMJ_real] <;> ring

/-- SDR-023 A month form: `E_m = 0.0864 D_m Φ`. -/
theorem fluxToPeriodEnergyMJ_month (Φ D : ℝ) : fluxToPeriodEnergyMJ Φ D = 0.0864 * D * Φ := by
  rw [fluxToPeriodEnergyMJ_real]; ring

/-- L: for a 366-day year the factor is 31.6224, 366/365 of 31.536. -/
theorem wm2_to_mjm2yr_366 :
    (∀ Φ : ℝ, fluxToPeriodEnergyMJ Φ 366 = 31.6224 * Φ) ∧ (31.6224 : ℝ) / 31.536 = 366 / 365 := by
  refine ⟨fun Φ => ?_, by norm_num⟩
  rw [fluxToPeriodEnergyMJ_real]; ring

/-- The Julian-year alternative (SDR-023 option B, Adams et al. 2004 Table B.1): 31.5576, a
factor 365.25/365 above the approved 365-day value. -/
theorem julianYear_factor :
    (∀ Φ : ℝ, fluxToPeriodEnergyMJ Φ 365.25 = 31.5576 * Φ) ∧ (31.5576 : ℝ) / 31.536 = 365.25 / 365 := by
  refine ⟨fun Φ => ?_, by norm_num⟩
  rw [fluxToPeriodEnergyMJ_real]; ring

/-- M: for `n > 0`, strictly increasing and linear in `Φ`, and 0 W m⁻² gives 0 MJ m⁻². -/
theorem fluxToPeriodEnergy_strictMono (n : ℝ) (hn : 0 < n) :
    StrictMono (fun Φ : ℝ => fluxToPeriodEnergyMJ Φ n) ∧ fluxToPeriodEnergyMJ 0 n = 0 ∧
      ∀ a Φ Ψ : ℝ, fluxToPeriodEnergyMJ (a * Φ + Ψ) n =
        a * fluxToPeriodEnergyMJ Φ n + fluxToPeriodEnergyMJ Ψ n := by
  refine ⟨fun Φ Ψ h => ?_, by rw [fluxToPeriodEnergyMJ_real]; ring, fun a Φ Ψ => ?_⟩
  · simp only [fluxToPeriodEnergyMJ_real]
    have : 0 < 86400 * n := by positivity
    nlinarith
  · simp only [fluxToPeriodEnergyMJ_real]; ring

/-- `Φ = E · 10^6 / (86400 n)` inverts the map for `n > 0` (over ℝ). -/
theorem fluxToPeriodEnergy_inverse (n : ℝ) (hn : 0 < n) :
    (∀ E : ℝ, fluxToPeriodEnergyMJ (E * 1000000 / (86400 * n)) n = E) ∧
      ∀ Φ : ℝ, fluxToPeriodEnergyMJ Φ n * 1000000 / (86400 * n) = Φ := by
  constructor <;> intro x <;> rw [fluxToPeriodEnergyMJ_real] <;> field_simp

/-- The monthly energies add up to the energy of the duration-weighted mean flux over the year. -/
theorem fluxToPeriodEnergy_additive (c : Cal) (Φ : ℕ → ℝ) :
    ((List.range' 1 12).map fun m => fluxToPeriodEnergyMJ (Φ m) (monthDays c m)).sum =
      fluxToPeriodEnergyMJ (annualMeanWeighted c Φ) (daysInYearN c : ℝ) := by
  have hN := (daysInYear_pos c).ne'
  rw [fluxToPeriodEnergyMJ_real, annualMeanWeighted_real]
  have e : ∀ m ∈ List.range' 1 12, fluxToPeriodEnergyMJ (Φ m) (monthDays c m) =
      (86400 / 1000000 : ℝ) * ((monthDaysN c m : ℝ) * Φ m) := by
    intro m _; rw [fluxToPeriodEnergyMJ_real, monthDays_real]; ring
  rw [List.map_congr_left e, List.sum_map_mul_left]
  field_simp

/-- L: 70 MJ m⁻² yr⁻¹ (365-day year) is `70 / 31.536` W m⁻², between 2.2196 and 2.2197. -/
theorem eemt_threshold_wm2 :
    fluxToPeriodEnergyMJ (70 / 31.536 : ℝ) 365 = 70 ∧
      (2.2196 : ℝ) < 70 / 31.536 ∧ (70 : ℝ) / 31.536 < 2.2197 := by
  refine ⟨?_, by norm_num, by norm_num⟩
  rw [fluxToPeriodEnergyMJ_real]; norm_num

/-- U: W m⁻² times `n` days is an energy per area; its value in MJ m⁻² is the kernel. -/
@[eemt_unit_bridge] theorem fluxToPeriodEnergy_units (Φ n : ℝ) :
    (Qty.of Φ wPerM2 * Qty.of n day : Qty (Dim.energyFlux + Dim.time)).valIn mjPerM2 =
      fluxToPeriodEnergyMJ Φ n := by
  rw [of_mul_of]
  simp only [Qty.valIn, Qty.of_si, Unit.mul_factor, Unit.div_factor, wPerM2, mjPerM2, watt,
    megajoule, meter, day, fluxToPeriodEnergyMJ_real]
  ring

/-- U (merged record `npp_eemt.w_to_mj`): a flux in W m⁻² read as a rate in MJ m⁻² per 365-day
year (`energyFlux = energyPerArea − time`, checked by `decide` in `Qty.cast`) is the kernel at
`n = 365`, i.e. `31.536 Φ`; 1 W m⁻² is exactly 31.536 MJ m⁻² yr⁻¹. -/
@[eemt_unit_bridge] theorem wm2_in_mjm2yr_units (Φ : ℝ) :
    ((Qty.of Φ wPerM2).cast : Qty (Dim.energyPerArea - Dim.time)).valIn (mjPerM2 / year365) =
        fluxToPeriodEnergyMJ Φ 365 ∧
      ((Qty.of 1 wPerM2).cast : Qty (Dim.energyPerArea - Dim.time)).valIn (mjPerM2 / year365) =
        31.536 := by
  have key : ∀ x : ℝ, ((Qty.of x wPerM2).cast : Qty (Dim.energyPerArea - Dim.time)).valIn
      (mjPerM2 / year365) = fluxToPeriodEnergyMJ x 365 := fun x => by
    simp only [Qty.cast, Qty.valIn, Qty.of_si, Unit.div_factor, Unit.mul_factor, wPerM2, mjPerM2,
      watt, megajoule, meter, year365, fluxToPeriodEnergyMJ_real]
    ring
  exact ⟨key Φ, by rw [key, fluxToPeriodEnergyMJ_real]; norm_num⟩

/-! ## `time.step_minutes_to_hours` -/

@[eemt_bridge] theorem stepMinutesToHours_real' (s : ℝ) : stepMinutesToHours s = s / 60.0 := rfl
@[eemt_bridge] theorem stepMinutesToHours_real (s : ℝ) : stepMinutesToHours s = s / 60 := by
  rw [stepMinutesToHours_real']; norm_num

/-- L: 15 min = 0.25 h, 30 min = 0.5 h, 60 min = 1 h. -/
theorem stepMinutesToHours_15 :
    stepMinutesToHours (15 : ℝ) = 0.25 ∧ stepMinutesToHours (30 : ℝ) = 0.5 ∧
      stepMinutesToHours (60 : ℝ) = 1 := by
  simp only [stepMinutesToHours_real]; norm_num

/-- B: the step contract 1..60 min gives 1/60..1 h. -/
theorem stepMinutesToHours_range (s : ℝ) (h1 : 1 ≤ s) (h2 : s ≤ 60) :
    1 / 60 ≤ stepMinutesToHours s ∧ stepMinutesToHours s ≤ 1 := by
  rw [stepMinutesToHours_real]; constructor <;> linarith

/-- M: strictly increasing. -/
theorem stepMinutesToHours_strictMono : StrictMono (stepMinutesToHours : ℝ → ℝ) := by
  intro a b h; simp only [stepMinutesToHours_real]; linarith

/-- Legacy (SDR-017): handing minutes to r.sun as decimal hours is 60 times the canonical step. -/
@[eemt_divergence] theorem legacyStep_factor_60 (s : ℝ) :
    Legacy.stepAsHours s = 60 * stepMinutesToHours s := by
  rw [stepMinutesToHours_real]; show s = _; ring

/-- U: `s` minutes in hours (1 h = 60 min = 3600 s, SI Brochure Table 8). -/
@[eemt_unit_bridge] theorem stepMinutesToHours_units (s : ℝ) :
    (Qty.of s minute).valIn hour = stepMinutesToHours s := by
  simp only [Qty.valIn, Qty.of_si, minute, hour, stepMinutesToHours_real]; ring

/-! ## `time.wh_to_j` -/

@[eemt_bridge] theorem whToJ_real' (x : ℝ) : whToJ x = 3600.0 * x := rfl
@[eemt_bridge] theorem whToJ_real (x : ℝ) : whToJ x = 3600 * x := by
  rw [whToJ_real']; norm_num

/-- M: strictly increasing, linear, 0 ↦ 0. -/
theorem whToJ_strictMono :
    StrictMono (whToJ : ℝ → ℝ) ∧ whToJ (0 : ℝ) = 0 ∧ ∀ a x y : ℝ, whToJ (a * x + y) = a * whToJ x + whToJ y := by
  refine ⟨fun a b h => ?_, by rw [whToJ_real]; ring, fun a x y => ?_⟩
  · simp only [whToJ_real]; linarith
  · simp only [whToJ_real]; ring

/-- `(3600 x) / 3600 = x`. -/
theorem whToJ_inverse (x : ℝ) : whToJ x / 3600 = x := by rw [whToJ_real]; ring

/-- U: 1 Wh m⁻² = 3600 J m⁻², and 1 W for one hour is 3600 J. -/
@[eemt_unit_bridge] theorem whToJ_units (x : ℝ) :
    (Qty.of x whPerM2).valIn jPerM2 = whToJ x ∧
      (Qty.of x watt * Qty.of 1 hour : Qty (Dim.power + Dim.time)).valIn joule = whToJ x := by
  constructor
  · simp only [Qty.valIn, Qty.of_si, whPerM2, jPerM2, wattHour, joule, meter, Unit.div_factor,
      Unit.mul_factor, whToJ_real]; ring
  · rw [of_mul_of]
    simp only [Qty.valIn, Qty.of_si, Unit.mul_factor, watt, hour, joule, whToJ_real]; ring

/-! ## `time.wh_to_mj` -/

@[eemt_bridge] theorem whToMJ_real' (x : ℝ) : whToMJ x = 0.0036 * x := rfl
@[eemt_bridge] theorem whToMJ_real (x : ℝ) : whToMJ x = 36 / 10000 * x := by
  rw [whToMJ_real']; norm_num

/-- Documented = implemented: the one-step factor 0.0036 equals the composition Wh → J → MJ. -/
theorem whToMJ_eq_comp (x : ℝ) : whToMJ x = jToMJ (whToJ x) := by
  rw [whToMJ_real, jToMJ_real, whToJ_real]; ring

/-- M: strictly increasing. -/
theorem whToMJ_strictMono : StrictMono (whToMJ : ℝ → ℝ) := by
  intro a b h; simp only [whToMJ_real]; linarith

/-- U: 1 Wh m⁻² = 0.0036 MJ m⁻². -/
@[eemt_unit_bridge] theorem whToMJ_units (x : ℝ) : (Qty.of x whPerM2).valIn mjPerM2 = whToMJ x := by
  simp only [Qty.valIn, Qty.of_si, whPerM2, mjPerM2, wattHour, megajoule, meter, Unit.div_factor,
    Unit.mul_factor, whToMJ_real]
  ring

/-! ## `time.power_time_energy` -/

@[eemt_bridge] theorem stepEnergyWh_real' (Φ dt : ℝ) : stepEnergyWh Φ dt = Φ * dt := rfl
@[eemt_bridge] theorem stepEnergyWh_real (Φ dt : ℝ) : stepEnergyWh Φ dt = Φ * dt :=
  stepEnergyWh_real' Φ dt

/-- Documented = implemented: docs/algorithms/solar-radiation.md:170-172 accumulates
`Φ · (s · 60)` J m⁻² and returns `/ 3600` Wh m⁻²; that is the kernel at `Δt = s / 60` h. -/
theorem stepEnergy_doc_eq_impl (Φ s : ℝ) :
    Doc.stepEnergyJThenWh Φ s = stepEnergyWh Φ (stepMinutesToHours s) := by
  rw [stepEnergyWh_real, stepMinutesToHours_real]
  show Φ * (s * (60.0 : ℝ)) / 3600.0 = _
  norm_num; ring

/-- B: non-negative irradiance and step give non-negative energy. -/
theorem stepEnergyWh_nonneg (Φ dt : ℝ) (hΦ : 0 ≤ Φ) (hdt : 0 ≤ dt) : 0 ≤ stepEnergyWh Φ dt := by
  rw [stepEnergyWh_real]; positivity

/-- M: strictly increasing in `Φ` for `Δt > 0`; monotone in `Δt` for `Φ ≥ 0`. -/
theorem stepEnergyWh_mono :
    (∀ dt : ℝ, 0 < dt → StrictMono fun Φ : ℝ => stepEnergyWh Φ dt) ∧
      ∀ Φ : ℝ, 0 ≤ Φ → Monotone fun dt : ℝ => stepEnergyWh Φ dt := by
  refine ⟨fun dt hdt a b h => ?_, fun Φ hΦ a b h => ?_⟩
  · simp only [stepEnergyWh_real]; nlinarith
  · simp only [stepEnergyWh_real]; nlinarith

/-- U: W m⁻² times hours is Wh m⁻² (an energy per area, not a flux), and 3600 J m⁻² per Wh m⁻². -/
@[eemt_unit_bridge] theorem stepEnergy_units (Φ dt : ℝ) :
    (Qty.of Φ wPerM2 * Qty.of dt hour : Qty (Dim.energyFlux + Dim.time)).valIn whPerM2 =
        stepEnergyWh Φ dt ∧
      (Qty.of Φ wPerM2 * Qty.of dt hour : Qty (Dim.energyFlux + Dim.time)).valIn jPerM2 =
        whToJ (stepEnergyWh Φ dt) := by
  rw [of_mul_of]
  constructor
  · simp only [Qty.valIn, Qty.of_si, Unit.mul_factor, Unit.div_factor, wPerM2, whPerM2, watt,
      wattHour, meter, hour, stepEnergyWh_real]
    field_simp
  · simp only [Qty.valIn, Qty.of_si, Unit.mul_factor, Unit.div_factor, wPerM2, jPerM2, watt,
      joule, meter, hour, stepEnergyWh_real, whToJ_real]
    ring

/-! ## `time.mm_to_m` -/

@[eemt_bridge] theorem mmToM_real' (h : ℝ) : mmToM h = h / 1000.0 := rfl
@[eemt_bridge] theorem mmToM_real (h : ℝ) : mmToM h = h / 1000 := by rw [mmToM_real']; norm_num

/-- `(h / 1000) · 1000 = h`. -/
theorem mmToM_inverse (h : ℝ) : mmToM h * 1000 = h := by rw [mmToM_real]; ring

/-- M: strictly increasing. -/
theorem mmToM_strictMono : StrictMono (mmToM : ℝ → ℝ) := by
  intro a b h; simp only [mmToM_real]; linarith

/-- U: milli = 10⁻³ (SI Brochure Table 7). -/
@[eemt_unit_bridge] theorem mmToM_units (h : ℝ) : (Qty.of h millimeter).valIn meter = mmToM h := by
  simp only [Qty.valIn, Qty.of_si, millimeter, meter, mmToM_real]; ring

/-! ## `time.depth_to_areal_mass` -/

@[eemt_bridge] theorem depthMmToArealMass_real' (rho h : ℝ) :
    depthMmToArealMass rho h = rho * mmToM h := rfl
@[eemt_bridge] theorem depthMmToArealMass_real (rho h : ℝ) :
    depthMmToArealMass rho h = rho * h / 1000 := by
  rw [depthMmToArealMass_real', mmToM_real]; ring

/-- L (SDR-038 A): at `ρ_w = 1000 kg m⁻³` the value in kg m⁻² equals the depth in mm. -/
theorem depthMm_eq_kg_at_1000 (h : ℝ) : depthMmToArealMass 1000 h = h := by
  rw [depthMmToArealMass_real]; ring

/-- M: for `ρ > 0`, strictly increasing and linear in the depth. -/
theorem depthMmToArealMass_strictMono (rho : ℝ) (hr : 0 < rho) :
    StrictMono (fun h : ℝ => depthMmToArealMass rho h) ∧
      ∀ a h g : ℝ, depthMmToArealMass rho (a * h + g) =
        a * depthMmToArealMass rho h + depthMmToArealMass rho g := by
  refine ⟨fun a b hab => ?_, fun a h g => ?_⟩
  · simp only [depthMmToArealMass_real]; nlinarith
  · simp only [depthMmToArealMass_real]; ring

/-- B: the error of the 1000 kg m⁻³ convention is `|ρ − 1000| / 1000` relative. -/
theorem depthMm_density_sensitivity (rho h : ℝ) :
    |depthMmToArealMass rho h - h| = |rho - 1000| / 1000 * |h| := by
  rw [depthMmToArealMass_real]
  rw [show rho * h / 1000 - h = (rho - 1000) / 1000 * h by ring, abs_mul, abs_div]
  norm_num

/-! The v4.16.0 Lean `ePpt`, transcribed from lean4-verification at master `1bc6e9d`
(`EEMTVerify/EEMT/EPpt.lean:33-38`, `EEMTVerify/Foundation/Constants.lean:43,46`). It was a
noncomputable definition over ℝ with `P_eff` in m yr⁻¹ (EPpt.lean:23), so it is transcribed over ℝ
here, as written there. -/
namespace Doc
/-- `Constants.rhoWater := 1000.0` (Constants.lean:43, v4.16.0). -/
noncomputable def rhoWaterV416 : ℝ := 1000.0
/-- `Constants.cWater := 4180.0` (Constants.lean:46, v4.16.0). -/
noncomputable def cWaterV416 : ℝ := 4180.0
/-- `tempDelta T (tRef := 0) := max 0 (T - tRef)` (EPpt.lean:33-34, v4.16.0). -/
noncomputable def tempDeltaV416 (T : ℝ) (tRef : ℝ := 0) : ℝ := max 0 (T - tRef)
/-- `ePpt pEff T := rhoWater * pEff * cWater * tempDelta T` (EPpt.lean:37-38, v4.16.0). -/
noncomputable def ePptV416 (pEff T : ℝ) : ℝ := rhoWaterV416 * pEff * cWaterV416 * tempDeltaV416 T
end Doc

/-- Documented = implemented: the v4.16.0 Lean `ePpt` (transcribed as `Doc.ePptV416`, `P_eff`
in metres) fed `mmToM h` equals `ρ_w · h / 1000 · c_w · ΔT` with the kernel and the units layer's
`rhoWater`, which is the pipelines' form `h · c_w · ΔT` (depth in mm used as kg m⁻²); and the
v4.16.0 constant `rhoWater` is the units layer's ρ_w. -/
theorem leanEPpt_metres_eq_pipeline_mm (h T : ℝ) :
    Doc.ePptV416 (mmToM h) T =
        depthMmToArealMass (rhoWater.valIn kgPerM3) h * Doc.cWaterV416 * Doc.tempDeltaV416 T ∧
      depthMmToArealMass (rhoWater.valIn kgPerM3) h * Doc.cWaterV416 * Doc.tempDeltaV416 T =
        h * Doc.cWaterV416 * Doc.tempDeltaV416 T ∧
      Doc.rhoWaterV416 = rhoWater.valIn kgPerM3 := by
  have hr : rhoWater.valIn kgPerM3 = 1000 := by
    simp only [rhoWater, Qty.valIn_of]
  have hd : depthMmToArealMass (rhoWater.valIn kgPerM3) h = h := by
    rw [hr]; exact depthMm_eq_kg_at_1000 h
  refine ⟨?_, by rw [hd], by rw [hr, Doc.rhoWaterV416]; norm_num⟩
  rw [Doc.ePptV416, hr, depthMmToArealMass_real', show Doc.rhoWaterV416 = 1000 by
    rw [Doc.rhoWaterV416]; norm_num]

/-- Legacy (SDR-038, docs/workflows/index.md:161 and notebook cell 14): `h / 1000` used as
kg m⁻² is the canonical value divided by 1000. -/
@[eemt_divergence] theorem legacyDocsDepth_factor_1000 (h : ℝ) :
    Legacy.docsDepthNoDensity h = depthMmToArealMass 1000 h / 1000 := by
  rw [depthMmToArealMass_real]
  show h / (1000.0 : ℝ) = _
  norm_num

/-- U: density times length is mass per area. -/
@[eemt_unit_bridge] theorem depthToArealMass_units (rho h : ℝ) :
    (Qty.of rho kgPerM3 * Qty.of h millimeter : Qty (Dim.density + Dim.length)).valIn kgPerM2 =
      depthMmToArealMass rho h := by
  rw [of_mul_of]
  simp only [Qty.valIn, Qty.of_si, Unit.mul_factor, Unit.div_factor, kgPerM3, kgPerM2, kilogram,
    meter, millimeter, depthMmToArealMass_real]
  ring

/-! ## `time.cm_to_mm` -/

@[eemt_bridge] theorem cmToMm_real' (h : ℝ) : cmToMm h = 10.0 * h := rfl
@[eemt_bridge] theorem cmToMm_real (h : ℝ) : cmToMm h = 10 * h := by rw [cmToMm_real']; norm_num

/-- `(10 h) / 10 = h`. -/
theorem cmToMm_inverse (h : ℝ) : cmToMm h / 10 = h := by rw [cmToMm_real]; ring

/-- U: centi = 10⁻², milli = 10⁻³, so 1 cm = 10 mm. -/
@[eemt_unit_bridge] theorem cmToMm_units (h : ℝ) : (Qty.of h centimeter).valIn millimeter = cmToMm h := by
  simp only [Qty.valIn, Qty.of_si, centimeter, millimeter, cmToMm_real]; ring

/-! ## `time.g_to_kg` -/

@[eemt_bridge] theorem gToKg_real' (m : ℝ) : gToKg m = m / 1000.0 := rfl
@[eemt_bridge] theorem gToKg_real (m : ℝ) : gToKg m = m / 1000 := by rw [gToKg_real']; norm_num

/-- `(m / 1000) · 1000 = m`. -/
theorem gToKg_inverse (m : ℝ) : gToKg m * 1000 = m := by rw [gToKg_real]; ring

/-- M: strictly increasing. -/
theorem gToKg_strictMono : StrictMono (gToKg : ℝ → ℝ) := by
  intro a b h; simp only [gToKg_real]; linarith

/-- U: grams in kilograms. -/
@[eemt_unit_bridge] theorem gToKg_units (m : ℝ) : (Qty.of m gram).valIn kilogram = gToKg m := by
  simp only [Qty.valIn, Qty.of_si, gram, kilogram, gToKg_real]; ring

/-- U (SDR-003 A): NPP [g m⁻² yr⁻¹] times an enthalpy [J kg⁻¹] is an energy flux whose value in
J m⁻² yr⁻¹ is `gToKg NPP · h`; the product only type-checks as `massFlux + specificEnergy`. -/
@[eemt_unit_bridge] theorem eBio_units (npp h : ℝ) :
    (Qty.of npp gPerM2PerYr * Qty.of h jPerKg : Qty (Dim.massFlux + Dim.specificEnergy)).valIn
      (jPerM2 / year365) = gToKg npp * h := by
  rw [of_mul_of]
  simp only [Qty.valIn, Qty.of_si, Unit.mul_factor, Unit.div_factor, gPerM2PerYr, jPerKg, jPerM2,
    gram, kilogram, joule, meter, year365, gToKg_real]
  field_simp

/-- Legacy (SDR-003, eemt/eemt/reemt.sh:200): the form without `/1000` gives a different number.
For NPP = 1 g m⁻² yr⁻¹ and h = 1 J kg⁻¹ the energy flux in J m⁻² yr⁻¹ is `gToKg 1 · 1` (= 1/1000),
and that is not the legacy value `1 · 1`. -/
@[eemt_divergence] theorem eBio_units_needs_1000 :
    (Qty.of 1 gPerM2PerYr * Qty.of 1 jPerKg : Qty (Dim.massFlux + Dim.specificEnergy)).valIn
        (jPerM2 / year365) = gToKg (1 : ℝ) * 1 ∧
      (Qty.of 1 gPerM2PerYr * Qty.of 1 jPerKg : Qty (Dim.massFlux + Dim.specificEnergy)).valIn
        (jPerM2 / year365) ≠ 1 * 1 := by
  refine ⟨eBio_units 1 1, ?_⟩
  rw [eBio_units, gToKg_real]; norm_num

/-! ## `time.celsius_to_kelvin` -/

@[eemt_bridge] theorem celsiusToKelvin_real' (t : ℝ) : celsiusToKelvin t = t + 273.15 := rfl
@[eemt_bridge] theorem celsiusToKelvin_real (t : ℝ) : celsiusToKelvin t = t + 27315 / 100 := by
  rw [celsiusToKelvin_real']; norm_num

/-- Temperature differences are the same number in K and in °C. -/
theorem celsiusToKelvin_diff (t1 t2 : ℝ) : celsiusToKelvin t1 - celsiusToKelvin t2 = t1 - t2 := by
  simp only [celsiusToKelvin_real]; ring

/-- Documented = implemented: `ΔT = T − T_ref` with `T_ref = 273.15 K` (VZJ p.3) is the Celsius
temperature the code uses; and the kernel equals the units layer's `AbsTemp.ofCelsius`. -/
theorem deltaT_kelvin_eq_celsius (t : ℝ) :
    celsiusToKelvin t - 273.15 = t ∧ (AbsTemp.ofCelsius t).kelvin = celsiusToKelvin t := by
  rw [celsiusToKelvin_real]; constructor
  · norm_num
  · show t + 273.15 = _; norm_num

/-- M: strictly increasing, inverted by `T − 273.15`. -/
theorem celsiusToKelvin_strictMono :
    StrictMono (celsiusToKelvin : ℝ → ℝ) ∧ ∀ t : ℝ, celsiusToKelvin t - 273.15 = t := by
  refine ⟨fun a b h => ?_, fun t => (deltaT_kelvin_eq_celsius t).1⟩
  simp only [celsiusToKelvin_real]; linarith

/-- B: positive in kelvin exactly above absolute zero. -/
theorem celsiusToKelvin_pos (t : ℝ) : 0 < celsiusToKelvin t ↔ -273.15 < t := by
  rw [celsiusToKelvin_real]; constructor <;> intro h <;> norm_num at * <;> linarith

@[eemt_bridge] theorem Legacy.docsDeltaT_real (t : ℝ) :
    Legacy.docsDeltaT t = max 0 (t - 273.15) := by
  show (if t - (273.15 : ℝ) < 0.0 then (0.0 : ℝ) else t - 273.15) = _
  split_ifs with h
  · have h' : t - 273.15 ≤ 0 := by norm_num at h ⊢; linarith
    rw [max_eq_left h']; norm_num
  · have h' : 0 ≤ t - 273.15 := by norm_num at h ⊢; linarith
    rw [max_eq_right h']

/-- Legacy (SDR-006, docs/examples/index.md:683,695): `max(0, t − 273.15)` applied to a Celsius
temperature is 0 for every `t ≤ 273.15`; for `0 < t ≤ 60 °C` the approved `ΔT = max(0, t)` is
positive while the documented form is 0. -/
@[eemt_divergence] theorem legacyDocsDeltaT_zero :
    (∀ t : ℝ, t ≤ 273.15 → Legacy.docsDeltaT t = 0) ∧
      ∀ t : ℝ, 0 < t → t ≤ 60 → Legacy.docsDeltaT t = 0 ∧ 0 < max 0 t := by
  have h0 : ∀ t : ℝ, t ≤ 273.15 → Legacy.docsDeltaT t = 0 := fun t ht => by
    rw [Legacy.docsDeltaT_real]; exact max_eq_left (by linarith)
  exact ⟨h0, fun t h1 h2 => ⟨h0 t (by linarith), lt_max_of_lt_right h1⟩⟩

/-- B: for `t ≥ −60 °C` the Hamon offset 273.2 (supplement Eq. 8) changes `1/T` by the relative
amount `0.05 / (t + 273.2) < 2.35 × 10⁻⁴` against the SI offset. -/
theorem hamonOffset_relerr (t : ℝ) (ht : -60 ≤ t) :
    |1 / (t + 273.2) - 1 / celsiusToKelvin t| * celsiusToKelvin t = 0.05 / (t + 273.2) ∧
      0.05 / (t + 273.2) < (2.35e-4 : ℝ) := by
  rw [celsiusToKelvin_real, show (273.2 : ℝ) = 1366 / 5 by norm_num,
    show (0.05 : ℝ) = 1 / 20 by norm_num]
  have h1 : 0 < t + 1366 / 5 := by linarith
  have h2 : 0 < t + 27315 / 100 := by linarith
  have h1' := h1.ne'
  have h2' := h2.ne'
  constructor
  · have e : 1 / (t + 1366 / 5) - 1 / (t + 27315 / 100) =
        -((1 / 20) / ((t + 1366 / 5) * (t + 27315 / 100))) := by
      rw [div_sub_div _ _ h1' h2', neg_div']; congr 1; ring
    rw [e, abs_neg, abs_of_pos (by positivity), div_mul_eq_mul_div,
      div_eq_div_iff (mul_ne_zero h1' h2') h1']
    ring
  · rw [div_lt_iff₀ h1]; norm_num; linarith

/-- Finding (merged record `climate.kelvin_conversion`): the offsets 273.2 and 273.16 shift the
kelvin value by the constants 0.05 and 0.01 K, a relative change below `2 × 10⁻⁴` for
`t > −20 °C`. -/
theorem kelvinOffset_variants (t : ℝ) (ht : -20 < t) :
    (t + 273.2) - celsiusToKelvin t = 0.05 ∧ (t + 273.16) - celsiusToKelvin t = 0.01 ∧
      0.05 / celsiusToKelvin t < 2e-4 ∧ 0.01 / celsiusToKelvin t < 2e-4 := by
  rw [celsiusToKelvin_real]
  have hK : 0 < t + 27315 / 100 := by linarith
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩ <;> rw [div_lt_iff₀ hK] <;> norm_num <;> linarith

@[eemt_bridge] theorem Legacy.kelvinTimes_real (t : ℝ) : Legacy.kelvinTimes t = t * 273.125 := rfl

/-- Legacy (SDR-008d, eemt/eemt/reemt.sh:177; merged record `climate.kelvin_conversion`):
multiplying the Celsius temperature by 273.125 agrees with the conversion `t + 273.15` at the
single temperature `t = 273.15 / 272.125` (about 1.0038 °C) and nowhere else. -/
@[eemt_divergence] theorem legacyKelvinTimes_iff (t : ℝ) :
    Legacy.kelvinTimes t = celsiusToKelvin t ↔ t = 273.15 / 272.125 := by
  rw [Legacy.kelvinTimes_real, celsiusToKelvin_real]
  constructor
  · intro h
    rw [eq_div_iff (by norm_num)]
    norm_num at h ⊢
    linarith
  · intro h; rw [h]; norm_num

/-! ## `time.daymet_dayl_hours` -/

@[eemt_bridge] theorem daylToHours_real' (x : ℝ) : daylToHours x = x / 3600.0 := rfl
@[eemt_bridge] theorem daylToHours_real (x : ℝ) : daylToHours x = x / 3600 := by
  rw [daylToHours_real']; norm_num

/-- B: `0 ≤ dayl ≤ 86400` gives `0 ≤ H ≤ 24` h and a day fraction in [0, 1]. -/
theorem daylToHours_bounds (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 86400) :
    0 ≤ daylToHours x ∧ daylToHours x ≤ 24 ∧ 0 ≤ x / 86400 ∧ x / 86400 ≤ 1 := by
  rw [daylToHours_real]; refine ⟨by positivity, by linarith, by positivity, by linarith⟩

/-- `(dayl / 3600) / 24 = dayl / 86400`. -/
theorem daylHours_fraction (x : ℝ) : daylToHours x / 24 = x / 86400 := by
  rw [daylToHours_real]; ring

/-- U: s d⁻¹ divided by 3600 s h⁻¹ is h d⁻¹. -/
@[eemt_unit_bridge] theorem daylToHours_units (x : ℝ) : (Qty.of x second).valIn hour = daylToHours x := by
  simp only [Qty.valIn, Qty.of_si, second, hour, daylToHours_real]; ring

/-! ## `time.depth_per_period_to_rate` -/

@[eemt_bridge] theorem depthPerPeriodToRate_real' (h n : ℝ) :
    depthPerPeriodToRate h n = periodTotalToFlux (mmToM h) n := rfl
@[eemt_bridge] theorem depthPerPeriodToRate_real (h n : ℝ) :
    depthPerPeriodToRate h n = h / 1000 / (86400 * n) := by
  rw [depthPerPeriodToRate_real', periodTotalToFlux_real, mmToM_real]

/-- Documented = implemented: the registry's single quotient `h / (1000 · 86400 · n)` equals the
composition `periodTotalToFlux (mmToM h) n` (for every real `n`, including 0 where both are 0). -/
theorem depthRate_compose (h n : ℝ) :
    depthPerPeriodToRate h n = Doc.depthRateOneQuotient h n := by
  rw [depthPerPeriodToRate_real]
  show _ = h / ((1000.0 : ℝ) * 86400.0 * n)
  norm_num
  rw [div_div]; ring

/-- L: 1 mm d⁻¹ is 1/86 400 000 m s⁻¹. -/
theorem depthRate_mmPerDay : depthPerPeriodToRate (1 : ℝ) 1 = 1 / 86400000 := by
  rw [depthPerPeriodToRate_real]; norm_num

/-- M: for `n > 0`, strictly increasing and linear in the depth. -/
theorem depthRate_strictMono (n : ℝ) (hn : 0 < n) :
    StrictMono (fun h : ℝ => depthPerPeriodToRate h n) ∧
      ∀ a h g : ℝ, depthPerPeriodToRate (a * h + g) n =
        a * depthPerPeriodToRate h n + depthPerPeriodToRate g n := by
  refine ⟨fun a b hab => ?_, fun a h g => ?_⟩
  · simp only [depthPerPeriodToRate_real]
    have : 0 < 86400 * n := by positivity
    exact div_lt_div_of_pos_right (by linarith) this
  · simp only [depthPerPeriodToRate_real]; ring

/-- U: a length over a time is a velocity (m s⁻¹); times `ρ_w` it is a mass flux in
kg m⁻² s⁻¹, numerically 1000 times the rate. -/
@[eemt_unit_bridge] theorem depthRate_units (h n : ℝ) :
    (Qty.of h millimeter / Qty.of n day : Qty (Dim.length - Dim.time)).valIn (meter / second) =
        depthPerPeriodToRate h n ∧
      (rhoWater * (Qty.of h millimeter / Qty.of n day) : Qty (Dim.arealMass - Dim.time)).valIn
        (kgPerM2 / second) = 1000 * depthPerPeriodToRate h n := by
  rw [of_div_of]
  constructor
  · rw [Qty.valIn]
    simp only [Qty.of_si, Unit.div_factor, millimeter, day, meter, second, depthPerPeriodToRate_real]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · field_simp
  · simp only [rhoWater, Qty.valIn, Qty.mul_si, Qty.of_si, Unit.div_factor, Unit.mul_factor,
      kgPerM3, kgPerM2, kilogram, meter, millimeter, day, second, depthPerPeriodToRate_real]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · field_simp

end EEMT.Time
