-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTVerify.Pet.Hamon
import EEMTVerify.Pet.Penman
/-!
# Legacy PET code against the approved kernels

Each theorem names the legacy transcription (`EEMTKernel/PetLegacy.lean`, lines on `master`) and
the approved decision it diverges from. The legacy forms are test oracles only (the owner does
not trust the legacy code, decision sheet 2026-11-15).
-/
namespace EEMT
open Real Filter Topology Finset

/-! ## Bridges for the legacy kernels used below -/

@[eemt_bridge] theorem Legacy.Reemt.esGuarded_real' (tmin tmax : ℝ) :
    Legacy.Reemt.esGuarded tmin tmax =
      (let f := fun t : ℝ => if (0.0 : ℝ) < t then Pet.svp t else 0.0
       if (0.0 : ℝ) < (tmax + tmin) / 2.0 then (f tmax + f tmin) / 2.0 else 0.0) := rfl

@[eemt_bridge] theorem Legacy.Reemt.esGuarded_real (tmin tmax : ℝ) :
    Legacy.Reemt.esGuarded tmin tmax =
      if 0 < (tmax + tmin) / 2 then
        ((if 0 < tmax then Pet.svp tmax else 0) + (if 0 < tmin then Pet.svp tmin else 0)) / 2
      else 0 := by
  rw [Legacy.Reemt.esGuarded_real']; norm_num

@[eemt_bridge] theorem Legacy.Reemt.petTradChain_real' (D tmin tmax : ℝ) :
    Legacy.Reemt.petTradChain D tmin tmax =
      hamonDaily D (Legacy.Reemt.esGuarded tmin tmax) ((tmax + tmin) / 2.0) := rfl

@[eemt_bridge] theorem Legacy.Reemt.petTradChain_real (D tmin tmax : ℝ) :
    Legacy.Reemt.petTradChain D tmin tmax =
      hamonDaily D (Legacy.Reemt.esGuarded tmin tmax) ((tmax + tmin) / 2) := by
  rw [Legacy.Reemt.petTradChain_real']; norm_num

/-! ## Hamon (SDR-007, SDR-044, SDR-068) -/

/-- Bridge, not a property (B3b review): the transcriptions `Legacy.*.petTrad` were typed as
`hamonDaily`'s body, so this is `rfl` and says nothing about the legacy code. Whether reemt.sh:153
and the three Python copies compute that expression is checked by executing them
(`tests/refvec/test_legacy_pet.py`). -/
@[eemt_bridge] theorem legacy_petTrad_eq_hamonDaily {α : Type} [Elem α] (D e T : α) :
    Legacy.Reemt.petTrad D e T = hamonDaily D e T ∧ Legacy.Smoke.petTrad D e T = hamonDaily D e T ∧
      Legacy.Seaz.petTrad D e T = hamonDaily D e T ∧
      Legacy.Pinaleno.petTrad D e T = hamonDaily D e T :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem svp_pos (T : ℝ) : 0 < Pet.svp T := by rw [Pet.svp_real]; positivity

/-- X (`pet.hamon_daily`, branch jump): along `T_min = T_max = T` the legacy chain (reemt.sh:150-153)
is 0 at `T = 0` but tends to `29.8 D 0.6108 / 273.2 > 0` as `T → 0⁺`: it is not continuous at
0 when `D > 0`. No continuity theorem is stated for the guarded form. -/
@[eemt_divergence] theorem legacy_hamon_chain_jump {D : ℝ} (hD : 0 < D) :
    Legacy.Reemt.petTradChain D 0 0 = 0 ∧
      Tendsto (fun T => Legacy.Reemt.petTradChain D T T) (𝓝[>] 0)
        (𝓝 (29.8 * D * 0.6108 / 273.2)) ∧ 0 < 29.8 * D * 0.6108 / 273.2 := by
  refine ⟨?_, ?_, by positivity⟩
  · rw [Legacy.Reemt.petTradChain_real, Legacy.Reemt.esGuarded_real]; simp [hamonDaily_zero_es]
  · set g : ℝ → ℝ := fun T => 298 / 10 * D * (6108 / 10000 * Real.exp (1727 / 100 * T / (T + 2373 / 10))) /
      (T + 2732 / 10) with hg
    have hcont : ContinuousAt g 0 := by
      rw [hg]; fun_prop (disch := norm_num)
    have hg0 : g 0 = 29.8 * D * 0.6108 / 273.2 := by rw [hg]; norm_num
    have hlim : Tendsto g (𝓝[>] 0) (𝓝 (29.8 * D * 0.6108 / 273.2)) := by
      rw [← hg0]; exact hcont.tendsto.mono_left nhdsWithin_le_nhds
    apply hlim.congr'
    filter_upwards [self_mem_nhdsWithin] with T hT
    simp only [Set.mem_Ioi] at hT
    rw [Legacy.Reemt.petTradChain_real, Legacy.Reemt.esGuarded_real]
    have hm : (T + T) / 2 = T := by ring
    rw [hm, ite_eq_left hT, ite_eq_left hT, show (Pet.svp T + Pet.svp T) / 2 = Pet.svp T by ring,
      hamonDaily_real, ite_eq_left (svp_pos T), Pet.svp_real, hg]

/-- X (SDR-044 A): the legacy per-term guards (reemt.sh:150-152) equal the plain FAO-56 mean
when both temperatures are above 0 °C and are strictly smaller whenever `T_min ≤ 0` °C. -/
@[eemt_divergence] theorem legacy_esGuarded_vs_svpMean (tmin tmax : ℝ) :
    (0 < tmin → 0 < tmax → Legacy.Reemt.esGuarded tmin tmax = Pet.svpMean tmin tmax) ∧
      (tmin ≤ 0 → Legacy.Reemt.esGuarded tmin tmax < Pet.svpMean tmin tmax) := by
  have hmin := svp_pos tmin
  have hmax := svp_pos tmax
  constructor
  · intro h1 h2
    rw [Legacy.Reemt.esGuarded_real, Pet.svpMean_real,
      ite_eq_left (by linarith : (0 : ℝ) < (tmax + tmin) / 2), ite_eq_left h2, ite_eq_left h1]
  · intro h1
    rw [Legacy.Reemt.esGuarded_real, Pet.svpMean_real, ite_eq_right (not_lt.mpr h1)]
    split_ifs with h2 h3
    · linarith
    · linarith
    · have : 0 < (Pet.svp tmax + Pet.svp tmin) / 2 := by positivity
      linarith

/-- X (SDR-068 A vs legacy): the legacy chain is 0 exactly when the mean temperature is at or
below 0 °C (for `D > 0`), the same set on which SDR-068 A sets PET to 0. -/
theorem legacy_hamon_chain_zero_iff {D tmin tmax : ℝ} (hD : 0 < D) (hT : -273.2 < (tmax + tmin) / 2) :
    Legacy.Reemt.petTradChain D tmin tmax = 0 ↔ (tmax + tmin) / 2 ≤ 0 := by
  rw [Legacy.Reemt.petTradChain_real, Legacy.Reemt.esGuarded_real]
  constructor
  · intro h
    by_contra hc
    have hc : 0 < (tmax + tmin) / 2 := not_le.mp hc
    rw [ite_eq_left hc] at h
    have hmax : 0 < tmax ∨ 0 < tmin := by
      by_contra hh
      obtain ⟨h1, h2⟩ := not_or.mp hh
      linarith [not_lt.mp h1, not_lt.mp h2]
    have hes : 0 < ((if 0 < tmax then Pet.svp tmax else 0) + (if 0 < tmin then Pet.svp tmin else 0)) / 2 := by
      have a := svp_pos tmax
      have b := svp_pos tmin
      rcases hmax with h1 | h1
      · rw [ite_eq_left h1]; split_ifs <;> positivity
      · rw [ite_eq_left h1]; split_ifs <;> positivity
    have := hamonDaily_mul_denom (D := D) hes hT
    rw [h, zero_mul] at this
    have : 0 < 29.8 * D * (((if 0 < tmax then Pet.svp tmax else 0) +
      (if 0 < tmin then Pet.svp tmin else 0)) / 2) := by positivity
    linarith
  · intro h
    rw [ite_eq_right (not_lt.mpr h)]
    exact hamonDaily_zero_es _ _

/-- X (`pet.hamon_period`, SDR-007): reemt.sh:197 multiplies the daily value by 10, not by the
days in the period: for `x > 0` and `n ≥ 28` days, `10 x < n x`, and the ratio is `10/n`. -/
@[eemt_divergence] theorem legacy_reemt_period_divergence {n x : ℝ} (hx : 0 < x) (hn : 28 ≤ n) :
    Legacy.Reemt.petPeriod x < hamonPeriod n x ∧
      Legacy.Reemt.petPeriod x / hamonPeriod n x = 10 / n := by
  have hp : Legacy.Reemt.petPeriod x = x * 10 := by show x * 10.0 = x * 10; norm_num
  rw [hp, hamonPeriod_real]
  constructor
  · nlinarith
  · have : n ≠ 0 := by linarith
    field_simp

/-- X (`pet.hamon_period`, SDR-007): the smoke test feeds the monthly SUM of daily hours and
multiplies by 10 (scripts/eemt_smoke_test.py:641-642, :1131-1132): with the linear kernel that is
10 times the period value at the mean hours. -/
@[eemt_divergence] theorem legacy_smoke_monthly_divergence {n : ℕ} (hn : 0 < n) (D : Fin n → ℝ)
    (e T : ℝ) :
    Legacy.Smoke.petTradMonthly (∑ i, D i) e T =
      10 * hamonPeriod (n : ℝ) (hamonDaily ((∑ i, D i) / n) e T) := by
  have hs : Legacy.Smoke.petTradMonthly (∑ i, D i) e T = hamonDaily (∑ i, D i) e T * 10 := by
    show hamonDaily (∑ i, D i) e T * 10.0 = _; norm_num
  rw [hs, hamonDaily_period_eq_sum hn, ← hamonDaily_sum]
  ring

/-! ## Penman (SDR-008e/f, SDR-008a, SDR-049) -/

/-- X (`pet.penman_aerodynamic_term`, SDR-008e and SDR-008f): the ventilation part of
reemt.sh:181 reads the deficit in hPa and has no time factor: with the same `ρ_a`, `r_a`, `Δ`,
`γ` and deficit it is `(10/τ)` times the approved term. -/
@[eemt_divergence] theorem legacy_reemt_aero_divergence {rho v tau ra D g : ℝ} (htau : tau ≠ 0) :
    Legacy.Reemt.petTopoLine D g 0 rho (10 * v) ra =
      10 / tau * penmanAerodynamicTerm rho v tau ra D g := by
  have hl : Legacy.Reemt.petTopoLine D g 0 rho (10 * v) ra =
      (D * 0 + rho * 1013 * (10 * v / ra)) / (2450000 * (D + g)) := by
    show (D * 0 + rho * 1013.0 * (10 * v / ra)) / (2450000.0 * (D + g)) = _; norm_num
  rw [hl, penmanAerodynamicTerm_real]
  rcases eq_or_ne ra 0 with h | h
  · subst h; simp
  rcases eq_or_ne (D + g) 0 with h' | h'
  · simp [h']
  field_simp
  ring

/-- X (`pet.penman_combination`, SDR-049): the Pinaleno script feeds the Budyko curve a constant
PET of 1 above 0 °C, whatever the radiation and humidity; the approved PET is 0 with no net
radiation and no deficit. -/
@[eemt_divergence] theorem legacy_pinaleno_constant {T : ℝ} (hT : 0 < T) (D g rho tau ra : ℝ) :
    Legacy.Pinaleno.petTopo T = 1 ∧ petPenman T D g 0 rho 0 tau ra = 0 := by
  constructor
  · show (if (0.0 : ℝ) < T then (1.0 : ℝ) else 0.0) = 1
    rw [ite_eq_left (by norm_num; exact hT)]; norm_num
  · rw [petPenman_of_pos hT, penmanCombination_real]; simp

/-- X (`pet.penman_combination`, SDR-008a, stretch): in the Python copies the radiation part of
PET_topo is below 0.004 mm for every elevation up to 4000 m, mean temperature up to 40 °C and
radiation up to 1e9 J m⁻² per period, because their `g_psy` is about 1.5e6 times too large
(`g_psy ≥ 1013 · 101.3 · (267/293)⁶`). -/
@[eemt_divergence] theorem legacy_smoke_radiation_part_small {z T R : ℝ} (hz : z ≤ 4000)
    (hT : T ≤ 40) (hR0 : 0 ≤ R) (hR : R ≤ 1e9) : Legacy.Smoke.petTopoRad z T R < 0.004 := by
  have hm : Legacy.Smoke.mVp T = 4145 / 100000 * Real.exp (6088 / 100000 * T) := by
    show 0.04145 * Real.exp (0.06088 * T) = _; norm_num
  have hgp : Legacy.Smoke.gPsy z =
      1013 * (1013 / 10 * ((293 - 649 / 100000 * z) / 293) ^ ((526 / 100 : ℝ))) := by
    show 1013.0 * (101.3 * ((293.0 - 0.00649 * z) / 293.0) ^ (5.26 : ℝ)) = _; norm_num
  have hp : Legacy.Smoke.petTopoRad z T R =
      Legacy.Smoke.mVp T * R / (2450000 * (Legacy.Smoke.mVp T + Legacy.Smoke.gPsy z)) := by
    show Legacy.Smoke.mVp T * R / (2450000.0 * (Legacy.Smoke.mVp T + Legacy.Smoke.gPsy z)) = _
    norm_num
  -- the pressure factor
  have hbase : (267 : ℝ) / 293 ≤ (293 - 649 / 100000 * z) / 293 := by
    rw [div_le_div_iff_of_pos_right (by norm_num)]; linarith
  have hr1 : ((267 : ℝ) / 293) ^ (6 : ℝ) ≤ ((267 : ℝ) / 293) ^ ((526 / 100 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
  have hr2 : ((267 : ℝ) / 293) ^ ((526 / 100 : ℝ)) ≤ ((293 - 649 / 100000 * z) / 293) ^ ((526 / 100 : ℝ)) :=
    Real.rpow_le_rpow (by norm_num) hbase (by norm_num)
  have h6 : ((267 : ℝ) / 293) ^ (6 : ℝ) = ((267 : ℝ) / 293) ^ (6 : ℕ) := by
    rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hg : 58000 ≤ Legacy.Smoke.gPsy z := by
    rw [hgp]
    have : (58000 : ℝ) ≤ 1013 * (1013 / 10 * ((267 : ℝ) / 293) ^ (6 : ℕ)) := by norm_num
    nlinarith
  -- the slope factor
  have he1 : Real.exp (6088 / 100000 * T) ≤ Real.exp 2.4352 := Real.exp_le_exp.mpr (by linarith)
  have he2 : Real.exp 2.4352 ≤ 11.5 := by
    have hs : Real.exp 2.4352 = Real.exp 1 ^ 2 * Real.exp 0.4352 := by
      rw [Real.exp_one_pow, ← Real.exp_add]; norm_num
    rw [hs]
    have ht := Pet.exp_taylor6_upper 0.4352 (by norm_num) (by norm_num)
    have e1 := Real.exp_one_lt_d9
    calc Real.exp 1 ^ 2 * Real.exp 0.4352 ≤ 2.7182818286 ^ 2 * Real.exp 0.4352 := by gcongr
      _ ≤ 2.7182818286 ^ 2 * (1 + 0.4352 + 0.4352 ^ 2 / 2 + 0.4352 ^ 3 / 6 + 0.4352 ^ 4 / 24 +
            0.4352 ^ 5 / 120 + 0.4352 ^ 6 * (7 / (720 * 6))) := by gcongr
      _ ≤ 11.5 := by norm_num
  have hmle : Legacy.Smoke.mVp T ≤ 4145 / 100000 * 11.5 := by rw [hm]; nlinarith
  have hmpos : 0 < Legacy.Smoke.mVp T := by rw [hm]; positivity
  rw [hp, div_lt_iff₀ (by nlinarith)]
  nlinarith [mul_le_mul hmle hR hR0 (by norm_num)]

end EEMT
