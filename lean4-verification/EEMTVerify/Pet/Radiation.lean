-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTVerify.Pet.Bridges
/-!
# Net radiation for PET_topo: `pet.net_shortwave_radiation`, `pet.net_longwave_fao56`,
`pet.net_radiation`, `pet.soil_heat_flux_monthly`

SDR-008h S: `R_n = max(0, (1 - α) S_topo + L_n)` with `L_n = -R_nl` from FAO-56 Eq. 39 and
`G = 0` (SDR-051 S). The legacy pipelines use `R_n = S_topo` (α = 0, `L_n = 0`, no clamp).
The Eq. 39 kernel limits `R_s/R_so` to at most 1, as FAO-56 requires.

Float/ℝ differences: `Real.sqrt` of a negative number is 0, the Float `sqrt` is NaN; vectors keep
`e_a ≥ 0`.
-/
namespace EEMT
open Real

/-! ## `pet.net_shortwave_radiation` -/

/-- B: for `0 ≤ α ≤ 1` and `S ≥ 0`, `0 ≤ R_ns ≤ S`. -/
theorem netShortwave_bounds {S a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hS : 0 ≤ S) :
    0 ≤ netShortwave S a ∧ netShortwave S a ≤ S := by
  rw [netShortwave_real]
  constructor
  · exact mul_nonneg (by linarith) hS
  · nlinarith

/-- M: non-increasing in the albedo (`S ≥ 0`). -/
theorem netShortwave_antitone_albedo {S : ℝ} (hS : 0 ≤ S) :
    Antitone (fun a => netShortwave S a) := by
  intro a b hab
  simp only [netShortwave_real]
  nlinarith

/-- M: non-decreasing in `S` (`α ≤ 1`). -/
theorem netShortwave_monotone_S {a : ℝ} (ha : a ≤ 1) : Monotone (fun S => netShortwave S a) := by
  intro x y hxy
  simp only [netShortwave_real]
  nlinarith

/-- L: albedo 0 gives the legacy proxy `S`. -/
theorem netShortwave_zero_albedo (S : ℝ) : netShortwave S 0 = S := by
  rw [netShortwave_real]; ring

/-! ## `pet.net_longwave_fao56` -/

/-- W: for `e_a ≥ 0` the kernel uses the true square root: it is the FAO-56 Eq. 39 product with a
number `s ≥ 0`, `s · s = e_a`, in the humidity factor. -/
theorem netLongwave_sqrt_wd {a b ea r : ℝ} (hea : 0 ≤ ea) :
    ∃ s : ℝ, 0 ≤ s ∧ s * s = ea ∧
      netLongwaveFao a b ea r = netLongwaveTempTerm a b * (0.34 - 0.14 * s) * netLongwaveCloudTerm r :=
  ⟨Real.sqrt ea, Real.sqrt_nonneg _, Real.mul_self_sqrt hea, rfl⟩

private theorem humidity_pos {ea : ℝ} (he1 : ea < (0.34 / 0.14) ^ 2) :
    0 < netLongwaveHumidityTerm ea := by
  rw [netLongwaveHumidityTerm_real]
  have : Real.sqrt ea < 0.34 / 0.14 := by
    rw [Real.sqrt_lt' (by norm_num)]; exact he1
  norm_num at this ⊢
  linarith

private theorem cloud_pos {r : ℝ} (hr0 : 0.35 / 1.35 < r) : 0 < netLongwaveCloudTerm r := by
  rw [netLongwaveCloudTerm_real]
  have hm : (35 / 135 : ℝ) < min r 1 := lt_min (by norm_num at hr0 ⊢; linarith) (by norm_num)
  linarith

private theorem temp_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < netLongwaveTempTerm a b := by
  rw [netLongwaveTempTerm_real]; positivity

/-- B: with positive temperatures, `0 ≤ e_a < (0.34/0.14)²` and `R_s/R_so > 0.35/1.35`, the net
outgoing longwave radiation is positive. -/
theorem netLongwaveFao_pos {a b ea r : ℝ} (ha : 0 < a) (hb : 0 < b)
    (he1 : ea < (0.34 / 0.14) ^ 2) (hr0 : 0.35 / 1.35 < r) : 0 < netLongwaveFao a b ea r := by
  rw [netLongwaveFao_real']
  have hc := cloud_pos hr0
  have := temp_pos ha hb
  have := humidity_pos he1
  positivity

/-- M: for positive temperatures and `R_s/R_so > 0.35/1.35`, strictly decreasing in `e_a ≥ 0`. -/
theorem netLongwaveFao_strictAntiOn_ea {a b r : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hr0 : 0.35 / 1.35 < r) :
    StrictAntiOn (fun ea => netLongwaveFao a b ea r) (Set.Ici 0) := by
  intro x hx y hy hxy
  simp only [Set.mem_Ici] at hx hy
  simp only [netLongwaveFao_real']
  have hc := cloud_pos hr0
  have ht := temp_pos ha hb
  have hs : Real.sqrt x < Real.sqrt y := Real.sqrt_lt_sqrt hx hxy
  have hh : netLongwaveHumidityTerm y < netLongwaveHumidityTerm x := by
    rw [netLongwaveHumidityTerm_real, netLongwaveHumidityTerm_real]; linarith
  have := mul_lt_mul_of_pos_left hh ht
  exact mul_lt_mul_of_pos_right this hc

/-- M: for positive temperatures and `0 ≤ e_a < (0.34/0.14)²`, strictly increasing in
`R_s/R_so ≤ 1` and non-decreasing everywhere (constant above 1, the FAO-56 limit). -/
theorem netLongwaveFao_strictMono_ratio {a b ea : ℝ} (ha : 0 < a) (hb : 0 < b)
    (he1 : ea < (0.34 / 0.14) ^ 2) :
    StrictMonoOn (fun r => netLongwaveFao a b ea r) (Set.Iic 1) ∧
      Monotone (fun r => netLongwaveFao a b ea r) := by
  have hp : 0 < netLongwaveTempTerm a b * netLongwaveHumidityTerm ea :=
    mul_pos (temp_pos ha hb) (humidity_pos he1)
  constructor
  · intro x hx y hy hxy
    simp only [Set.mem_Iic] at hx hy
    simp only [netLongwaveFao_real']
    apply mul_lt_mul_of_pos_left _ hp
    rw [netLongwaveCloudTerm_real, netLongwaveCloudTerm_real, min_eq_left hx, min_eq_left hy]
    linarith
  · intro x y hxy
    simp only [netLongwaveFao_real']
    apply mul_le_mul_of_nonneg_left _ hp.le
    rw [netLongwaveCloudTerm_real, netLongwaveCloudTerm_real]
    have := min_le_min_right 1 hxy
    linarith

/-- L: `R_s/R_so = 1` (clear sky, as with a clear-sky r.sun input) gives the cloud factor 1, and
so does every ratio above 1 (FAO-56 limits the ratio to at most 1). -/
theorem netLongwaveFao_clear_sky (a b ea : ℝ) :
    (∀ r : ℝ, 1 ≤ r → netLongwaveCloudTerm r = 1) ∧
      netLongwaveFao a b ea 1 = netLongwaveTempTerm a b * netLongwaveHumidityTerm ea := by
  have h : ∀ r : ℝ, 1 ≤ r → netLongwaveCloudTerm r = 1 := fun r hr => by
    rw [netLongwaveCloudTerm_real, min_eq_right hr]; norm_num
  refine ⟨h, ?_⟩
  rw [netLongwaveFao_real', h 1 le_rfl, mul_one]

/-! ## `pet.net_radiation` (SDR-008h S) -/

/-- The clamp is `max 0`. -/
@[eemt_helper] theorem netRadiation_eq_max (S a L : ℝ) :
    netRadiation S a L = max 0 ((1 - a) * S + L) := by
  rw [netRadiation_real]
  split_ifs with h
  · rw [max_eq_left h.le]
  · rw [max_eq_right (not_lt.mp h)]

/-- B: `R_n ≥ 0` for every input. -/
theorem netRadiation_nonneg (S a L : ℝ) : 0 ≤ netRadiation S a L := by
  rw [netRadiation_eq_max]; exact le_max_left _ _

/-- B: `R_n ≤ S` when `α ≥ 0`, `L_n ≤ 0` and `S ≥ 0` (`α ≤ 1` is not needed). -/
theorem netRadiation_le {S a L : ℝ} (ha0 : 0 ≤ a) (hL : L ≤ 0) (hS : 0 ≤ S) :
    netRadiation S a L ≤ S := by
  rw [netRadiation_eq_max]
  apply max_le hS
  nlinarith

/-- M: non-decreasing in `S` (for `α ≤ 1`) and in `L_n`, jointly. -/
theorem netRadiation_mono {S S' a L L' : ℝ} (ha : a ≤ 1) (hS : S ≤ S') (hL : L ≤ L') :
    netRadiation S a L ≤ netRadiation S' a L' := by
  rw [netRadiation_eq_max, netRadiation_eq_max]
  apply max_le_max le_rfl
  nlinarith

/-- M: non-increasing in the albedo (`S ≥ 0`). -/
theorem netRadiation_antitone_albedo {S L : ℝ} (hS : 0 ≤ S) :
    Antitone (fun a => netRadiation S a L) := by
  intro a b hab
  simp only [netRadiation_eq_max]
  apply max_le_max le_rfl
  nlinarith

/-- L: with `α = 0` and `L_n = 0`, `R_n = S` (the legacy proxy) for `S ≥ 0`. -/
theorem netRadiation_legacy_proxy {S : ℝ} (hS : 0 ≤ S) : netRadiation S 0 0 = S := by
  rw [netRadiation_eq_max]; simp [hS]

/-- X (clamp witness): `S = 1`, `α = 0.2`, `L_n = -2` gives `R_n = 0`, while the unclamped
FAO-56 Eq. 40 value `(1 - α) S + L_n` is `-1.2`. -/
theorem netRadiation_clamp_witness :
    netRadiation (1 : ℝ) 0.2 (-2) = 0 ∧ netShortwave (1 : ℝ) 0.2 + (-2) = -1.2 := by
  constructor
  · rw [netRadiation_eq_max]; norm_num
  · rw [netShortwave_real]; norm_num

/-- X (SDR-008h): the legacy `R_n = S_topo` overestimates the approved net radiation strictly
whenever there is any albedo or any net longwave loss (`S > 0`, `α ≥ 0`, `L_n ≤ 0`). -/
@[eemt_divergence] theorem netRadiation_lt_legacy_proxy {S a L : ℝ} (hS : 0 < S) (ha0 : 0 ≤ a)
    (hL : L ≤ 0) (hne : 0 < a ∨ L < 0) : netRadiation S a L < S := by
  rw [netRadiation_eq_max]
  apply max_lt hS
  rcases hne with h | h <;> nlinarith

/-! ## `pet.soil_heat_flux_monthly` (FAO-56 Eq. 43/44; SDR-051 S keeps `G = 0`) -/

/-- M: `G` depends on the temperatures only through their difference, is strictly increasing
in `T_{i+1}`, and is 0 when the difference is 0. -/
theorem soilHeatFluxMonthly_linear (Tn Tp : ℝ) :
    soilHeatFluxMonthly Tn Tp = soilHeatFluxMonthly (Tn - Tp) 0 ∧
      StrictMono (fun x => soilHeatFluxMonthly x Tp) ∧ soilHeatFluxMonthly Tp Tp = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [soilHeatFluxMonthly_real, soilHeatFluxMonthly_real]; ring
  · intro x y hxy
    simp only [soilHeatFluxMonthly_real]
    nlinarith
  · rw [soilHeatFluxMonthly_real]; ring

/-- E: FAO-56 Eq. 44 is Eq. 43 with `T_{i+1} - T_{i-1}` replaced by `2 (T_i - T_{i-1})`, i.e.
`T_{i+1}` extrapolated linearly (0.14 = 2 · 0.07). -/
theorem soilHeatFluxMonthlyBackward_eq (Ti Tp : ℝ) :
    soilHeatFluxMonthlyBackward Ti Tp = soilHeatFluxMonthly (Ti + (Ti - Tp)) Tp := by
  rw [soilHeatFluxMonthlyBackward_real, soilHeatFluxMonthly_real]; ring

end EEMT
