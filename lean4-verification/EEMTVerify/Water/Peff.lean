-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTVerify.Water.Budyko
/-!
# Effective precipitation, the balance identity and the Zhang (2001) docs form

Rows `water.peff_budyko`, `water.peff_trad`, `water.peff_topoveg`, `water.peff_fixed_fraction`,
`water.balance_identity`, `water.aet_zhang2001` (SDR-006 A, SDR-052 A, SDR-024 A). Properties of
the formulas over ℝ only.
-/
namespace EEMT
open Real

/-! ## `water.peff_budyko` -/

@[eemt_helper] theorem peffBudykoW_eq (P E ω : ℝ) : peffBudykoW P E ω = P - aetBudykoW P E ω := rfl

/-- B: `0 ≤ P_eff,topo ≤ P` for `P, E ≥ 0`, `ω ≥ 1` (replaces the v4.16.0 theorem that assumed
the bound as a hypothesis). -/
theorem peffBudykoW_bounds {P E ω : ℝ} (hP : 0 ≤ P) (hE : 0 ≤ E) (hω : 1 ≤ ω) :
    0 ≤ peffBudykoW P E ω ∧ peffBudykoW P E ω ≤ P := by
  have h := aetBudykoW_bounds hP hE hω
  rw [peffBudykoW_eq]
  exact ⟨by linarith [min_le_left P E], by linarith⟩

theorem peffBudyko_bounds {P E : ℝ} (hP : 0 ≤ P) (hE : 0 ≤ E) :
    0 ≤ peffBudyko P E ∧ peffBudyko P E ≤ P :=
  peffBudykoW_bounds hP hE (by norm_num)

/-- E: closed form `P_eff = (P^ω + E^ω)^(1/ω) − E` for `P > 0`, `E ≥ 0`, `ω > 0`. -/
theorem peffBudykoW_closed {P E ω : ℝ} (hP : 0 < P) (hE : 0 ≤ E) (hω : 0 < ω) :
    peffBudykoW P E ω = (P ^ ω + E ^ ω) ^ (1 / ω) - E := by
  rw [peffBudykoW_eq, aetBudykoW_closed hP.le hE hω]; ring

/-- E: the documented clamp `max(0, ·)` (docs/algorithms/eemt-calculations.md:212) is the
identity on the domain. -/
theorem peffBudykoW_clamp_id {P E ω : ℝ} (hP : 0 ≤ P) (hE : 0 ≤ E) (hω : 1 ≤ ω) :
    max 0 (peffBudykoW P E ω) = peffBudykoW P E ω :=
  max_eq_right (peffBudykoW_bounds hP hE hω).1

/-- M: non-decreasing in `P` and non-increasing in `E` (`ω ≥ 1`). -/
theorem peffBudykoW_mono {P P' E E' ω : ℝ} (hP : 0 ≤ P) (hPP : P ≤ P') (hE : 0 ≤ E)
    (hEE : E ≤ E') (hω : 1 ≤ ω) :
    peffBudykoW P E ω ≤ peffBudykoW P' E ω ∧ peffBudykoW P E' ω ≤ peffBudykoW P E ω := by
  have hω0 : 0 < ω := by linarith
  constructor
  · rw [peffBudykoW_eq, peffBudykoW_eq, aetBudykoW_closed hP hE hω0,
      aetBudykoW_closed (hP.trans hPP) hE hω0]
    linarith [Water.norm2_mono_left hP hPP hE hω0]
  · rw [peffBudykoW_eq, peffBudykoW_eq]
    linarith [aetBudykoW_mono_pet hP hE hEE hω]

/-- L: `P_eff(P, 0) = P` and `P_eff(0, E) = 0`. -/
theorem peffBudykoW_limits {P E ω : ℝ} (hP : 0 ≤ P) (hE : 0 ≤ E) (hω : 1 ≤ ω) :
    peffBudykoW P 0 ω = P ∧ peffBudykoW 0 E ω = 0 := by
  have h := aetBudykoW_zero_and_continuity hP hE hω
  rw [peffBudykoW_eq, peffBudykoW_eq, h.1, h.2.1]; constructor <;> ring

/-- U: homogeneous of degree 1. -/
theorem peffBudykoW_homogeneous {P E c ω : ℝ} (hP : 0 ≤ P) (hE : 0 ≤ E) (hc : 0 ≤ c)
    (hω : 0 < ω) : peffBudykoW (c * P) (c * E) ω = c * peffBudykoW P E ω := by
  rw [peffBudykoW_eq, peffBudykoW_eq, aetBudykoW_homogeneous hP hE hc hω]; ring

/-- X: the traditional effective precipitation with the same PET never exceeds the Budyko one:
`max(0, P − E) ≤ P_eff,topo`. -/
theorem peffTrad_le_peffBudykoW {P E ω : ℝ} (hP : 0 ≤ P) (hE : 0 ≤ E) (hω : 1 ≤ ω) :
    peffTrad P E ≤ peffBudykoW P E ω := by
  have h := aetBudykoW_bounds hP hE hω
  rw [peffTrad_real, peffBudykoW_eq]
  exact max_le (by linarith [min_le_left P E]) (by linarith [min_le_right P E])

/-- X (SDR-015): sub-additive over sub-periods, so a daily evaluation gives at least as much
effective precipitation as the monthly one. -/
theorem peffBudykoW_subadditive {P₁ E₁ P₂ E₂ ω : ℝ} (h1 : 0 ≤ P₁) (h2 : 0 ≤ E₁) (h3 : 0 ≤ P₂)
    (h4 : 0 ≤ E₂) (hω : 1 ≤ ω) :
    peffBudykoW (P₁ + P₂) (E₁ + E₂) ω ≤ peffBudykoW P₁ E₁ ω + peffBudykoW P₂ E₂ ω := by
  simp only [peffBudykoW_eq]
  linarith [aetBudykoW_superadditive h1 h2 h3 h4 hω]

/-! ## `water.peff_trad` -/

/-- W: total on ℝ (subtraction and `max` only): the kernel equals `max 0 (P − E)` everywhere. -/
theorem peffTrad_total (P E : ℝ) : peffTrad P E = max 0 (P - E) := peffTrad_real P E

/-- B: `0 ≤ P_eff,trad` for all real inputs, and `P_eff,trad ≤ max 0 P` for `E ≥ 0`. -/
theorem peffTrad_bounds {P E : ℝ} (hE : 0 ≤ E) : 0 ≤ peffTrad P E ∧ peffTrad P E ≤ max 0 P := by
  rw [peffTrad_real]
  exact ⟨le_max_left _ _, max_le_max le_rfl (by linarith)⟩

/-- M: non-decreasing in `P`, non-increasing in `E`. -/
theorem peffTrad_mono {P P' E E' : ℝ} (hPP : P ≤ P') (hEE : E ≤ E') :
    peffTrad P E ≤ peffTrad P' E ∧ peffTrad P E' ≤ peffTrad P E := by
  simp only [peffTrad_real]
  exact ⟨max_le_max le_rfl (by linarith), max_le_max le_rfl (by linarith)⟩

/-- L: `E ≤ P → P − E`, `P ≤ E → 0`; and the kernel is continuous. -/
theorem peffTrad_cases_continuous :
    (∀ P E : ℝ, E ≤ P → peffTrad P E = P - E) ∧ (∀ P E : ℝ, P ≤ E → peffTrad P E = 0) ∧
      Continuous (fun x : ℝ × ℝ => peffTrad x.1 x.2) := by
  refine ⟨fun P E h => ?_, fun P E h => ?_, ?_⟩
  · rw [peffTrad_real, max_eq_right (by linarith)]
  · rw [peffTrad_real, max_eq_left (by linarith)]
  · simp only [peffTrad_real]; fun_prop

/-! ## `water.peff_topoveg` -/

/-- W: total on ℝ (`min` and subtraction only). -/
theorem peffTopoVeg_total (P A : ℝ) : peffTopoVeg P A = P - min A P := peffTopoVeg_real P A

/-- E: the paper's rule (`AET := PPT` where `AET_pm > PPT`, then `P − AET`) equals the clamp form
`max(0, P − A)` for all real inputs. -/
theorem peffTopoVeg_eq_clamp (P A : ℝ) : peffTopoVeg P A = max 0 (P - A) := by
  rw [peffTopoVeg_real]
  rcases le_total A P with h | h
  · rw [min_eq_left h, max_eq_right (by linarith)]
  · rw [min_eq_right h, max_eq_left (by linarith)]; ring

/-- E: the same function as the traditional kernel (only the model of the subtracted term
differs). -/
theorem peffTopoVeg_eq_peffTrad (P A : ℝ) : peffTopoVeg P A = peffTrad P A := by
  rw [peffTopoVeg_eq_clamp, peffTrad_real]

/-- B: `0 ≤ P_eff`, `P_eff ≤ max 0 P` for `A ≥ 0`, and the implied `AET = min A P ≤ P`. -/
theorem peffTopoVeg_bounds {P A : ℝ} (hA : 0 ≤ A) :
    0 ≤ peffTopoVeg P A ∧ peffTopoVeg P A ≤ max 0 P ∧ min A P ≤ P := by
  rw [peffTopoVeg_eq_peffTrad]
  exact ⟨(peffTrad_bounds hA).1, (peffTrad_bounds hA).2, min_le_right _ _⟩

/-- M: non-decreasing in `P`, non-increasing in `A`. -/
theorem peffTopoVeg_mono {P P' A A' : ℝ} (hPP : P ≤ P') (hAA : A ≤ A') :
    peffTopoVeg P A ≤ peffTopoVeg P' A ∧ peffTopoVeg P A' ≤ peffTopoVeg P A := by
  simp only [peffTopoVeg_eq_peffTrad]; exact peffTrad_mono hPP hAA

/-! ## `water.peff_fixed_fraction` -/

/-- B: `0 ≤ 0.3 P ≤ P` for `P ≥ 0`. -/
theorem peffFixedFraction_bounds {P : ℝ} (hP : 0 ≤ P) :
    0 ≤ peffFixedFraction P ∧ peffFixedFraction P ≤ P := by
  rw [peffFixedFraction_real]; constructor <;> linarith

/-- X (restated): independent of PET. At `P = 500`, `PET = 350` the fixed fraction gives 150, the
same as `peffTrad`, while the Budyko form gives strictly more; at `PET = 0` both published forms
give 500. (The registry's 216.91 for the Budyko value is a Float evaluation, in the vectors.) -/
theorem peffFixedFraction_vs_published :
    peffFixedFraction (500 : ℝ) = 150 ∧ peffTrad (500 : ℝ) 350 = 150 ∧
      150 < peffBudyko (500 : ℝ) 350 ∧ peffBudyko (500 : ℝ) 0 = 500 ∧ peffTrad (500 : ℝ) 0 = 500 := by
  have hω : (1 : ℝ) < 263 / 100 := by norm_num
  refine ⟨by rw [peffFixedFraction_real]; norm_num, by rw [peffTrad_real]; norm_num, ?_,
    by rw [peffBudyko_real]; exact (peffBudykoW_limits (by norm_num) le_rfl hω.le).1,
    by rw [peffTrad_real]; norm_num⟩
  -- strict: AET(500, 350) < 350 because the ratio is < φ
  rw [peffBudyko_real, peffBudykoW_eq, aetBudykoW_real, ite_eq_right (by norm_num)]
  have h := (budykoRatio_lt_one_and_lt_self (φ := 350 / 500) (ω := 263 / 100) (by norm_num)
    (by norm_num)).2
  nlinarith

/-! ## `water.balance_identity` -/

/-- E: `PPT − SR = AET + F ↔ F = (PPT − AET) − SR` for all reals. -/
theorem subsurfaceFlux_iff (P sr aet F : ℝ) :
    P - sr = aet + F ↔ F = subsurfaceFlux P aet sr := by
  rw [subsurfaceFlux_real]; constructor <;> intro h <;> linarith

/-- X: with `F_i = α_i P_i` (Eq. 10) the implied runoff is `SR_i = P_i − F_i = (1 − α_i) P_i`,
and with `Σ α_i = N` its sum is `−Σ (α_i − 1)(P_i − P̄)` (`−N cov(α, P)`), zero for uniform
`P`. -/
theorem runoff_sum_eq_neg_cov {N : ℕ} (hN : 0 < N) (a p : Fin N → ℝ) (ha : ∑ i, a i = N) :
    (∀ i, p i - redistributedFlux (a i) (p i) = (1 - a i) * p i) ∧
      ∑ i, (p i - redistributedFlux (a i) (p i)) =
        -∑ i, (a i - 1) * (p i - (∑ j, p j) / N) := by
  refine ⟨fun i => by rw [redistributedFlux_real']; ring, ?_⟩
  have h := Water.sum_mul_eq_sum_add_cov hN a p ha
  simp only [redistributedFlux_real', Finset.sum_sub_distrib]
  linarith

/-! ## `water.aet_zhang2001` (docs only) -/

/-- W: for `φ > 0`, `w ≥ 0` the denominator is positive and the form equals
`1 − 1 / (1 + φ + w φ²)`. -/
theorem zhang2001_wellDefined {φ w : ℝ} (hφ : 0 < φ) (hw : 0 ≤ w) :
    0 < 1 + w * φ + 1 / φ ∧ zhang2001 φ w = 1 - 1 / (1 + φ + w * φ ^ 2) := by
  refine ⟨by positivity, ?_⟩
  rw [zhang2001_real]
  have h1 : 0 < 1 + φ + w * φ ^ 2 := by positivity
  field_simp
  ring

/-- B: `0 < F_Z < 1`. -/
theorem zhang2001_bounds {φ w : ℝ} (hφ : 0 < φ) (hw : 0 ≤ w) :
    0 < zhang2001 φ w ∧ zhang2001 φ w < 1 := by
  rw [(zhang2001_wellDefined hφ hw).2]
  have h1 : 1 < 1 + φ + w * φ ^ 2 := by have := mul_nonneg hw (sq_nonneg φ); linarith
  have h2 : 1 / (1 + φ + w * φ ^ 2) < 1 := by rw [div_lt_one (by linarith)]; exact h1
  have h3 : 0 < 1 / (1 + φ + w * φ ^ 2) := by positivity
  constructor <;> linarith

/-- E (refutation of the docs label): at `φ = 1`, `w = 2.63` the docs formula gives `3.63/4.63`
while the Fu curve gives `2 − 2^(1/2.63) < 0.75 < 3.63/4.63`: different functions. -/
theorem zhang2001_ne_budyko :
    zhang2001 (1 : ℝ) 2.63 = 363 / 463 ∧ budykoRatio (1 : ℝ) 2.63 < 3 / 4 ∧
      budykoRatio (1 : ℝ) 2.63 ≠ zhang2001 1 2.63 := by
  have hz : zhang2001 (1 : ℝ) 2.63 = 363 / 463 := by rw [zhang2001_real]; norm_num
  have hb : budykoRatio (1 : ℝ) 2.63 < 3 / 4 := by
    rw [budykoRatio_one]
    -- 2^(1/2.63) ≥ 1 + log 2 / 2.63 > 1.25
    have h := Real.add_one_le_exp (Real.log 2 * (1 / 2.63))
    rw [← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)] at h
    have hl : (6931471803 / 10000000000 : ℝ) < Real.log 2 := by
      have := Real.log_two_gt_d9; norm_num at this ⊢; linarith
    norm_num at h ⊢
    nlinarith
  refine ⟨hz, hb, ?_⟩
  rw [hz]; intro h; rw [h] at hb; norm_num at hb

/-- B: the energy limit is violated: for `w > 1` and `0 < φ < (w − 1)/w`, `F_Z(φ) > φ`
(AET > PET). The Fu form never does this (`budykoRatio_le_self`). -/
theorem zhang2001_gt_self {φ w : ℝ} (hφ : 0 < φ) (hw : 1 < w) (hlt : φ < (w - 1) / w) :
    φ < zhang2001 φ w := by
  have hw0 : 0 < w := by linarith
  rw [(zhang2001_wellDefined hφ hw0.le).2]
  have hD : 0 < 1 + φ + w * φ ^ 2 := by positivity
  have hwφ : w * φ < w - 1 := by rwa [lt_div_iff₀ hw0, mul_comm] at hlt
  rw [lt_sub_iff_add_lt, ← lt_sub_iff_add_lt', div_lt_iff₀ hD]
  nlinarith [mul_pos hφ hφ]

/-- B witness: `w = 2.63`, `φ = 0.3`: `F_Z = 1 − 1/1.53670 > 0.3`. -/
theorem zhang2001_witness : (0.3 : ℝ) < zhang2001 0.3 2.63 :=
  zhang2001_gt_self (by norm_num) (by norm_num) (by norm_num)

end EEMT
