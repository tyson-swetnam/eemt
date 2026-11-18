-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTVerify.NppEemt.Common
/-!
# `npp_eemt.f_bio`, `npp_eemt.regime_threshold`, `npp_eemt.f_bio_temperature`

* `EEMT.fBio eB eP = eB / (eB + eP)` (Rasmussen et al. 2011 p. 23).
* `EEMT.regimeLow e = if e < 70 then 1 else 0`, `e` in MJ m⁻² yr⁻¹. Lean states the rule; it
  cannot establish the value 70, which is read from a global scatter plot (Rasmussen et al. 2011
  Fig. 2b). Which side 70 itself falls on is a repository convention.
* `EEMT.fBioTemp fref cT e = fref · e^cT` (Rasmussen 2012 Eq. 8), `e > 0` in W m⁻².

Float/ℝ: `fBio 0 0` is `0` over ℝ (`x / 0 = 0`) and NaN in Float; vectors exclude `EEMT = 0`.
`fBioTemp` uses `rpow`; vectors keep `e > 0`.
-/
namespace EEMT
open NppEemt _root_.EEMT.Units

/-! ## `npp_eemt.f_bio` -/

@[eemt_bridge] theorem fBio_real' (eB eP : ℝ) : fBio eB eP = eB / (eB + eP) := rfl

@[eemt_bridge] theorem fBio_real (eB eP : ℝ) : fBio eB eP = eB * (eB + eP)⁻¹ := by
  rw [fBio_real', div_eq_mul_inv]

/-- W (restated): for `EEMT = eB + eP > 0` the division is a true division; over ℝ the
totalised value at `EEMT = 0` is 0 (Float gives NaN there). -/
theorem fBio_mul_denom (eB eP : ℝ) :
    (0 < eB + eP → fBio eB eP * (eB + eP) = eB) ∧ fBio (0 : ℝ) 0 = 0 := by
  refine ⟨fun h => ?_, by rw [fBio_real']; simp⟩
  rw [fBio_real']; field_simp

/-- B: `0 ≤ fBio ≤ 1` for non-negative components with a positive total. -/
theorem fBio_bounds {eB eP : ℝ} (hB : 0 ≤ eB) (hP : 0 ≤ eP) (h : 0 < eB + eP) :
    0 ≤ fBio eB eP ∧ fBio eB eP ≤ 1 := by
  rw [fBio_real']
  exact ⟨div_nonneg hB h.le, (div_le_one h).mpr (by linarith)⟩

/-- L: with a positive total, `fBio = 1/2` iff `E_BIO = E_PPT`, and `fBio > 1/2` iff
`E_BIO > E_PPT`. -/
theorem fBio_half {eB eP : ℝ} (h : 0 < eB + eP) :
    (fBio eB eP = 1 / 2 ↔ eB = eP) ∧ (1 / 2 < fBio eB eP ↔ eP < eB) := by
  rw [fBio_real']
  constructor
  · rw [div_eq_iff h.ne']; constructor <;> intro h' <;> linarith
  · rw [lt_div_iff₀ h]; constructor <;> intro h' <;> linarith

/-- M: for `E_BIO > 0` strictly decreasing in `E_PPT ≥ 0`; for `E_PPT > 0` strictly increasing
in `E_BIO ≥ 0`. -/
theorem fBio_mono (eB eP : ℝ) :
    (0 < eB → StrictAntiOn (fun p => fBio eB p) (Set.Ici 0)) ∧
      (0 < eP → StrictMonoOn (fun b => fBio b eP) (Set.Ici 0)) := by
  refine ⟨fun hB a ha b hb hab => ?_, fun hP a ha b hb hab => ?_⟩
  · simp only [Set.mem_Ici] at ha hb
    simp only [fBio_real']
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  · simp only [Set.mem_Ici] at ha hb
    simp only [fBio_real']
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith

/-- U: dimensionless, so the same in any common unit: `fBio (k a) (k b) = fBio a b`, `k ≠ 0`. -/
theorem fBio_scale (a b : ℝ) {k : ℝ} (hk : k ≠ 0) : fBio (k * a) (k * b) = fBio a b := by
  rw [fBio_real', fBio_real', ← mul_add, mul_div_mul_left _ _ hk]

/-! ## `npp_eemt.regime_threshold` -/

@[eemt_bridge] theorem regimeLow_real' (e : ℝ) :
    regimeLow e = if e < 70.0 then 1.0 else 0.0 := rfl

@[eemt_bridge] theorem regimeLow_real (e : ℝ) : regimeLow e = if e < 70 then 1 else 0 := by
  show (if e < (70.0 : ℝ) then (1.0 : ℝ) else 0.0) = _; norm_num

/-- U: the classification is the same in W m⁻² when the threshold is converted: for a flux `x`
(W m⁻²), `regimeLow (31.536 x) = 1` iff `x < 70 / 31.536`. -/
@[eemt_unit_bridge] theorem regimeLow_units (x : ℝ) :
    regimeLow ((Qty.of x wPerM2).valIn mjPerM2PerYr) = if x < 70 / 31.536 then 1 else 0 := by
  rw [wPerM2_in_mjPerM2PerYr, regimeLow_real]
  have hiff : 31.536 * x < 70 ↔ x < 70 / 31.536 := by
    rw [lt_div_iff₀ (by norm_num)]; constructor <;> intro h <;> linarith
  by_cases h : x < 70 / 31.536
  · simp only [hiff.mpr h, h, ↓reduceIte]
  · have h' : ¬ (31.536 * x < 70) := fun h' => h (hiff.mp h')
    simp only [h', h, ↓reduceIte]

/-- X: `EEMT = 70` does not mean `F_BIO = 1/2`. Witness `E_BIO = 60`, `E_PPT = 10`: EEMT is 70
(class "high" under the repository convention) and `F_BIO = 6/7`. -/
theorem regime_fBio_witness :
    regimeLow ((10 : ℝ) + 60) = 0 ∧ fBio (60 : ℝ) 10 = 6 / 7 ∧ fBio (60 : ℝ) 10 ≠ 1 / 2 := by
  refine ⟨by rw [regimeLow_real]; norm_num, by rw [fBio_real']; norm_num, ?_⟩
  rw [fBio_real']; norm_num

/-! ## `npp_eemt.f_bio_temperature` -/

@[eemt_bridge] theorem fBioTemp_real' (fref cT e : ℝ) : fBioTemp fref cT e = fref * e ^ cT := rfl

@[eemt_bridge] theorem fBioTemp_real (fref cT e : ℝ) :
    fBioTemp fref cT e = fref * Real.rpow e cT := rfl

/-- U (restated): with `c_T = -1` the fit says `F_BIO-T · EEMT = (F_BIO-ref)_T`, i.e.
`E_BIO = (F_BIO-ref)_T` W m⁻², constant within a temperature bin. -/
theorem fBioTemp_neg_one (fref : ℝ) {e : ℝ} (he : 0 < e) : fBioTemp fref (-1) e * e = fref := by
  rw [fBioTemp_real', Real.rpow_neg_one]
  field_simp

/-- M: for `(F_BIO-ref)_T > 0` and `c_T < 0`, strictly decreasing in `EEMT > 0`. -/
theorem fBioTemp_strictAnti {fref cT : ℝ} (hf : 0 < fref) (hc : cT < 0) :
    StrictAntiOn (fun e => fBioTemp fref cT e) (Set.Ioi 0) := by
  intro a ha b hb hab
  simp only [Set.mem_Ioi] at ha hb
  simp only [fBioTemp_real']
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_neg ha hab hc) hf

end EEMT
