-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTVerify.NppEemt.Common
/-!
# `npp_eemt.delta_t`, `npp_eemt.e_ppt`, `npp_eemt.e_ppt_trad_month` (SDR-005 A, SDR-006 A)

* `EEMT.deltaT T = max(0, T)`, `T` in °C (`T_ref = 273.15 K`).
* `EEMT.ePpt f dT = f · 4180 · dT`, `f` in kg m⁻² (= mm of water) per period, `dT` in K.
* `EEMT.ePptTradMonth ppt pet T = 4180 · max(0, PPT - PET) · max(0, T)`.

Float note (`delta_t`): `273.15` is not a binary64 number, so `max(0, T_K - 273.15)` and
`max(0, T_°C)` are equal over ℝ but not bit for bit in Float; the vectors use the °C form.
-/
namespace EEMT
open NppEemt _root_.EEMT.Units

/-! ## `npp_eemt.delta_t` -/

@[eemt_bridge] theorem deltaT_real' (T : ℝ) : deltaT T = fmax 0.0 T := rfl

@[eemt_bridge] theorem deltaT_real (T : ℝ) : deltaT T = max 0 T := by
  rw [deltaT_real', fmax_real]; norm_num

@[eemt_bridge] theorem Legacy.deltaTReemt_real (T : ℝ) :
    Legacy.deltaTReemt T = if 0 < T then T else 0 := by
  show (if (0.0 : ℝ) < T then T else (0.0 : ℝ)) = _; norm_num

@[eemt_bridge] theorem Doc.deltaTDocsK_real (T : ℝ) : Doc.deltaTDocsK T = max 0 (T - 273.15) := by
  show fmax (0.0 : ℝ) (T - 273.15) = _; rw [fmax_real]; norm_num

@[eemt_bridge] theorem Doc.deltaT273_real (T : ℝ) : Doc.deltaT273 T = max 0 (T + 0.15) := by
  show fmax (0.0 : ℝ) (T + 0.15) = _; rw [fmax_real]; norm_num

/-- W (restated): no partial operation; continuous. -/
theorem deltaT_continuous : Continuous (deltaT : ℝ → ℝ) := by
  have e : (deltaT : ℝ → ℝ) = fun T => max 0 T := funext deltaT_real
  rw [e]; fun_prop

/-- B: `deltaT T ≥ 0`, and `deltaT T = 0 ↔ T ≤ 0`. -/
theorem deltaT_bounds (T : ℝ) : 0 ≤ deltaT T ∧ (deltaT T = 0 ↔ T ≤ 0) := by
  rw [deltaT_real]
  exact ⟨le_max_left _ _, max_eq_left_iff⟩

/-- M: monotone, strictly increasing on `T ≥ 0`, and 1-Lipschitz (hence continuous; no jump). -/
theorem deltaT_mono :
    Monotone (deltaT : ℝ → ℝ) ∧ StrictMonoOn (deltaT : ℝ → ℝ) (Set.Ici 0) ∧
      ∀ a b : ℝ, |deltaT a - deltaT b| ≤ |a - b| := by
  refine ⟨fun a b hab => ?_, fun a ha b hb hab => ?_, fun a b => ?_⟩
  · simp only [deltaT_real]; exact max_le_max le_rfl hab
  · simp only [Set.mem_Ici] at ha hb
    simp only [deltaT_real, max_eq_right ha, max_eq_right hb]; exact hab
  · simp only [deltaT_real]
    rw [max_comm 0 a, max_comm 0 b]
    exact abs_max_sub_max_le_abs a b 0

/-- U: Kelvin/Celsius. The kernel's `max(0, T)` is `max(0, ofCelsius T - ofCelsius 0)` taken as
a temperature difference, and `max(0, T_K - 273.15)` with `T_K` the kelvin reading. -/
@[eemt_unit_bridge] theorem deltaT_units (c : ℝ) :
    deltaT c = max 0 ((AbsTemp.ofCelsius c - AbsTemp.ofCelsius 0 : Qty Dim.temp).si) ∧
      deltaT c = max 0 ((AbsTemp.ofCelsius c).kelvin - 273.15) := by
  rw [deltaT_real, AbsTemp.ofCelsius_sub_ofCelsius]
  refine ⟨by ring_nf, ?_⟩
  simp only [AbsTemp.ofCelsius]; ring_nf

/-- E: the legacy branch form `if T > 0 then T else 0` (reemt.sh:197) is the `max` form. -/
theorem deltaTReemt_eq (T : ℝ) : Legacy.deltaTReemt T = deltaT T := by
  rw [Legacy.deltaTReemt_real, deltaT_real]
  split_ifs with h
  · exact (max_eq_right h.le).symm
  · exact (max_eq_left (not_lt.mp h)).symm

/-- E (refutation of docs/workflows/index.md:451): `max(0, T - 273.15)` is 0 for every
`T ≤ 273.15`; read with `T` in °C it differs from `deltaT` at every `0 < T ≤ 273.15`. -/
@[eemt_divergence] theorem deltaTDocsK_zero {T : ℝ} (hT : T ≤ 273.15) :
    Doc.deltaTDocsK T = 0 ∧ (0 < T → Doc.deltaTDocsK T ≠ deltaT T) := by
  have h0 : Doc.deltaTDocsK T = 0 := by
    rw [Doc.deltaTDocsK_real]; exact max_eq_left (by linarith)
  refine ⟨h0, fun hp => ?_⟩
  rw [h0, deltaT_real, max_eq_right hp.le]; exact hp.ne

/-- X (SDR-006 B): with `T_ref = 273 K` the result is `deltaT T + 0.15` for every `T ≥ 0 °C`. -/
@[eemt_divergence] theorem deltaT273_eq {T : ℝ} (hT : 0 ≤ T) :
    Doc.deltaT273 T = deltaT T + 0.15 := by
  rw [Doc.deltaT273_real, deltaT_real, max_eq_right hT, max_eq_right (by linarith)]

/-! ## `npp_eemt.e_ppt` -/

@[eemt_bridge] theorem ePpt_real' (f dT : ℝ) : ePpt f dT = f * 4180.0 * dT := rfl

@[eemt_bridge] theorem ePpt_real (f dT : ℝ) : ePpt f dT = f * 4180 * dT := by
  rw [ePpt_real']; norm_num

@[eemt_bridge] theorem Legacy.ePptReemt_real (f dT : ℝ) :
    Legacy.ePptReemt f dT = f * 4185.5 * dT := rfl

@[eemt_bridge] theorem Doc.ePpt4187_real (f dT : ℝ) : Doc.ePpt4187 f dT = f * 4187 * dT := by
  show f * (4187.0 : ℝ) * dT = _; norm_num

@[eemt_bridge] theorem Doc.ePptDensity_real (f dT : ℝ) :
    Doc.ePptDensity f dT = 1000 * (f / 1000) * 4180 * dT := by
  show (1000.0 : ℝ) * (f / 1000.0) * 4180.0 * dT = _; norm_num; left; ring

@[eemt_bridge] theorem Doc.ePptNotebook_real (f dT : ℝ) :
    Doc.ePptNotebook f dT = f / 1000 * 4180 * dT := by
  show f / (1000.0 : ℝ) * 4180.0 * dT = _; norm_num

/-- W (restated): no partial operation; continuous in `(f, dT)`. -/
theorem ePpt_continuous : Continuous (fun p : ℝ × ℝ => ePpt p.1 p.2) := by
  simp only [ePpt_real]; fun_prop

/-- U: with `F = ρ_w · (f mm)` (1 mm of water = 1 kg m⁻²), `c_w = 4180 J kg⁻¹ K⁻¹` and `dT` in
K, the product `F c_w ΔT` read in J m⁻² is the kernel. -/
@[eemt_unit_bridge] theorem ePpt_units (f dT : ℝ) :
    (((rhoWater * Qty.of f millimeter : Qty Dim.arealMass) * cWaterQ) * Qty.of dT kelvin :
        Qty Dim.energyPerArea).valIn jPerM2 = ePpt f dT := by
  simp only [rhoWater, cWaterQ, Qty.valIn, Qty.mul_si, Qty.of_si, kgPerM3, millimeter, jPerKgK,
    jPerM2, kelvin, joule, kilogram, meter, Unit.div_factor, Unit.mul_factor, ePpt_real]
  ring

/-- E: the documented density form `ρ_w · (f / 1000 m) · c_w · ΔT` equals the kernel. -/
theorem ePptDensity_eq (f dT : ℝ) : Doc.ePptDensity f dT = ePpt f dT := by
  rw [Doc.ePptDensity_real, ePpt_real]; ring

/-- B: non-negative for `f ≥ 0`, `dT ≥ 0`; negative for `f < 0 < dT` (why the clamp upstream
matters). -/
theorem ePpt_sign (f dT : ℝ) :
    (0 ≤ f → 0 ≤ dT → 0 ≤ ePpt f dT) ∧ (f < 0 → 0 < dT → ePpt f dT < 0) := by
  rw [ePpt_real]
  refine ⟨fun hf hd => by positivity, fun hf hd => ?_⟩
  nlinarith

/-- M: monotone in `f` for `dT ≥ 0` and in `dT` for `f ≥ 0`; bilinear. -/
theorem ePpt_mono (f dT : ℝ) :
    (0 ≤ dT → Monotone fun f' => ePpt f' dT) ∧ (0 ≤ f → Monotone fun d' => ePpt f d') ∧
      (∀ a b : ℝ, ePpt (a + b) dT = ePpt a dT + ePpt b dT) ∧
      (∀ a b : ℝ, ePpt f (a + b) = ePpt f a + ePpt f b) := by
  refine ⟨fun hd a b hab => ?_, fun hf a b hab => ?_, fun a b => ?_, fun a b => ?_⟩
  · simp only [ePpt_real]; nlinarith
  · simp only [ePpt_real]; nlinarith
  · simp only [ePpt_real]; ring
  · simp only [ePpt_real]; ring

/-- L: zero at zero water or zero `ΔT`; composed with `deltaT`, zero whenever `T ≤ 0 °C`. -/
theorem ePpt_zero (f dT T : ℝ) :
    ePpt 0 dT = 0 ∧ ePpt f 0 = 0 ∧ (T ≤ 0 → ePpt f (deltaT T) = 0) := by
  refine ⟨by rw [ePpt_real]; ring, by rw [ePpt_real]; ring, fun hT => ?_⟩
  rw [(deltaT_bounds T).2.mpr hT, ePpt_real]; ring

/-- X (SDR-005): the code constant 4185.5 scales the kernel by `4185.5/4180` (+0.13 %). -/
@[eemt_divergence] theorem ePptReemt_eq (f dT : ℝ) :
    Legacy.ePptReemt f dT = (4185.5 / 4180) * ePpt f dT := by
  rw [Legacy.ePptReemt_real, ePpt_real]; ring

/-- X (SDR-056): the docs/notebook flux without `ρ_w` is the kernel divided by 1000. -/
@[eemt_divergence] theorem ePptNotebook_eq (f dT : ℝ) :
    Doc.ePptNotebook f dT = ePpt f dT / 1000 := by
  rw [Doc.ePptNotebook_real, ePpt_real]; ring

/-- X (SDR-005 C): `c_w = 4187` scales the kernel by `4187/4180`. -/
@[eemt_divergence] theorem ePpt4187_eq (f dT : ℝ) :
    Doc.ePpt4187 f dT = (4187 / 4180) * ePpt f dT := by
  rw [Doc.ePpt4187_real, ePpt_real]; ring

/-! ## `npp_eemt.e_ppt_trad_month` -/

@[eemt_bridge] theorem ePptTradMonth_real' (ppt pet T : ℝ) :
    ePptTradMonth ppt pet T = ePpt (fmax 0.0 (ppt - pet)) (deltaT T) := rfl

@[eemt_bridge] theorem ePptTradMonth_real (ppt pet T : ℝ) :
    ePptTradMonth ppt pet T = max 0 (ppt - pet) * 4180 * max 0 T := by
  rw [ePptTradMonth_real', ePpt_real, fmax_real, deltaT_real]; norm_num

@[eemt_bridge] theorem Legacy.ePptTradReemt_real (prcp petTrad tmean : ℝ) :
    Legacy.ePptTradReemt prcp petTrad tmean =
      if 0 < prcp then (if 0 < tmean then (prcp - petTrad * 10) * 4185.5 * tmean else 0)
      else 0 := by
  show (if (0.0 : ℝ) < prcp then
      (if (0.0 : ℝ) < tmean then (prcp - petTrad * 10.0) * 4185.5 * tmean else (0.0 : ℝ))
      else (0.0 : ℝ)) = _
  norm_num

@[eemt_bridge] theorem Legacy.ePptTradPython_real (prcp petTrad tmean : ℝ) :
    Legacy.ePptTradPython prcp petTrad tmean =
      if 0 < prcp then
        (if 0 < tmean then max 0 (prcp - petTrad * 10) * 4185.5 * tmean else 0)
      else 0 := by
  show (if (0.0 : ℝ) < prcp then
      (if (0.0 : ℝ) < tmean then fmax 0.0 (prcp - petTrad * 10.0) * 4185.5 * tmean
        else (0.0 : ℝ))
      else (0.0 : ℝ)) = _
  rw [fmax_real]; norm_num

@[eemt_bridge] theorem Doc.ePptTradPublished_real (ppt pet T : ℝ) :
    Doc.ePptTradPublished ppt pet T = if pet < ppt then (ppt - pet) * 4180 * T else 0 := by
  show (if pet < ppt then (ppt - pet) * (4180.0 : ℝ) * T else (0.0 : ℝ)) = _
  norm_num

/-- W (restated): no partial operation; continuous in `(PPT, PET, T)` (a product of two `max`
terms; no jump). -/
theorem ePptTradMonth_continuous :
    Continuous (fun p : ℝ × ℝ × ℝ => ePptTradMonth p.1 p.2.1 p.2.2) := by
  simp only [ePptTradMonth_real]; fun_prop

/-- B: non-negative for all real inputs, and zero iff `PPT ≤ PET` or `T ≤ 0`. -/
theorem ePptTradMonth_bounds (ppt pet T : ℝ) :
    0 ≤ ePptTradMonth ppt pet T ∧ (ePptTradMonth ppt pet T = 0 ↔ ppt ≤ pet ∨ T ≤ 0) := by
  rw [ePptTradMonth_real]
  have h1 := le_max_left 0 (ppt - pet)
  have h2 := le_max_left 0 T
  refine ⟨by positivity, ?_⟩
  rw [mul_eq_zero, mul_eq_zero, max_eq_left_iff, max_eq_left_iff]
  constructor
  · rintro ((h | h) | h)
    · left; linarith
    · norm_num at h
    · right; exact h
  · rintro (h | h)
    · left; left; linarith
    · right; exact h

/-- M: monotone in `PPT` and in `T`, antitone in `PET` (all non-strict because of the clamps). -/
theorem ePptTradMonth_mono (ppt pet T : ℝ) :
    Monotone (fun p => ePptTradMonth p pet T) ∧ Antitone (fun q => ePptTradMonth ppt q T) ∧
      Monotone (fun t => ePptTradMonth ppt pet t) := by
  have hT := le_max_left 0 T
  have hP := le_max_left 0 (ppt - pet)
  refine ⟨fun a b hab => ?_, fun a b hab => ?_, fun a b hab => ?_⟩
  · simp only [ePptTradMonth_real]
    have : max 0 (a - pet) ≤ max 0 (b - pet) := max_le_max le_rfl (by linarith)
    have h0 := le_max_left 0 (a - pet)
    nlinarith
  · simp only [ePptTradMonth_real]
    have : max 0 (ppt - b) ≤ max 0 (ppt - a) := max_le_max le_rfl (by linarith)
    have h0 := le_max_left 0 (ppt - b)
    nlinarith
  · simp only [ePptTradMonth_real]
    have : max 0 a ≤ max 0 b := max_le_max le_rfl hab
    have h0 := le_max_left 0 a
    nlinarith

/-- X (SDR-006 C): the unclamped reemt.sh form can be negative (witness `prcp = 20`,
`PET_Trad · 10 = 30`, `T = 20`: `-837100 J m⁻²`); for `prcp > 0`, `T > 0` it equals the clamped
form with the same constant iff `prcp ≥ PET_Trad · 10`; when `prcp = 0` or `T ≤ 0` (and
`PET_Trad ≥ 0`) both are 0. -/
@[eemt_divergence] theorem ePptTradReemt_div :
    Legacy.ePptTradReemt (20 : ℝ) 3 20 = -837100 ∧
      (∀ ppt petTrad T : ℝ, 0 < ppt → 0 < T →
        (Legacy.ePptTradReemt ppt petTrad T =
            (4185.5 / 4180) * ePptTradMonth ppt (petTrad * 10) T ↔ petTrad * 10 ≤ ppt)) ∧
      (∀ ppt petTrad T : ℝ, (ppt = 0 ∨ T ≤ 0) → 0 ≤ petTrad →
        Legacy.ePptTradReemt ppt petTrad T = 0 ∧ ePptTradMonth ppt (petTrad * 10) T = 0) := by
  refine ⟨?_, fun ppt petTrad T hp hT => ?_, fun ppt petTrad T h hq => ?_⟩
  · rw [Legacy.ePptTradReemt_real]; norm_num
  · rw [Legacy.ePptTradReemt_real, ePptTradMonth_real, max_eq_right hT.le]
    simp only [hp, hT, ↓reduceIte]
    constructor
    · intro h
      by_contra hc
      push Not at hc
      rw [max_eq_left (by linarith)] at h
      have : (ppt - petTrad * 10) * 4185.5 * T < 0 := by
        have : ppt - petTrad * 10 < 0 := by linarith
        nlinarith
      linarith
    · intro h
      rw [max_eq_right (by linarith)]; ring
  · have hc : ePptTradMonth ppt (petTrad * 10) T = 0 := by
      rw [(ePptTradMonth_bounds _ _ _).2]
      rcases h with h | h
      · left; rw [h]; linarith
      · right; exact h
    refine ⟨?_, hc⟩
    rw [Legacy.ePptTradReemt_real]
    rcases h with h | h
    · simp [h]
    · have : ¬ (0 < T) := not_lt.mpr h
      simp only [this, ↓reduceIte]; split_ifs <;> rfl

/-- X: the Python copies are the canonical kernel up to the constant 4185.5 and the PET scaling
(`PET_Trad · 10`), on `prcp > 0`, `T > 0`. -/
@[eemt_divergence] theorem ePptTradPython_eq {ppt petTrad T : ℝ} (hp : 0 < ppt) (hT : 0 < T) :
    Legacy.ePptTradPython ppt petTrad T = (4185.5 / 4180) * ePptTradMonth ppt (petTrad * 10) T := by
  rw [Legacy.ePptTradPython_real, ePptTradMonth_real, max_eq_right hT.le]
  simp only [hp, hT, ↓reduceIte]; ring

/-- X (SDR-006 D): the published unclamped form agrees with the kernel for `T ≥ 0` and is
negative (kernel: 0) in a wet month with `T < 0`. -/
@[eemt_divergence] theorem ePptTradPublished_div (ppt pet T : ℝ) :
    (0 ≤ T → Doc.ePptTradPublished ppt pet T = ePptTradMonth ppt pet T) ∧
      (pet < ppt → T < 0 → Doc.ePptTradPublished ppt pet T < 0 ∧
        ePptTradMonth ppt pet T = 0) := by
  refine ⟨fun hT => ?_, fun hw hT => ⟨?_, ?_⟩⟩
  · rw [Doc.ePptTradPublished_real, ePptTradMonth_real, max_eq_right hT]
    split_ifs with h
    · rw [max_eq_right (by linarith)]
    · rw [max_eq_left (by linarith)]; ring
  · rw [Doc.ePptTradPublished_real]
    simp only [hw, ↓reduceIte]
    have : 0 < ppt - pet := by linarith
    nlinarith
  · exact (ePptTradMonth_bounds _ _ _).2.mpr (Or.inr hT.le)

end EEMT
