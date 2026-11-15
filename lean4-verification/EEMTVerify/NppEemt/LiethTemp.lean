-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTVerify.NppEemt.Common
/-!
# `npp_eemt.lieth_temp`: Lieth (Miami) temperature-limited NPP

Kernel `EEMT.nppTemp` (EEMTKernel.NppEemt), canonical form of SDR-001 A:
`NPP_T = 3000 / (1 + exp(1.315 - 0.119 T))`, `T` in °C, g m⁻² yr⁻¹ dry matter.

What is proved here is a property of the formula over ℝ. It does not show that Lieth's regression
describes nature, nor that a Float evaluation stays within any bound of the real value.

Float/ℝ difference: `nppTemp (1e400 : Float) = 3000.0` exactly (exp underflows to 0), while over ℝ
`nppTemp T < 3000` for every `T`. Reference vectors stay inside the registry domain [-60, 60] °C.
-/
namespace EEMT
open Real Filter Topology

/-- Bridge 1: the kernel at ℝ, decimal literals kept. -/
@[eemt_bridge] theorem nppTemp_real' (T : ℝ) :
    nppTemp T = 3000.0 / (1.0 + Real.exp (1.315 - 0.119 * T)) := rfl

/-- Bridge 2: Mathlib numerals. -/
@[eemt_bridge] theorem nppTemp_real (T : ℝ) :
    nppTemp T = 3000 / (1 + Real.exp (1.315 - 0.119 * T)) := by
  rw [nppTemp_real']; norm_num

/-- W: the denominator never vanishes, so the division is a true division for every real `T`
(the kernel times its denominator is 3000). -/
theorem nppTemp_mul_denom (T : ℝ) :
    nppTemp T * (1 + Real.exp (1.315 - 0.119 * T)) = 3000 := by
  rw [nppTemp_real]
  have : (1 + Real.exp (1.315 - 0.119 * T)) ≠ 0 := by positivity
  field_simp

/-- B: positive. -/
theorem nppTemp_pos (T : ℝ) : 0 < nppTemp T := by
  rw [nppTemp_real]; positivity

/-- B: strictly below the asymptote 3000. -/
theorem nppTemp_lt_3000 (T : ℝ) : nppTemp T < 3000 := by
  rw [nppTemp_real]
  have h := Real.exp_pos (1.315 - 0.119 * T)
  rw [div_lt_iff₀ (by positivity)]
  nlinarith

/-- B: `0 < nppTemp T < 3000` for every real `T`. -/
theorem nppTemp_bounds (T : ℝ) : 0 < nppTemp T ∧ nppTemp T < 3000 :=
  ⟨nppTemp_pos T, nppTemp_lt_3000 T⟩

/-- M: strictly increasing on ℝ. -/
theorem nppTemp_strictMono : StrictMono (nppTemp : ℝ → ℝ) := by
  intro a b hab
  simp only [nppTemp_real]
  gcongr

/-- L: half the asymptote at `T = 1.315 / 0.119`. -/
theorem nppTemp_midpoint : nppTemp (1.315 / 0.119 : ℝ) = 1500 := by
  rw [nppTemp_real]
  have h : (1.315 : ℝ) - 0.119 * (1.315 / 0.119) = 0 := by norm_num
  rw [h, Real.exp_zero]; norm_num

/-- L: tends to 3000 as `T → +∞`. -/
theorem nppTemp_tendsto_atTop : Tendsto (nppTemp : ℝ → ℝ) atTop (𝓝 3000) := by
  have hlin : Tendsto (fun T : ℝ => 1.315 + (-0.119) * T) atTop atBot :=
    tendsto_atBot_add_const_left _ _ (Tendsto.const_mul_atTop_of_neg (by norm_num) tendsto_id)
  have hexp : Tendsto (fun T : ℝ => Real.exp (1.315 + (-0.119) * T)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hlin
  have hden : Tendsto (fun T : ℝ => 1 + Real.exp (1.315 + (-0.119) * T)) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add hexp
  have hq := (tendsto_const_nhds (x := (3000 : ℝ))).div hden (by norm_num)
  have e : (nppTemp : ℝ → ℝ) = fun T => 3000 / (1 + Real.exp (1.315 + (-0.119) * T)) := by
    funext T; rw [nppTemp_real]; ring_nf
  have h3 : (3000 : ℝ) / (1 + 0) = 3000 := by norm_num
  rw [h3] at hq
  rw [e]; exact hq

/-- L: tends to 0 as `T → -∞`. -/
theorem nppTemp_tendsto_atBot : Tendsto (nppTemp : ℝ → ℝ) atBot (𝓝 0) := by
  have hlin : Tendsto (fun T : ℝ => 1.315 + (-0.119) * T) atBot atTop :=
    tendsto_atTop_add_const_left _ _ (Tendsto.const_mul_atBot_of_neg (by norm_num) tendsto_id)
  have hden : Tendsto (fun T : ℝ => 1 + Real.exp (1.315 + (-0.119) * T)) atBot atTop :=
    tendsto_atTop_add_const_left _ _ (Real.tendsto_exp_atTop.comp hlin)
  have hq := (tendsto_const_nhds (x := (3000 : ℝ))).div_atTop hden
  have e : (nppTemp : ℝ → ℝ) = fun T => 3000 / (1 + Real.exp (1.315 + (-0.119) * T)) := by
    funext T; rw [nppTemp_real]; ring_nf
  rw [e]; exact hq

/-- Lieth NPP as a quantity: an absolute air temperature in, a dry-matter mass flux out. -/
noncomputable def nppTempQ (t : Units.AbsTemp) : Units.Qty Units.Dim.massFlux :=
  Units.Qty.of (nppTemp t.toCelsius) Units.gPerM2PerYr

/-- U: the kernel takes the Celsius reading of the air temperature and returns g m⁻² yr⁻¹; in SI
that is `nppTemp T / 1000 / (365 · 86400)` kg m⁻² s⁻¹. -/
@[eemt_unit_bridge] theorem nppTemp_units (T : ℝ) :
    (nppTempQ (Units.AbsTemp.ofCelsius T)).valIn Units.gPerM2PerYr = nppTemp T ∧
      (nppTempQ (Units.AbsTemp.ofCelsius T)).si = nppTemp T / 1000 / (365 * 86400) := by
  refine ⟨by simp [nppTempQ], ?_⟩
  simp only [nppTempQ, Units.AbsTemp.toCelsius_ofCelsius, Units.Qty.of_si, Units.gPerM2PerYr,
    Units.Unit.div_factor, Units.Unit.mul_factor, Units.gram, Units.meter, Units.year365]
  ring

/-! ## Documented forms (SDR-001 options B and C) -/

/-- The point where the misprinted denominator `1 - exp(1.315 - 0.119 T)` vanishes. -/
noncomputable def nppTempT0 : ℝ := 1.315 / 0.119

@[eemt_bridge] theorem Doc.nppTempMinus_real (T : ℝ) :
    Doc.nppTempMinus T = 3000 / (1 - Real.exp (1.315 - 0.119 * T)) := by
  show (3000.0 : ℝ) / (1.0 - Real.exp (1.315 - 0.119 * T)) = _; norm_num

@[eemt_bridge] theorem Doc.nppTempOneMinus_real (T : ℝ) :
    Doc.nppTempOneMinus T = 3000 * (1 - Real.exp (1.315 - 0.119 * T)) := by
  show (3000.0 : ℝ) * (1.0 - Real.exp (1.315 - 0.119 * T)) = _; norm_num

@[eemt_helper] theorem nppTemp_arg_pos {T : ℝ} (hT : T < nppTempT0) : 0 < 1.315 - 0.119 * T := by
  unfold nppTempT0 at hT
  rw [lt_div_iff₀ (by norm_num)] at hT
  linarith

@[eemt_helper] theorem nppTemp_arg_neg {T : ℝ} (hT : nppTempT0 < T) : 1.315 - 0.119 * T < 0 := by
  unfold nppTempT0 at hT
  rw [div_lt_iff₀ (by norm_num)] at hT
  linarith

/-- E (refutation of docs/workflows/index.md:110 and the VZJ p. 8 misprint), part 1: the
denominator of `3000 / (1 - exp(1.315 - 0.119 T))` is zero at `T0 = 1.315 / 0.119`. -/
theorem nppTempMinus_denom_zero : 1 - Real.exp (1.315 - 0.119 * nppTempT0) = 0 := by
  have : (1.315 : ℝ) - 0.119 * nppTempT0 = 0 := by unfold nppTempT0; norm_num
  rw [this, Real.exp_zero]; norm_num

/-- E, part 2: the misprinted form is negative below `T0`. -/
theorem nppTempMinus_neg {T : ℝ} (hT : T < nppTempT0) : Doc.nppTempMinus T < 0 := by
  rw [Doc.nppTempMinus_real]
  have h1 : 1 < Real.exp (1.315 - 0.119 * T) := Real.one_lt_exp_iff.mpr (nppTemp_arg_pos hT)
  exact div_neg_of_pos_of_neg (by norm_num) (by linarith)

/-- E, part 3: the misprinted form exceeds the asymptote 3000 above `T0`. -/
theorem nppTempMinus_gt_3000 {T : ℝ} (hT : nppTempT0 < T) : 3000 < Doc.nppTempMinus T := by
  rw [Doc.nppTempMinus_real]
  have h1 : Real.exp (1.315 - 0.119 * T) < 1 := Real.exp_lt_one_iff.mpr (nppTemp_arg_neg hT)
  have h2 := Real.exp_pos (1.315 - 0.119 * T)
  rw [lt_div_iff₀ (by linarith)]
  nlinarith

/-- E: the misprinted form differs from the kernel at every real `T` (at `T0` Lean's `x / 0 = 0`
gives 0, the kernel 1500). -/
@[eemt_divergence] theorem nppTempMinus_ne (T : ℝ) : Doc.nppTempMinus T ≠ nppTemp T := by
  rcases lt_trichotomy T nppTempT0 with h | h | h
  · exact ne_of_lt ((nppTempMinus_neg h).trans (nppTemp_pos T))
  · subst h
    rw [Doc.nppTempMinus_real, nppTempMinus_denom_zero, div_zero]
    exact (nppTemp_pos _).ne
  · exact ne_of_gt ((nppTemp_lt_3000 T).trans (nppTempMinus_gt_3000 h))

/-- E (refutation of docs/api/parameters.md:308): `3000 (1 - exp(1.315 - 0.119 T))` lies strictly
below the kernel for every real `T`. -/
@[eemt_divergence] theorem nppTempOneMinus_lt (T : ℝ) : Doc.nppTempOneMinus T < nppTemp T := by
  rw [Doc.nppTempOneMinus_real, nppTemp_real]
  have he := Real.exp_pos (1.315 - 0.119 * T)
  rw [lt_div_iff₀ (by positivity)]
  nlinarith [sq_pos_of_pos he]

/-- E: and it is negative below `T0`. -/
theorem nppTempOneMinus_neg {T : ℝ} (hT : T < nppTempT0) : Doc.nppTempOneMinus T < 0 := by
  rw [Doc.nppTempOneMinus_real]
  have h1 : 1 < Real.exp (1.315 - 0.119 * T) := Real.one_lt_exp_iff.mpr (nppTemp_arg_pos hT)
  nlinarith

/-! ## Legacy guard (`eemt/eemt/reemt.sh:199`, SDR-002) -/

@[eemt_bridge] theorem Legacy.nppTradReemt_real (tmean tmax tmin : ℝ) :
    Legacy.nppTradReemt tmean tmax tmin =
      if 0 < tmean then 3000 / (1 + Real.exp (1.315 - 0.119 * (tmax + tmin) / 2)) else 0 := by
  show (if (0.0 : ℝ) < tmean then
      (3000.0 : ℝ) / (1.0 + Real.exp (1.315 - 0.119 * (tmax + tmin) / 2.0)) else 0.0) = _
  norm_num

/-- X: with `tmean = (tmax + tmin)/2`, the legacy line is `if T > 0 then nppTemp T else 0`. -/
@[eemt_divergence] theorem nppTradReemt_eq (tmax tmin : ℝ) :
    Legacy.nppTradReemt ((tmax + tmin) / 2) tmax tmin =
      if 0 < (tmax + tmin) / 2 then nppTemp ((tmax + tmin) / 2) else 0 := by
  rw [Legacy.nppTradReemt_real, nppTemp_real]
  have : (1.315 : ℝ) - 0.119 * (tmax + tmin) / 2 = 1.315 - 0.119 * ((tmax + tmin) / 2) := by ring
  rw [this]

/-- X: the legacy guard agrees with the kernel on `T > 0` and is 0 (while `nppTemp T > 0`) on
`T ≤ 0`; it jumps at `T = 0` (no continuity is claimed). -/
@[eemt_divergence] theorem nppTradReemt_guard (tmax tmin : ℝ) :
    (0 < (tmax + tmin) / 2 →
        Legacy.nppTradReemt ((tmax + tmin) / 2) tmax tmin = nppTemp ((tmax + tmin) / 2)) ∧
      ((tmax + tmin) / 2 ≤ 0 →
        Legacy.nppTradReemt ((tmax + tmin) / 2) tmax tmin = 0 ∧
          0 < nppTemp ((tmax + tmin) / 2)) := by
  rw [nppTradReemt_eq]
  refine ⟨fun h => by simp only [h, ↓reduceIte],
    fun h => ⟨by simp only [not_lt.mpr h, ↓reduceIte], nppTemp_pos _⟩⟩

end EEMT
