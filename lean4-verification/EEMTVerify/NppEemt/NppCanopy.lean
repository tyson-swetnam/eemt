-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTVerify.NppEemt.NppTopo
/-!
# `npp_eemt.npp_canopy` (VZJ Eq. 12) and `npp_eemt.npp_modis` (SDR-053 A)

`EEMT.nppCanopy h = 196 + 36 h - (0.61 h - 12.0933)²` is the NPP of the experimental
EEMT_TOPO-VEG binding (SDR-050 A). `EEMT.nppModisDryMatter dn = dn · 0.0001 / 0.45` converts the
MOD17A3 stored value to dry matter in kg m⁻² yr⁻¹.
-/
namespace EEMT
open NppEemt _root_.EEMT.Units

/-! ## `npp_eemt.npp_canopy` -/

@[eemt_bridge] theorem nppCanopy_real' (h : ℝ) :
    nppCanopy h = 196.0 + 36.0 * h - (0.61 * h - 12.0933) * (0.61 * h - 12.0933) := rfl

@[eemt_bridge] theorem nppCanopy_real (h : ℝ) :
    nppCanopy h = 196 + 36 * h - (0.61 * h - 12.0933) ^ 2 := by
  rw [nppCanopy_real', sq]; norm_num

@[eemt_bridge] theorem Doc.nppCanopyExpanded_real (h : ℝ) :
    Doc.nppCanopyExpanded h = 49.75209511 + 50.753826 * h - 0.3721 * h ^ 2 := by
  show (49.75209511 : ℝ) + 50.753826 * h - 0.3721 * (h * h) = _; rw [sq]

@[eemt_bridge] theorem Doc.nppCanopyDocsCubic_real (h : ℝ) :
    Doc.nppCanopyDocsCubic h = 196 + 36 * h - 0.61 * h ^ 2 - 12.09 * h ^ 3 := by
  show (196.0 : ℝ) + 36.0 * h - 0.61 * (h * h) - 12.09 * (h * h * h) = _; norm_num; ring

/-- W (restated): a polynomial; continuous on ℝ. -/
theorem nppCanopy_continuous : Continuous (nppCanopy : ℝ → ℝ) := by
  have e : (nppCanopy : ℝ → ℝ) = fun h => 196 + 36 * h - (0.61 * h - 12.0933) ^ 2 :=
    funext nppCanopy_real
  rw [e]; fun_prop

/-- E: the expanded form, a distinct definition, equals Eq. 12 for every `h`. -/
theorem nppCanopy_eq_expanded (h : ℝ) : nppCanopy h = Doc.nppCanopyExpanded h := by
  rw [nppCanopy_real, Doc.nppCanopyExpanded_real]; ring

/-- M: strictly increasing on `[0, 50.753826 / 0.7442]` (about `[0, 68.199]` m). -/
theorem nppCanopy_strictMonoOn :
    StrictMonoOn (nppCanopy : ℝ → ℝ) (Set.Icc 0 (50.753826 / 0.7442)) := by
  intro a ha b hb hab
  simp only [Set.mem_Icc] at ha hb
  rw [nppCanopy_eq_expanded, nppCanopy_eq_expanded, Doc.nppCanopyExpanded_real,
    Doc.nppCanopyExpanded_real]
  have hb' : b * 0.7442 ≤ 50.753826 := by
    have := hb.2; rw [le_div_iff₀ (by norm_num)] at this; linarith
  nlinarith

/-- B: on `[0, 26]`, `49.75209511 ≤ nppCanopy h ≤ nppCanopy 26`. -/
theorem nppCanopy_bounds {h : ℝ} (h0 : 0 ≤ h) (h26 : h ≤ 26) :
    49.75209511 ≤ nppCanopy h ∧ nppCanopy h ≤ nppCanopy 26 := by
  have hmem : ∀ x : ℝ, 0 ≤ x → x ≤ 26 → x ∈ Set.Icc (0 : ℝ) (50.753826 / 0.7442) :=
    fun x hx0 hx26 => ⟨hx0, by rw [le_div_iff₀ (by norm_num)]; linarith⟩
  have h0v : nppCanopy (0 : ℝ) = 49.75209511 := by rw [nppCanopy_real]; norm_num
  constructor
  · rw [← h0v]
    exact nppCanopy_strictMonoOn.monotoneOn (hmem 0 le_rfl (by norm_num)) (hmem h h0 h26) h0
  · exact nppCanopy_strictMonoOn.monotoneOn (hmem h h0 h26) (hmem 26 (by norm_num) le_rfl) h26

/-- E (refutation of docs/workflows/index.md:578): the documented cubic is negative for every
`h ≥ 3`, while Eq. 12 is positive on `[0, 26]`; so they differ on `[3, 26]`. -/
@[eemt_divergence] theorem nppCanopyDocsCubic_ne {h : ℝ} (h3 : 3 ≤ h) :
    Doc.nppCanopyDocsCubic h < 0 ∧ (h ≤ 26 → Doc.nppCanopyDocsCubic h ≠ nppCanopy h) := by
  have hc : Doc.nppCanopyDocsCubic h < 0 := by
    rw [Doc.nppCanopyDocsCubic_real]
    nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ h - 3) (by linarith : (0 : ℝ) ≤ h))
      (by linarith : (0 : ℝ) ≤ h)]
  refine ⟨hc, fun h26 => ?_⟩
  have := (nppCanopy_bounds (by linarith) h26).1
  exact ne_of_lt (by linarith)

/-! ## `npp_eemt.npp_modis` -/

@[eemt_bridge] theorem nppModisDryMatter_real' (dn : ℝ) :
    nppModisDryMatter dn = dn * 0.0001 / 0.45 := rfl

@[eemt_bridge] theorem nppModisDryMatter_real (dn : ℝ) :
    nppModisDryMatter dn = dn / 4500 := by
  rw [nppModisDryMatter_real']; norm_num; ring

@[eemt_bridge] theorem eBioFlux_real' (x : ℝ) : eBioFlux x = x * 22000000.0 := rfl

@[eemt_bridge] theorem eBioFlux_real (x : ℝ) : eBioFlux x = x * 22000000 := by
  rw [eBioFlux_real']; norm_num

@[eemt_bridge] theorem Doc.nppModisClipped_real (dn : ℝ) :
    Doc.nppModisClipped dn = max 0 (min 5 (nppModisDryMatter dn)) := by
  show fmax (0.0 : ℝ) (fmin 5.0 (nppModisDryMatter dn)) = _
  rw [fmax_real, fmin_real]; norm_num

/-- W (restated): the division by the carbon fraction is a true division (`f_C = 0.45 ≠ 0`). -/
theorem nppModisDryMatter_mul (dn : ℝ) : nppModisDryMatter dn * 0.45 = dn * 0.0001 := by
  rw [nppModisDryMatter_real]; ring

/-- U (restated): kg m⁻² yr⁻¹ to g m⁻² yr⁻¹ is a factor 1000 (carbon and dry matter share the
mass dimension, so the carbon fraction is a dimensionless ratio). -/
@[eemt_unit_bridge] theorem nppModis_units (dn : ℝ) :
    (Qty.of (nppModisDryMatter dn) kgPerM2PerYr).valIn gPerM2PerYr =
      1000 * nppModisDryMatter dn := by
  simp only [Qty.valIn, Qty.of_si, gPerM2PerYr, kgPerM2PerYr, Unit.div_factor, Unit.mul_factor,
    gram, kilogram, meter, year365]
  field_simp

/-- M: strictly increasing in `DN`; the documented clipped form is monotone with range
`[0, 5]`. -/
theorem nppModis_mono :
    StrictMono (nppModisDryMatter : ℝ → ℝ) ∧ Monotone (Doc.nppModisClipped : ℝ → ℝ) ∧
      ∀ dn : ℝ, 0 ≤ Doc.nppModisClipped dn ∧ Doc.nppModisClipped dn ≤ 5 := by
  have hs : StrictMono (nppModisDryMatter : ℝ → ℝ) := by
    intro a b hab; simp only [nppModisDryMatter_real]; linarith
  refine ⟨hs, fun a b hab => ?_, fun dn => ?_⟩
  · simp only [Doc.nppModisClipped_real]
    exact max_le_max le_rfl (min_le_min le_rfl (hs.monotone hab))
  · rw [Doc.nppModisClipped_real]
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- X (SDR-053): E_BIO from dry matter is `1/0.45` times E_BIO with `h_BIO` applied to the
carbon mass directly. -/
@[eemt_divergence] theorem eBio_modis_carbon (dn : ℝ) :
    eBioFlux (nppModisDryMatter dn) = (1 / 0.45) * eBioFlux (dn * 0.0001) := by
  rw [eBioFlux_real, eBioFlux_real, nppModisDryMatter_real]; ring

end EEMT
