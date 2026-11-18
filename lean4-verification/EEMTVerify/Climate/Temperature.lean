-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTVerify.Climate.Bridges
import EEMTVerify.Climate.Units
/-!
# Climate family: temperature rows

Rows `climate.lapse_adjust`, `climate.mean_temperature`, `climate.solar_index`,
`climate.solar_index_domain_mean_proxy`, `climate.solar_temperature_term`,
`climate.topo_temperature`, `climate.reference_elevation`, `climate.diurnal_temperature`.

Every theorem is about the kernels at ℝ (`EEMTKernel.Climate`, `EEMTKernel.ClimateLegacy`); it
says nothing about how well a lapse rate or the VZJ temperature model describes nature, nor about
Float rounding. Float/ℝ differences relevant here: `x / 0` (ℝ gives 0, Float gives ±inf or NaN),
so `S = 0`, `S_flat = 0`, `LAI_max = 0` stay out of the reference vectors.

`Doc.*` definitions transcribe a documented or published form so that it can be compared with the
kernel as a second, distinct definition.
-/
namespace EEMT.Climate
open Real Finset Filter Topology

/-! ## `climate.lapse_adjust` -/

/-- W (restated): the kernel is a polynomial, hence continuous on all of ℝ⁴ (no division, no
branch). -/
theorem lapseAdjust_continuous :
    Continuous (fun p : ℝ × ℝ × ℝ × ℝ => lapseAdjust p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  simp only [lapseAdjust_real]; fun_prop

/-- L: no adjustment at the reference elevation. -/
theorem lapseAdjust_at_ref (G T zr : ℝ) : lapseAdjust G T zr zr = T := by
  rw [lapseAdjust_real]; ring

/-- M: strictly decreasing in elevation for a positive lapse rate. -/
theorem lapseAdjust_strictAnti_z {G : ℝ} (hG : 0 < G) (T zr : ℝ) :
    StrictAnti (fun z : ℝ => lapseAdjust G T zr z) := by
  intro a b hab; simp only [lapseAdjust_real]; nlinarith

/-- M: slope 1 in the reference temperature. -/
theorem lapseAdjust_strictMono_T (G zr z : ℝ) :
    StrictMono (fun T : ℝ => lapseAdjust G T zr z) := by
  intro a b hab; simp only [lapseAdjust_real]; linarith

/-- B: the adjustment is at most `G · D` when `|z - z_ref| ≤ D`. -/
theorem lapseAdjust_abs_sub_le {G D : ℝ} (hG : 0 ≤ G) (T zr z : ℝ) (hD : |z - zr| ≤ D) :
    |lapseAdjust G T zr z - T| ≤ G * D := by
  rw [lapseAdjust_real]
  have e : T - G * (z - zr) - T = -(G * (z - zr)) := by ring
  rw [e, abs_neg, abs_mul, abs_of_nonneg hG]
  exact mul_le_mul_of_nonneg_left hD hG

/-- B: with the default rate 0.00649 °C m⁻¹ and `|z - z_ref| ≤ 4000` m the adjustment is at most
25.96 °C. -/
theorem lapseAdjust_default_abs_sub_le (T zr z : ℝ) (hD : |z - zr| ≤ 4000) :
    |lapseAdjust lapseRateDefault T zr z - T| ≤ 25.96 := by
  have hG : (0 : ℝ) ≤ lapseRateDefault := by rw [lapseRateDefault_real]; norm_num
  have h := lapseAdjust_abs_sub_le hG T zr z hD
  have e : (lapseRateDefault : ℝ) * 4000 = 25.96 := by rw [lapseRateDefault_real]; norm_num
  linarith

/-- B (both parts): the general bound and the default-rate instance. -/
theorem lapseAdjust_bounds :
    (∀ G D T zr z : ℝ, 0 ≤ G → |z - zr| ≤ D → |lapseAdjust G T zr z - T| ≤ G * D) ∧
      (∀ T zr z : ℝ, |z - zr| ≤ 4000 → |lapseAdjust lapseRateDefault T zr z - T| ≤ 25.96) :=
  ⟨fun _ _ T zr z hG hD => lapseAdjust_abs_sub_le hG T zr z hD,
    fun T zr z hD => lapseAdjust_default_abs_sub_le T zr z hD⟩

namespace Doc
/-- docs/algorithms/climate-integration.md:195: `T + (-6.5) (z - z_ref) / 1000`. -/
noncomputable def lapseClimateDocs (T zr z : ℝ) : ℝ := T + (-6.5) * (z - zr) / 1000
/-- docs/workflows/index.md:301-307: `T - (-6.5) ((z - z_b) / 1000)` (sign error). -/
noncomputable def lapseWorkflowsDocs (T zb z : ℝ) : ℝ := T - (-6.5) * ((z - zb) / 1000)
end Doc

/-- E: the climate-integration docs form is the kernel with `Γ = 0.0065`, and it differs from the
default 0.00649 by exactly `-0.00001 (z - z_ref)`. -/
theorem lapseClimateDocs_eq (T zr z : ℝ) :
    Doc.lapseClimateDocs T zr z = lapseAdjust 0.0065 T zr z ∧
      lapseAdjust 0.0065 T zr z - lapseAdjust lapseRateDefault T zr z = -(0.00001 * (z - zr)) := by
  refine ⟨?_, ?_⟩
  · rw [Doc.lapseClimateDocs, lapseAdjust_real]; ring
  · rw [lapseAdjust_real, lapseAdjust_real, lapseRateDefault_real]; ring

/-- Finding (docs/workflows/index.md:301-307): the documented form is `T + 0.0065 (z - z_b)`,
strictly increasing in `z`, and equals the canonical form only at `z = z_b`. -/
@[eemt_divergence] theorem lapseWorkflowsDocs_diverges (T zb : ℝ) :
    (∀ z, Doc.lapseWorkflowsDocs T zb z = T + 0.0065 * (z - zb)) ∧
      StrictMono (fun z => Doc.lapseWorkflowsDocs T zb z) ∧
      (∀ z, Doc.lapseWorkflowsDocs T zb z = lapseAdjust 0.0065 T zb z ↔ z = zb) := by
  refine ⟨fun z => by rw [Doc.lapseWorkflowsDocs]; ring, ?_, fun z => ?_⟩
  · intro a b h; simp only [Doc.lapseWorkflowsDocs]; linarith
  · rw [Doc.lapseWorkflowsDocs, lapseAdjust_real]
    constructor
    · intro h; linarith
    · intro h; subst h; ring

/-- Transcription check, not a theorem: `Legacy.lapseReemt` (reemt.sh:141-142 on master and the
Python copies) is written as the canonical kernel at the default rate, so they agree by `rfl` for
every carrier (Float included). Tagged as a bridge and not counted. -/
@[eemt_bridge] theorem lapseReemt_eq_default {α : Type} [Elem α] (T zr z : α) :
    Legacy.lapseReemt T zr z = lapseAdjust lapseRateDefault T zr z := rfl

/-- X: affine commutation with resampling. For weights summing to 1, adjusting each source cell
and resampling equals resampling `T` and `z_ref` with the same weights and adjusting once. -/
theorem lapseAdjust_affine_sum {n : ℕ} (w T zr : Fin n → ℝ) (hw : ∑ i, w i = 1) (G z : ℝ) :
    ∑ i, w i * lapseAdjust G (T i) (zr i) z =
      lapseAdjust G (∑ i, w i * T i) (∑ i, w i * zr i) z := by
  simp only [lapseAdjust_real]
  have e : ∀ i, w i * (T i - G * (z - zr i)) = w i * T i - (G * z) * w i + G * (w i * zr i) :=
    fun i => by ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hw]
  ring

/-- The lapse term as a quantity: a lapse rate (K m⁻¹) times an elevation difference (m) is a
temperature difference (K). -/
noncomputable def lapseDeltaQ (G : Units.Qty Units.Dim.lapseRate) (z zr : Units.Qty Units.Dim.length) :
    Units.Qty Units.Dim.temp := G * (z - zr)

/-- U: the lapse term is (K m⁻¹) × m = K, a temperature difference added to an absolute
temperature; a rate given per km is the same kernel with `Γ / 1000`. -/
@[eemt_unit_bridge] theorem lapseAdjust_units (G T zr z Gkm : ℝ) :
    Units.AbsTemp.ofCelsius (lapseAdjust G T zr z) =
        Units.AbsTemp.ofCelsius T +
          (-(lapseDeltaQ (Units.Qty.of G Units.kelvinPerMeter) (Units.Qty.of z Units.meter)
              (Units.Qty.of zr Units.meter))) ∧
      (Units.Qty.of Gkm Units.kelvinPerKm).valIn Units.kelvinPerMeter = Gkm / 1000 ∧
      lapseAdjust (Gkm / 1000) T zr z = T - Gkm * ((z - zr) / 1000) := by
  refine ⟨?_, ?_, ?_⟩
  · ext
    show lapseAdjust G T zr z + 273.15 =
      (T + 273.15) + -((G * (1 / 1)) * (z * 1 - zr * 1))
    rw [lapseAdjust_real]; ring
  · simp only [Units.Qty.valIn, Units.Qty.of_si, Units.kelvinPerKm, Units.kelvinPerMeter,
      Units.kelvin, Units.meter, Units.kilometer, Units.Unit.div_factor]
    ring
  · rw [lapseAdjust_real]; ring

/-! ## `climate.mean_temperature` -/

/-- W (restated): continuous on ℝ² (division by the literal 2.0 only). -/
theorem meanTemp_continuous : Continuous (fun p : ℝ × ℝ => meanTemp p.1 p.2) := by
  simp only [meanTemp_real]; fun_prop

/-- B: the mean lies between the extremes. -/
theorem meanTemp_between {a b : ℝ} (h : a ≤ b) : a ≤ meanTemp a b ∧ meanTemp a b ≤ b := by
  rw [meanTemp_real]; constructor <;> linarith

/-- L: idempotent and symmetric. -/
theorem meanTemp_self_comm (a b : ℝ) : meanTemp a a = a ∧ meanTemp a b = meanTemp b a := by
  simp only [meanTemp_real]; constructor <;> ring

/-- X: the mean commutes with the lapse adjustment. -/
theorem meanTemp_lapse_comm (G a b zr z : ℝ) :
    meanTemp (lapseAdjust G a zr z) (lapseAdjust G b zr z) = lapseAdjust G (meanTemp a b) zr z := by
  simp only [meanTemp_real, lapseAdjust_real]; ring

/-- U: an affine quantity. Shifting both inputs shifts the mean, and the mean of two absolute
temperatures in kelvin is the absolute temperature of the Celsius mean. -/
@[eemt_unit_bridge] theorem meanTemp_units (a b c : ℝ) :
    meanTemp (a + c) (b + c) = meanTemp a b + c ∧
      (Units.AbsTemp.ofCelsius (meanTemp a b)).kelvin =
        meanTemp (Units.AbsTemp.ofCelsius a).kelvin (Units.AbsTemp.ofCelsius b).kelvin := by
  simp only [meanTemp_real, Units.AbsTemp.ofCelsius]; constructor <;> ring

/-! ## `climate.solar_index` -/

/-- W: for `S_flat ≠ 0` the kernel is a true quotient. -/
theorem solarIndex_mul_cancel {f : ℝ} (hf : f ≠ 0) (t : ℝ) : solarIndex t f * f = t := by
  rw [solarIndex_real]; field_simp

/-- B: non-negative for a non-negative numerator and a positive denominator. -/
theorem solarIndex_nonneg {t f : ℝ} (ht : 0 ≤ t) (hf : 0 < f) : 0 ≤ solarIndex t f := by
  rw [solarIndex_real]; positivity

/-- L: a pixel that receives what the flat surface receives has `S_i = 1`. -/
theorem solarIndex_self {S : ℝ} (hS : 0 < S) : solarIndex S S = 1 := by
  rw [solarIndex_real]; exact div_self hS.ne'

/-- M: strictly increasing in `S_topo`, strictly decreasing in `S_flat > 0`. -/
theorem solarIndex_mono :
    (∀ f : ℝ, 0 < f → StrictMono (fun s => solarIndex s f)) ∧
      (∀ t : ℝ, 0 < t → StrictAntiOn (fun f => solarIndex t f) (Set.Ioi 0)) := by
  refine ⟨fun f hf a b h => ?_, fun t ht a ha b hb h => ?_⟩
  · simp only [solarIndex_real]; exact div_lt_div_of_pos_right h hf
  · simp only [solarIndex_real]; exact div_lt_div_of_pos_left ht ha h

/-- U: dimensionless. A common factor cancels (Wh m⁻² versus J m⁻², `k = 3600`), and the quotient
of two energy-per-area quantities read in any one unit is the kernel. -/
@[eemt_unit_bridge] theorem solarIndex_units (a b k : ℝ) (hk : k ≠ 0)
    (u : Units.Unit Units.Dim.energyPerArea) :
    solarIndex (k * a) (k * b) = solarIndex a b ∧
      ((Units.Qty.of a u / Units.Qty.of b u : Units.Qty Units.Dim.one)).si = solarIndex a b := by
  have hu := u.pos.ne'
  refine ⟨?_, ?_⟩
  · simp only [solarIndex_real]; rw [mul_div_mul_left _ _ hk]
  · simp only [Units.Qty.div_si, Units.Qty.of_si, solarIndex_real]; rw [mul_div_mul_right _ _ hu]

/-- Finding: the ratio of period sums is the flat-weighted mean of the daily ratios. -/
theorem solarIndex_sum_eq_weighted {ι : Type} (s : Finset ι) (t f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 < f i) :
    solarIndex (∑ i ∈ s, t i) (∑ i ∈ s, f i) =
      ∑ i ∈ s, (f i / ∑ j ∈ s, f j) * solarIndex (t i) (f i) := by
  simp only [solarIndex_real]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  have := (hf i hi).ne'
  field_simp

/-- Finding: hence the ratio of sums lies between the least and the greatest daily ratio. -/
theorem solarIndex_sum_between {ι : Type} (s : Finset ι) (hs : s.Nonempty) (t f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 < f i) (a b : ℝ)
    (hab : ∀ i ∈ s, a ≤ solarIndex (t i) (f i) ∧ solarIndex (t i) (f i) ≤ b) :
    a ≤ solarIndex (∑ i ∈ s, t i) (∑ i ∈ s, f i) ∧
      solarIndex (∑ i ∈ s, t i) (∑ i ∈ s, f i) ≤ b := by
  have hF : 0 < ∑ i ∈ s, f i := Finset.sum_pos hf hs
  have hlo : ∀ i ∈ s, a * f i ≤ t i := fun i hi => by
    have h := (hab i hi).1; rw [solarIndex_real, le_div_iff₀ (hf i hi)] at h; exact h
  have hhi : ∀ i ∈ s, t i ≤ b * f i := fun i hi => by
    have h := (hab i hi).2; rw [solarIndex_real, div_le_iff₀ (hf i hi)] at h; exact h
  simp only [solarIndex_real]
  constructor
  · rw [le_div_iff₀ hF, Finset.mul_sum]; exact Finset.sum_le_sum hlo
  · rw [div_le_iff₀ hF, Finset.mul_sum]; exact Finset.sum_le_sum hhi

/-! ## `climate.solar_index_domain_mean_proxy` (legacy Python proxy) -/

/-- Finding: before the clip, the proxy forces the domain mean of `S` to 1 whatever the terrain. -/
@[eemt_divergence] theorem proxy_domain_mean_one {N : ℕ} (hN : 0 < N) (t : Fin N → ℝ)
    (hm : 0 < (∑ i, t i) / N) :
    (∑ i, solarIndex (t i) ((∑ j, t j) / N)) / N = 1 := by
  simp only [solarIndex_real]
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hs : 0 < ∑ i, t i := by
    have := (div_pos_iff_of_pos_right hN').mp hm; exact this
  rw [← Finset.sum_div]
  field_simp

/-- Finding: relation to the canonical index. `t/m = S_i (f/m)`; for `t > 0` the proxy equals the
canonical index at a pixel iff the flat value equals the domain mean, and without `t > 0` only the
`if` direction holds (`t = 0, f = 3, m = 5`). -/
@[eemt_divergence] theorem proxy_vs_solarIndex :
    (∀ t f m : ℝ, f ≠ 0 → t / m = solarIndex t f * (f / m)) ∧
      (∀ t f m : ℝ, 0 < t → 0 < f → 0 < m → (t / m = solarIndex t f ↔ f = m)) ∧
      ((0 : ℝ) / 5 = solarIndex 0 3 ∧ (3 : ℝ) ≠ 5) := by
  refine ⟨fun t f m hf => ?_, fun t f m ht hf hm => ?_, ?_⟩
  · rw [solarIndex_real]; field_simp
  · rw [solarIndex_real]
    constructor
    · intro h
      rw [div_eq_div_iff hm.ne' hf.ne'] at h
      exact mul_left_cancel₀ ht.ne' h
    · intro h; rw [h]
  · rw [solarIndex_real]; norm_num

/-- B: the clip keeps the proxy in [0.01, 100], so `|S - 1/S| ≤ 99.99` after the clip. -/
theorem proxy_clip_bounds :
    (∀ x : ℝ, 0.01 ≤ Legacy.clip x ∧ Legacy.clip x ≤ 100) ∧
      (∀ t m : ℝ, 0.01 ≤ Legacy.solarIndexProxy t m ∧ Legacy.solarIndexProxy t m ≤ 100) ∧
      (∀ t m : ℝ, |invDiff (Legacy.solarIndexProxy t m)| ≤ 99.99) := by
  have hc : ∀ x : ℝ, 0.01 ≤ Legacy.clip x ∧ Legacy.clip x ≤ 100 := by
    intro x; rw [Legacy.clip_real]
    split_ifs with h1 h2
    · norm_num
    · norm_num
    · exact ⟨not_lt.mp h1, not_lt.mp h2⟩
  have hp : ∀ t m : ℝ, 0.01 ≤ Legacy.solarIndexProxy t m ∧ Legacy.solarIndexProxy t m ≤ 100 :=
    fun t m => by rw [Legacy.solarIndexProxy_real']; exact hc _
  refine ⟨hc, hp, fun t m => ?_⟩
  obtain ⟨h1, h2⟩ := hp t m
  set s := Legacy.solarIndexProxy t m
  have hs : 0 < s := by linarith
  rw [invDiff_real, abs_le]
  have i1 : 1 / s ≤ 100 := by rw [div_le_iff₀ hs]; linarith
  have i2 : 0.01 ≤ 1 / s := by rw [le_div_iff₀ hs]; nlinarith
  constructor <;> linarith

/-- Finding (daily mode): with `D` days, `m` the domain mean of the monthly raster and the monthly
raster the sum of the daily ones, the daily proxies sum to `D` over the month. -/
@[eemt_divergence] theorem proxy_daily_sum {D N : ℕ} (hD : 0 < D) (hN : 0 < N)
    (t : Fin D → Fin N → ℝ) (hm : 0 < (∑ i, ∑ d, t d i) / N) :
    ∑ d, (∑ i, solarIndex (t d i) (((∑ i', ∑ d', t d' i') / N) / D)) / N = D := by
  simp only [solarIndex_real]
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hs : 0 < ∑ i, ∑ d, t d i := (div_pos_iff_of_pos_right hN').mp hm
  set M := ∑ i, ∑ d, t d i with hM
  have hswap : ∑ d, ∑ i, t d i = M := by rw [hM]; exact Finset.sum_comm
  have e : ∀ d, (∑ i, t d i / (M / N / D)) / N = (D / M) * ∑ i, t d i := by
    intro d; rw [← Finset.sum_div]; field_simp
  simp only [e, ← Finset.mul_sum, hswap]
  field_simp

/-! ## `climate.solar_temperature_term` -/

/-- The term is `C · (S - 1/S) · (1 - L/L_max)` for every carrier. -/
@[eemt_helper] theorem solarTerm_eq {α : Type} [Elem α] (C S L Lm : α) :
    solarTerm C S L Lm = C * invDiff S * laiFactor L Lm := rfl

/-- W (restated): for `S ≠ 0` and `L_max ≠ 0` both divisions are true divisions: the term times
`S · L_max` is the polynomial `C (S² - 1)(L_max - L)`. -/
theorem solarTerm_mul_denoms {S Lm : ℝ} (hS : S ≠ 0) (hLm : Lm ≠ 0) (C L : ℝ) :
    solarTerm C S L Lm * (S * Lm) = C * (S * S - 1) * (Lm - L) := by
  rw [solarTerm_real]; field_simp

/-- L: zero at `S = 1`, zero at `L = L_max`, and the implemented EEMT_TOPO form at `L = 0`. -/
theorem solarTerm_special (C S L Lm : ℝ) (hLm : Lm ≠ 0) :
    solarTerm C 1 L Lm = 0 ∧ solarTerm C S Lm Lm = 0 ∧ solarTerm C S 0 Lm = C * (S - 1 / S) := by
  simp only [solarTerm_real]
  refine ⟨by norm_num, by rw [div_self hLm]; ring, by simp⟩

/-- L: antisymmetric under inversion (true for every real `S`). -/
theorem invDiff_inv (S : ℝ) : invDiff (1 / S) = -invDiff S := by
  simp only [invDiff_real, one_div_one_div]; ring

/-- M: `S - 1/S` is strictly increasing on `S > 0`. -/
theorem invDiff_strictMonoOn : StrictMonoOn invDiff (Set.Ioi (0 : ℝ)) := by
  intro a ha b hb hab
  simp only [invDiff_real]
  have : 1 / b < 1 / a := one_div_lt_one_div_of_lt ha hab
  linarith

/-- M: for `C > 0` and `L < L_max` the term is strictly increasing in `S`; for `S > 1` (`S < 1`)
it is strictly decreasing (increasing) in `L`. -/
theorem solarTerm_mono {C Lm : ℝ} (hC : 0 < C) (hLm : 0 < Lm) :
    (∀ L, L < Lm → StrictMonoOn (fun S => solarTerm C S L Lm) (Set.Ioi 0)) ∧
      (∀ S, 1 < S → StrictAnti (fun L => solarTerm C S L Lm)) ∧
      (∀ S, 0 < S → S < 1 → StrictMono (fun L => solarTerm C S L Lm)) := by
  have hlai : ∀ L, L < Lm → 0 < laiFactor L Lm := fun L hL => by
    rw [laiFactor_real]; rw [sub_pos, div_lt_one hLm]; exact hL
  have hlaiA : StrictAnti (fun L => laiFactor L Lm) := fun a b h => by
    simp only [laiFactor_real]; have := div_lt_div_of_pos_right h hLm; linarith
  refine ⟨fun L hL a ha b hb hab => ?_, fun S hS a b hab => ?_, fun S hS0 hS1 a b hab => ?_⟩
  · simp only [solarTerm_eq]
    have := invDiff_strictMonoOn ha hb hab
    have h2 := hlai L hL
    have : C * invDiff a < C * invDiff b := mul_lt_mul_of_pos_left this hC
    exact mul_lt_mul_of_pos_right this h2
  · simp only [solarTerm_eq]
    have hpos : 0 < C * invDiff S := by
      apply mul_pos hC; rw [invDiff_real]
      have : 1 / S < 1 := by rw [div_lt_one (by linarith)]; exact hS
      linarith
    exact mul_lt_mul_of_pos_left (hlaiA hab) hpos
  · simp only [solarTerm_eq]
    have hneg : C * invDiff S < 0 := by
      apply mul_neg_of_pos_of_neg hC; rw [invDiff_real]
      have : 1 < 1 / S := by rw [lt_div_iff₀ hS0]; linarith
      linarith
    exact mul_lt_mul_of_neg_left (hlaiA hab) hneg

/-- B: `S - 1/S` is monotone on `[a, b] ⊂ (0, ∞)`, and negative exactly for `S < 1`. -/
theorem invDiff_bounds :
    (∀ a b S : ℝ, 0 < a → a ≤ S → S ≤ b → invDiff a ≤ invDiff S ∧ invDiff S ≤ invDiff b) ∧
      (∀ S : ℝ, 0 < S → (invDiff S < 0 ↔ S < 1)) := by
  refine ⟨fun a b S ha haS hSb => ?_, fun S hS => ?_⟩
  · have hS : 0 < S := lt_of_lt_of_le ha haS
    have hb : 0 < b := lt_of_lt_of_le hS hSb
    exact ⟨invDiff_strictMonoOn.monotoneOn ha hS haS, invDiff_strictMonoOn.monotoneOn hS hb hSb⟩
  · rw [invDiff_real]
    constructor
    · intro h; by_contra hc; replace hc := not_lt.mp hc
      have : 1 / S ≤ 1 := by rw [div_le_one hS]; exact hc
      linarith
    · intro h
      have : 1 < 1 / S := by rw [lt_div_iff₀ hS]; linarith
      linarith

/-- B: the canopy factor lies in [0, 1], so `|ΔT_S| ≤ |C| · |S - 1/S|`. -/
theorem solarTerm_abs_le {L Lm : ℝ} (hL : 0 ≤ L) (hLLm : L ≤ Lm) (hLm : 0 < Lm) (C S : ℝ) :
    (0 ≤ laiFactor L Lm ∧ laiFactor L Lm ≤ 1) ∧ |solarTerm C S L Lm| ≤ |C| * |invDiff S| := by
  have h1 : 0 ≤ laiFactor L Lm := by
    rw [laiFactor_real, sub_nonneg, div_le_one hLm]; exact hLLm
  have h2 : laiFactor L Lm ≤ 1 := by
    rw [laiFactor_real]; have : 0 ≤ L / Lm := div_nonneg hL hLm.le; linarith
  refine ⟨⟨h1, h2⟩, ?_⟩
  rw [solarTerm_eq, abs_mul, abs_mul, abs_of_nonneg h1]
  have : 0 ≤ |C| * |invDiff S| := by positivity
  nlinarith

/-- L: unbounded below near `S = 0`; a lower bound on `S` is a modelling choice. -/
theorem invDiff_unbounded_near_zero (M : ℝ) :
    ∃ d > 0, ∀ S : ℝ, 0 < S → S < d → invDiff S < -M := by
  refine ⟨1 / (|M| + 1), by positivity, fun S hS hSd => ?_⟩
  rw [invDiff_real]
  have hM : 0 < |M| + 1 := by positivity
  have hd1 : 1 / (|M| + 1) ≤ 1 := by rw [div_le_one hM]; linarith [abs_nonneg M]
  have h1 : |M| + 1 < 1 / S := by
    rw [lt_div_iff₀ hS]; rw [lt_div_iff₀ hM] at hSd; linarith
  have : -M ≥ -|M| := by linarith [le_abs_self M]
  linarith

/-- U: `C` carries the temperature-difference unit and `S`, `L/L_max` are dimensionless: the term
is a `Qty Θ` that adds to an absolute temperature. -/
@[eemt_unit_bridge] theorem solarTerm_units (C S L Lm T : ℝ) :
    ((invDiff S * laiFactor L Lm) • Units.Qty.of C Units.kelvin).valIn Units.kelvin =
        solarTerm C S L Lm ∧
      Units.AbsTemp.ofCelsius (T + solarTerm C S L Lm) =
        Units.AbsTemp.ofCelsius T + (invDiff S * laiFactor L Lm) • Units.Qty.of C Units.kelvin := by
  refine ⟨?_, ?_⟩
  · simp only [Units.Qty.valIn, Units.Qty.smul_si, Units.Qty.of_si, Units.kelvin, solarTerm_eq]
    ring
  · ext
    show T + solarTerm C S L Lm + 273.15 = (T + 273.15) + (invDiff S * laiFactor L Lm) * (C * 1)
    rw [solarTerm_eq]; ring

namespace Doc
/-- docs/workflows/index.md:304: `2 (S - 1/S)` (C = 2, no canopy factor). -/
noncomputable def solarTermWorkflowsDocs (S : ℝ) : ℝ := 2 * (S - 1 / S)
end Doc

/-- Finding: the documented C = 2 form is twice the source form and equals it only at `S = 1`. -/
@[eemt_divergence] theorem solarTermWorkflowsDocs_diverges (Lm : ℝ) :
    (∀ S, Doc.solarTermWorkflowsDocs S = 2 * solarTerm 1 S 0 Lm) ∧
      (∀ S, 0 < S → (Doc.solarTermWorkflowsDocs S = solarTerm 1 S 0 Lm ↔ S = 1)) := by
  refine ⟨fun S => by rw [Doc.solarTermWorkflowsDocs, solarTerm_real]; simp, fun S hS => ?_⟩
  rw [Doc.solarTermWorkflowsDocs, solarTerm_real]
  simp only [zero_div, sub_zero, mul_one, one_mul]
  constructor
  · intro h
    have h0 : S - 1 / S = 0 := by linarith
    have : S * S = 1 := by field_simp at h0; linarith
    nlinarith
  · intro h; subst h; norm_num

/-! ## `climate.topo_temperature` -/

namespace Doc
/-- VZJ Eq. 6 as printed: `T_b - T_lapse (z - z_b)/1000 + C (S - 1/S)(1 - LAI/LAI_max)`,
`T_lapse` in °C km⁻¹. -/
noncomputable def topoTempVZJ (Tlapse C Tb zb z S L Lm : ℝ) : ℝ :=
  Tb - Tlapse * ((z - zb) / 1000) + C * (S - 1 / S) * (1 - L / Lm)
end Doc

/-- E: VZJ Eq. 6 as printed (lapse rate per km) equals the kernel with `G = T_lapse / 1000`, and
the kernel is the lapse kernel plus the solar term. -/
theorem topoTemp_eq_doc (Tlapse C Tb zb z S L Lm : ℝ) :
    topoTemp (Tlapse / 1000) C Tb zb z S L Lm = Doc.topoTempVZJ Tlapse C Tb zb z S L Lm ∧
      topoTemp (Tlapse / 1000) C Tb zb z S L Lm =
        lapseAdjust (Tlapse / 1000) Tb zb z + solarTerm C S L Lm := by
  refine ⟨?_, rfl⟩
  rw [topoTemp_real, Doc.topoTempVZJ]; ring

/-- L: a flat-equivalent pixel (`S = 1`) gets the lapse-only temperature. -/
theorem topoTemp_flat (G C Tb zb z L Lm : ℝ) :
    topoTemp G C Tb zb z 1 L Lm = lapseAdjust G Tb zb z := by
  rw [topoTemp_real, lapseAdjust_real]; norm_num

/-- X: the seaz_eemt_streaming.py:367 mean (`(tmax + tmin)/2 + (S - 1/S)/2`) equals the mean of
`tmin` and the reemt.sh:158 `tmax_topo` (and the smoke-test form). -/
theorem tmeanTopoSeaz_eq (tminLoc tmaxLoc S : ℝ) :
    Legacy.tmeanTopoSeaz tminLoc tmaxLoc S = meanTemp tminLoc (Legacy.tmaxTopoReemt tmaxLoc S) := by
  rw [Legacy.tmeanTopoSeaz_real, meanTemp_real, Legacy.tmaxTopoReemt_real]; ring

/-- Finding: order is not preserved. `tmin_topo ≤ tmax_topo` iff `tmin - tmax ≤ S - 1/S`; with
`S = 0.3` and a 2 °C range, `tmax_topo = tmin_topo - 31/30` (= `-1.0333…`). -/
@[eemt_divergence] theorem topo_order_not_preserved :
    (∀ tminLoc tmaxLoc S : ℝ,
        tminLoc ≤ Legacy.tmaxTopoReemt tmaxLoc S ↔ tminLoc - tmaxLoc ≤ invDiff S) ∧
      (∀ tmin : ℝ, Legacy.tmaxTopoReemt (tmin + 2) 0.3 = tmin - 31 / 30) := by
  refine ⟨fun a b S => ?_, fun t => ?_⟩
  · rw [Legacy.tmaxTopoReemt_real, invDiff_real]; constructor <;> intro h <;> linarith
  · rw [Legacy.tmaxTopoReemt_real]; norm_num; ring

/-- Finding (legacy reporting in the daily scripts): the reported monthly `tmean_topo` is the mean
of `tmean_loc`; it falls short of the mean of `tmean_topo = tmean_loc + (S - 1/S)/2` by
`(1/n) Σ (S_d - 1/S_d)/2`, and equals it iff `Σ (S_d - 1/S_d) = 0`. -/
@[eemt_divergence] theorem legacy_reported_tmean_topo {n : ℕ} (hn : 0 < n) (tl S : Fin n → ℝ) :
    (∑ d, tl d) / n - (∑ d, (tl d + invDiff (S d) / 2)) / n = -((∑ d, invDiff (S d)) / (2 * n)) ∧
      ((∑ d, tl d) / n = (∑ d, (tl d + invDiff (S d) / 2)) / n ↔ ∑ d, invDiff (S d) = 0) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have e : (∑ d, tl d) / n - (∑ d, (tl d + invDiff (S d) / 2)) / n =
      -((∑ d, invDiff (S d)) / (2 * n)) := by
    rw [Finset.sum_add_distrib, ← Finset.sum_div]; field_simp; ring
  refine ⟨e, ?_⟩
  constructor
  · intro h
    have : -((∑ d, invDiff (S d)) / (2 * n)) = 0 := by rw [← e]; linarith
    have h2 : (∑ d, invDiff (S d)) / (2 * n) = 0 := by linarith
    rcases div_eq_zero_iff.mp h2 with h3 | h3
    · exact h3
    · exfalso; linarith
  · intro h
    have : (∑ d, tl d) / n - (∑ d, (tl d + invDiff (S d) / 2)) / n = 0 := by rw [e, h]; simp
    linarith

/-- L (`climate.legacy_reported_tmean_topo`): if `S_d = 1` on every day of the month, the reported
value equals the true monthly mean topo temperature. -/
@[eemt_divergence] theorem legacy_reported_tmean_topo_flat {n : ℕ} (hn : 0 < n) (tl : Fin n → ℝ) :
    (∑ d, tl d) / n = (∑ d, (tl d + invDiff (1 : ℝ) / 2)) / n :=
  (legacy_reported_tmean_topo hn tl fun _ => 1).2.mpr (by simp [invDiff_real])

/-! ## `climate.reference_elevation` -/

/-- `Σ_k w_k z_k` over two lists built from functions on `Fin n`. -/
@[eemt_helper] theorem zipWith_mul_sum_ofFn :
    ∀ {n : ℕ} (w z : Fin n → ℝ),
      (List.zipWith (· * ·) (List.ofFn w) (List.ofFn z)).sum = ∑ i, w i * z i
  | 0, w, z => by simp
  | n + 1, w, z => by
    rw [List.ofFn_succ, List.ofFn_succ, List.zipWith_cons_cons, List.sum_cons,
      Fin.sum_univ_succ, zipWith_mul_sum_ofFn]

/-- The kernels on lists built from `Fin n` functions. -/
@[eemt_helper] theorem refElevation_ofFn {n : ℕ} (w z : Fin n → ℝ) :
    refElevation (List.ofFn w) (List.ofFn z) = ∑ i, w i * z i := by
  rw [refElevation_real, zipWith_mul_sum_ofFn]

@[eemt_helper] theorem blockMean_ofFn {n : ℕ} (z : Fin n → ℝ) : blockMean (List.ofFn z) = (∑ i, z i) / n := by
  rw [blockMean_real, List.sum_ofFn, List.length_ofFn]

/-- B (SDR-046 A): with convex weights the resampled reference lies between the least and the
greatest of the given Daymet cell elevations `z̄_k`. -/
theorem refElevation_bounds {n : ℕ} (w zb : Fin n → ℝ) (a b : ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : ∑ i, w i = 1) (h : ∀ i, a ≤ zb i ∧ zb i ≤ b) :
    a ≤ refElevation (List.ofFn w) (List.ofFn zb) ∧
      refElevation (List.ofFn w) (List.ofFn zb) ≤ b := by
  rw [refElevation_ofFn]
  have hlo : ∑ i, w i * a ≤ ∑ i, w i * zb i :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i).1 (hw i)
  have hhi : ∑ i, w i * zb i ≤ ∑ i, w i * b :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i).2 (hw i)
  rw [← Finset.sum_mul, hs, one_mul] at hlo hhi
  exact ⟨hlo, hhi⟩

/-- L (SDR-046 A): equal Daymet cell elevations `z̄_k = c` give `z_ref = c` (weights sum to 1). -/
theorem refElevation_const {n : ℕ} (c : ℝ) (w : Fin n → ℝ) (hs : ∑ i, w i = 1) :
    refElevation (List.ofFn w) (List.ofFn fun _ : Fin n => c) = c := by
  rw [refElevation_ofFn, ← Finset.sum_mul, hs, one_mul]

/-- B, option B only (SDR-046 B, the fallback that was not approved): the block mean of the fine
DEM over a non-empty block lies between its least and greatest cell. -/
theorem blockMean_bounds {n : ℕ} (z : Fin n → ℝ) (a b : ℝ) (hn : 0 < n)
    (h : ∀ i, a ≤ z i ∧ z i ≤ b) :
    a ≤ blockMean (List.ofFn z) ∧ blockMean (List.ofFn z) ≤ b := by
  rw [blockMean_ofFn]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hlo : ∑ _i : Fin n, a ≤ ∑ i, z i := Finset.sum_le_sum fun i _ => (h i).1
  have hhi : ∑ i, z i ≤ ∑ _i : Fin n, b := Finset.sum_le_sum fun i _ => (h i).2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlo hhi
  constructor
  · rw [le_div_iff₀ hn']; linarith
  · rw [div_le_iff₀ hn']; linarith

/-- L, option B only (SDR-046 B): the block mean of a constant fine DEM is that constant (so under
option B a constant DEM gives a constant `z_ref`; under option A it need not). -/
theorem blockMean_const {n : ℕ} (hn : 0 < n) (c : ℝ) :
    blockMean (List.ofFn fun _ : Fin n => c) = c := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [blockMean_ofFn]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]; field_simp

/-- X: same-weights rule. Interpolating `T` and `z_ref` with the same weights gives the same local
temperature as adjusting on the coarse grid and interpolating the adjusted values. -/
theorem refElevation_same_weights {n : ℕ} (w T zb : Fin n → ℝ) (hs : ∑ i, w i = 1) (G z : ℝ) :
    ∑ i, w i * lapseAdjust G (T i) (zb i) z =
      lapseAdjust G (∑ i, w i * T i) (refElevation (List.ofFn w) (List.ofFn zb)) z := by
  rw [refElevation_ofFn]; exact lapseAdjust_affine_sum w T zb hs G z

/-- Finding (restated): over a block `B` of `n` fine cells with fine elevations `z_j` and resampled
reference `r_j`, `Σ_j (z_j - r_j) = n · (mean_B z - mean_B r)`, so the lapse correction has zero
block mean iff the fine-grid mean of the resampled reference equals the fine-DEM block mean. Under
SDR-046 A the reference is the Daymet cell elevation, which is not the fine-DEM block mean. -/
theorem refElevation_block_residual {n : ℕ} (hn : 0 < n) (z r : Fin n → ℝ) :
    ∑ j, (z j - r j) = n * (blockMean (List.ofFn z) - blockMean (List.ofFn r)) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [blockMean_ofFn, blockMean_ofFn, Finset.sum_sub_distrib]; field_simp

/-! ## `climate.diurnal_temperature` (documented, unsourced; SDR-024) -/

/-- L: the day branch starts at `T_min` at 06:00 and ends at `T_max` at 15:00. -/
theorem diurnalTemp_ends (a b : ℝ) : diurnalTemp 6 a b = a ∧ diurnalTemp 15 a b = b := by
  constructor
  · rw [diurnalTemp_real, ite_eq_right (by norm_num), ite_eq_left (by norm_num), diurnalDay_real]; simp
  · rw [diurnalTemp_real, ite_eq_right (by norm_num), ite_eq_left (by norm_num), diurnalDay_real]
    have : Real.pi * (15 - 6) / 18 = Real.pi / 2 := by ring
    rw [this, Real.sin_pi_div_two]; ring

/-- `sin` of `π x / c` lies in [0, 1] for `0 ≤ x ≤ c / 2`. -/
@[eemt_helper] theorem sin_unit_range {x c : ℝ} (hc : 0 < c) (h0 : 0 ≤ x) (h1 : x ≤ c / 2) :
    0 ≤ Real.sin (Real.pi * x / c) ∧ Real.sin (Real.pi * x / c) ≤ 1 := by
  refine ⟨Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_, Real.sin_le_one _⟩
  rw [div_le_iff₀ hc]
  nlinarith [Real.pi_pos]

/-- B: for `T_min ≤ T_max` and `h ∈ [0, 24)` the documented curve stays in `[T_min, T_max]`. -/
theorem diurnalTemp_bounds {a b h : ℝ} (hab : a ≤ b) (h0 : 0 ≤ h) (h24 : h < 24) :
    a ≤ diurnalTemp h a b ∧ diurnalTemp h a b ≤ b := by
  rw [diurnalTemp_real]
  split_ifs with h6 h15
  · rw [diurnalNight_real]
    have hs := sin_unit_range (x := h + 9) (c := 30) (by norm_num) (by linarith) (by linarith)
    constructor <;> nlinarith
  · rw [diurnalDay_real]
    have hs := sin_unit_range (x := h - 6) (c := 18) (by norm_num) (by linarith) (by linarith)
    have e : Real.pi * (h - 6) / 18 = Real.pi * (h - 6) / 18 := rfl
    constructor <;> nlinarith
  · rw [diurnalNight_real]
    have hs := sin_unit_range (x := h - 15) (c := 30) (by norm_num) (by linarith) (by linarith)
    constructor <;> nlinarith

/-- Finding: a jump at 15:00. The value at 15 is `T_max`, the limit from the right is
`T_ss = T_min + 0.39 (T_max - T_min)` (a drop of `0.61 (T_max - T_min)`), and the curve is
continuous at 06:00 from the left (limit `T_min`). -/
@[eemt_divergence] theorem diurnalTemp_jump (a b : ℝ) :
    Tendsto (fun h => diurnalTemp h a b) (𝓝[>] 15) (𝓝 (sunsetTemp a b)) ∧
      diurnalTemp 15 a b - sunsetTemp a b = 0.61 * (b - a) ∧
      Tendsto (fun h => diurnalTemp h a b) (𝓝[<] 6) (𝓝 a) := by
  have hcont : ∀ c : ℝ, Continuous (fun h => diurnalNight (h + c) a b) := fun c => by
    simp only [diurnalNight_real]; fun_prop
  refine ⟨?_, ?_, ?_⟩
  · have hl : Tendsto (fun h => diurnalNight (h + -15) a b) (𝓝[>] 15)
        (𝓝 (diurnalNight (15 + -15) a b)) :=
      ((hcont (-15)).tendsto 15).mono_left nhdsWithin_le_nhds
    have hv : diurnalNight (15 + -15) a b = sunsetTemp a b := by
      rw [diurnalNight_real, sunsetTemp_real]; simp
    rw [hv] at hl
    refine hl.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh' : (15 : ℝ) < h := hh
    rw [diurnalTemp_real, ite_eq_right (by linarith), ite_eq_right (by linarith)]
    ring_nf
  · rw [(diurnalTemp_ends a b).2, sunsetTemp_real]; ring
  · have hl : Tendsto (fun h => diurnalNight (h + 9) a b) (𝓝[<] 6)
        (𝓝 (diurnalNight (6 + 9) a b)) :=
      ((hcont 9).tendsto 6).mono_left nhdsWithin_le_nhds
    have hv : diurnalNight (6 + 9) a b = a := by
      rw [diurnalNight_real]
      have : Real.pi * (6 + 9) / 30 = Real.pi / 2 := by ring
      rw [this, Real.sin_pi_div_two]; ring
    rw [hv] at hl
    refine hl.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh' : h < 6 := hh
    rw [diurnalTemp_real, ite_eq_left hh']

end EEMT.Climate
