-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTVerify.Pet.Bridges
/-!
# Aerodynamic resistance: `pet.aero_resistance_open_water`, `pet.aero_resistance_log_law`

`aeroResistanceOpenWater` is the approved EEMT_TOPO form (SDR-008b A, squared logarithm;
SDR-048 A, wind speed a parameter with default 5 m s⁻¹). `aeroResistanceLogLaw` is the
EEMT_TOPO-VEG form, experimental, with the measurement heights of SDR-050 A in
`aeroResistanceVeg`.

Float/ℝ differences: `Real.log` is 0 at 0 and `log |x|` for negative `x`; the Float `log` gives
`-inf`/NaN there. The theorems below assume positive log arguments; reference vectors keep
`z_m > z_0 > 0` and `z_m - d > z_om`.
-/
namespace EEMT
open Real

/-! ## A rational enclosure of `ln(2 / 0.00137)` (published `z_m`, `z_0`) -/

/-- `exp x` below its six-term Taylor sum plus the remainder bound, `0 ≤ x ≤ 1`. -/
@[eemt_helper] theorem Pet.exp_taylor6_upper (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 +
      x ^ 6 * (7 / (720 * 6)) := by
  have h := Real.exp_bound (x := x) (by rw [abs_of_nonneg h0]; exact h1) (n := 6) (by norm_num)
  rw [abs_of_nonneg h0] at h
  have := (abs_le.mp h).2
  simp [Finset.sum_range_succ, Nat.factorial] at this
  norm_num at this ⊢
  linarith

/-- `exp x` above its six-term Taylor sum minus the remainder bound, `0 ≤ x ≤ 1`. -/
@[eemt_helper] theorem Pet.exp_taylor6_lower (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 - x ^ 6 * (7 / (720 * 6)) ≤
      Real.exp x := by
  have h := Real.exp_bound (x := x) (by rw [abs_of_nonneg h0]; exact h1) (n := 6) (by norm_num)
  rw [abs_of_nonneg h0] at h
  have := (abs_le.mp h).1
  simp [Finset.sum_range_succ, Nat.factorial] at this
  norm_num at this ⊢
  linarith

/-- `7.2860 < ln(2 / 0.00137) < 7.2862` (from `e` to nine digits and a six-term Taylor bound).
Arithmetic only (no kernel), so a helper: the properties cite theorems that use it. -/
@[eemt_helper] theorem log_published_ratio_bounds :
    7.2860 < Real.log (2 / 0.00137) ∧ Real.log (2 / 0.00137) < 7.2862 := by
  have e1l := Real.exp_one_gt_d9
  have e1u := Real.exp_one_lt_d9
  have hpos : (0 : ℝ) < 2 / 0.00137 := by norm_num
  constructor
  · rw [Real.lt_log_iff_exp_lt hpos]
    have hs : Real.exp 7.2860 = Real.exp 1 ^ 7 * Real.exp 0.286 := by
      rw [Real.exp_one_pow, ← Real.exp_add]; norm_num
    rw [hs]
    have ht := Pet.exp_taylor6_upper 0.286 (by norm_num) (by norm_num)
    calc Real.exp 1 ^ 7 * Real.exp 0.286 ≤ 2.7182818286 ^ 7 * Real.exp 0.286 := by gcongr
      _ ≤ 2.7182818286 ^ 7 * (1 + 0.286 + 0.286 ^ 2 / 2 + 0.286 ^ 3 / 6 + 0.286 ^ 4 / 24 +
            0.286 ^ 5 / 120 + 0.286 ^ 6 * (7 / (720 * 6))) := by gcongr
      _ < 2 / 0.00137 := by norm_num
  · rw [Real.log_lt_iff_lt_exp hpos]
    have hs : Real.exp 7.2862 = Real.exp 1 ^ 7 * Real.exp 0.2862 := by
      rw [Real.exp_one_pow, ← Real.exp_add]; norm_num
    rw [hs]
    have ht := Pet.exp_taylor6_lower 0.2862 (by norm_num) (by norm_num)
    calc (2 : ℝ) / 0.00137 < 2.7182818283 ^ 7 * (1 + 0.2862 + 0.2862 ^ 2 / 2 + 0.2862 ^ 3 / 6 +
            0.2862 ^ 4 / 24 + 0.2862 ^ 5 / 120 - 0.2862 ^ 6 * (7 / (720 * 6))) := by norm_num
      _ ≤ 2.7182818283 ^ 7 * Real.exp 0.2862 := by gcongr
      _ ≤ Real.exp 1 ^ 7 * Real.exp 0.2862 := by gcongr

/-! ## `pet.aero_resistance_open_water` (SDR-008b A) -/

/-- W: positive heights give a positive log argument; `U_z ≥ 0` gives a denominator `≥ 1`, and
the kernel times that denominator is its numerator `4.72 (ln(z_m/z_0))²` (a true division). -/
theorem aeroResistanceOpenWater_wd {zm z0 U : ℝ} (hzm : 0 < zm) (hz0 : 0 < z0) (hU : 0 ≤ U) :
    0 < zm / z0 ∧ 1 ≤ 1 + 0.536 * U ∧
      aeroResistanceOpenWater zm z0 U * (1 + 0.536 * U) = 4.72 * Real.log (zm / z0) ^ 2 := by
  have hd : (0 : ℝ) < 1 + 536 / 1000 * U := by positivity
  refine ⟨by positivity, by nlinarith, ?_⟩
  rw [aeroResistanceOpenWater_real, show (0.536 : ℝ) = 536 / 1000 by norm_num,
    show (4.72 : ℝ) = 472 / 100 by norm_num, div_mul_cancel₀ _ hd.ne']

private theorem log_ratio_pos {zm z0 : ℝ} (hz0 : 0 < z0) (h : z0 < zm) : 0 < Real.log (zm / z0) :=
  Real.log_pos (by rw [lt_div_iff₀ hz0]; linarith)

/-- B: for `z_m > z_0 > 0` and `U_z ≥ 0`: `0 < r_a ≤ 4.72 (ln(z_m/z_0))²`. -/
theorem aeroResistanceOpenWater_bounds {zm z0 U : ℝ} (hz0 : 0 < z0) (h : z0 < zm) (hU : 0 ≤ U) :
    0 < aeroResistanceOpenWater zm z0 U ∧
      aeroResistanceOpenWater zm z0 U ≤ 4.72 * Real.log (zm / z0) ^ 2 := by
  have hl := log_ratio_pos hz0 h
  rw [aeroResistanceOpenWater_real]
  have hd : 1 ≤ 1 + 536 / 1000 * U := by nlinarith
  constructor
  · positivity
  · rw [div_le_iff₀ (by linarith)]
    have : 0 ≤ 472 / 100 * Real.log (zm / z0) ^ 2 := by positivity
    norm_num
    nlinarith

/-- M: strictly decreasing in `U_z ≥ 0`. -/
theorem aeroResistanceOpenWater_strictAntiOn_U {zm z0 : ℝ} (hz0 : 0 < z0) (h : z0 < zm) :
    StrictAntiOn (fun U => aeroResistanceOpenWater zm z0 U) (Set.Ici 0) := by
  intro a ha b hb hab
  simp only [Set.mem_Ici] at ha hb
  have hl := log_ratio_pos hz0 h
  simp only [aeroResistanceOpenWater_real]
  apply div_lt_div_of_pos_left (mul_pos (by norm_num) (pow_pos hl 2)) (by nlinarith) (by nlinarith)

/-- M: strictly increasing in `z_m > z_0` (for `U_z ≥ 0`). -/
theorem aeroResistanceOpenWater_strictMonoOn_zm {z0 U : ℝ} (hz0 : 0 < z0) (hU : 0 ≤ U) :
    StrictMonoOn (fun zm => aeroResistanceOpenWater zm z0 U) (Set.Ioi z0) := by
  intro a ha b hb hab
  simp only [Set.mem_Ioi] at ha hb
  have hla := log_ratio_pos hz0 ha
  have hlab : Real.log (a / z0) < Real.log (b / z0) :=
    Real.log_lt_log (div_pos (by linarith) hz0) (by rw [div_lt_div_iff_of_pos_right hz0]; exact hab)
  simp only [aeroResistanceOpenWater_real]
  apply div_lt_div_of_pos_right _ (by nlinarith)
  have : Real.log (a / z0) ^ 2 < Real.log (b / z0) ^ 2 := by nlinarith
  nlinarith

/-- L: in calm air (`U_z = 0`) the resistance is `4.72 (ln(z_m/z_0))²`. -/
theorem aeroResistanceOpenWater_calm (zm z0 : ℝ) :
    aeroResistanceOpenWater zm z0 0 = 4.72 * Real.log (zm / z0) ^ 2 := by
  rw [aeroResistanceOpenWater_real]; norm_num

/-- X (SDR-008b): reemt.sh:169 doubles the logarithm. Its form, and the exact relation
`r_a = (ln(z_m/z_0)/2) · Legacy.Reemt.ra`; at the published heights the factor lies in
(3.6430, 3.6431). -/
@[eemt_divergence] theorem legacy_reemt_ra_divergence (zm z0 U : ℝ) :
    Legacy.Reemt.ra zm z0 U = 4.72 * (Real.log (zm / z0) * 2) / (1 + 0.536 * U) ∧
      aeroResistanceOpenWater zm z0 U = Real.log (zm / z0) / 2 * Legacy.Reemt.ra zm z0 U ∧
      (3.6430 < Real.log (2 / 0.00137) / 2 ∧ Real.log (2 / 0.00137) / 2 < 3.6431) := by
  have hb := log_published_ratio_bounds
  refine ⟨?_, ?_, ?_⟩
  · show 4.72 * Real.log (zm / z0) * 2.0 / (1.0 + 0.536 * U) = _
    norm_num; ring
  · show aeroResistanceOpenWater zm z0 U =
      Real.log (zm / z0) / 2 * (4.72 * Real.log (zm / z0) * 2.0 / (1.0 + 0.536 * U))
    rw [aeroResistanceOpenWater_real]; norm_num; ring
  · constructor <;> linarith [hb.1, hb.2]

/-- Bridge, not a property (B3b review): `Legacy.{Smoke,Seaz,Pinaleno}.ra` were typed as the
kernel's body at `(2, 0.00137, 5)`, so this is `rfl`. The Python `ra` lines themselves are run
against the canonical vector at that point by `tests/refvec/test_legacy_pet.py`. -/
@[eemt_bridge] theorem legacy_python_ra_eq {α : Type} [Elem α] :
    (Legacy.Smoke.ra : α) = aeroResistanceOpenWater 2.0 0.00137 5.0 ∧
      (Legacy.Seaz.ra : α) = aeroResistanceOpenWater 2.0 0.00137 5.0 ∧
      (Legacy.Pinaleno.ra : α) = aeroResistanceOpenWater 2.0 0.00137 5.0 :=
  ⟨rfl, rfl, rfl⟩

/-- X (SDR-008b): at the coded parameters the approved value is 68.09 s m⁻¹ and the reemt.sh
value 18.69 s m⁻¹ (to the stated digits). -/
@[eemt_divergence] theorem aeroResistance_published_values :
    (68.08 < aeroResistanceOpenWater (2 : ℝ) 0.00137 5 ∧
        aeroResistanceOpenWater (2 : ℝ) 0.00137 5 < 68.10) ∧
      (18.68 < Legacy.Reemt.ra (2 : ℝ) 0.00137 5 ∧ Legacy.Reemt.ra (2 : ℝ) 0.00137 5 < 18.70) := by
  have hb := log_published_ratio_bounds
  have hr : Legacy.Reemt.ra (2 : ℝ) 0.00137 5 = 4.72 * Real.log (2 / 0.00137) * 2 / (1 + 0.536 * 5) := by
    show 4.72 * Real.log (2 / 0.00137) * 2.0 / (1.0 + 0.536 * 5) = _; norm_num
  rw [aeroResistanceOpenWater_real, hr]
  obtain ⟨h1, h2⟩ := hb
  have hL : 0 < Real.log (2 / 0.00137) := by linarith
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith
  · rw [lt_div_iff₀ (by norm_num)]; nlinarith
  · rw [div_lt_iff₀ (by norm_num)]; nlinarith

/-! ## `pet.aero_resistance_log_law` (EEMT_TOPO-VEG, experimental) -/

/-- W: on the domain both log arguments exceed 1, `κ² U_z > 0`, and the kernel times `κ² U_z`
is the product of the two logarithms (a true division). -/
theorem aeroResistanceLogLaw_wd {zm zh d zom zoh U : ℝ} (h1 : 0 < zom) (h2 : zom < zm - d)
    (h3 : 0 < zoh) (h4 : zoh < zh - d) (hU : 0 < U) :
    1 < (zm - d) / zom ∧ 1 < (zh - d) / zoh ∧ 0 < 0.41 * 0.41 * U ∧
      aeroResistanceLogLaw zm zh d zom zoh U * (0.41 * 0.41 * U) =
        Real.log ((zm - d) / zom) * Real.log ((zh - d) / zoh) := by
  have hk : (0 : ℝ) < 0.41 * 0.41 * U := by positivity
  refine ⟨?_, ?_, hk, ?_⟩
  · rw [lt_div_iff₀ h1]; linarith
  · rw [lt_div_iff₀ h3]; linarith
  · rw [aeroResistanceLogLaw_real']; exact div_mul_cancel₀ _ hk.ne'

/-- B: positive on the domain. -/
theorem aeroResistanceLogLaw_pos {zm zh d zom zoh U : ℝ} (h1 : 0 < zom) (h2 : zom < zm - d)
    (h3 : 0 < zoh) (h4 : zoh < zh - d) (hU : 0 < U) :
    0 < aeroResistanceLogLaw zm zh d zom zoh U := by
  obtain ⟨a, b, _⟩ := aeroResistanceLogLaw_wd h1 h2 h3 h4 hU
  have la := Real.log_pos a
  have lb := Real.log_pos b
  rw [aeroResistanceLogLaw_real]; positivity

/-- M: strictly decreasing in `U_z > 0`. -/
theorem aeroResistanceLogLaw_strictAntiOn_U {zm zh d zom zoh : ℝ} (h1 : 0 < zom)
    (h2 : zom < zm - d) (h3 : 0 < zoh) (h4 : zoh < zh - d) :
    StrictAntiOn (fun U => aeroResistanceLogLaw zm zh d zom zoh U) (Set.Ioi 0) := by
  intro a ha b hb hab
  simp only [Set.mem_Ioi] at ha hb
  obtain ⟨x, y, _⟩ := aeroResistanceLogLaw_wd h1 h2 h3 h4 ha
  have la := Real.log_pos x
  have lb := Real.log_pos y
  simp only [aeroResistanceLogLaw_real]
  apply div_lt_div_of_pos_left (by positivity) (by positivity) (by nlinarith)

/-- X (SDR-050): the printed parameters `z_m = z_h = 2`, `d = 2h/3`, `z_om = z_oh = 0.123 h` put
the kernel outside its domain (`z_om < z_m - d` fails) for every `h ≥ h₀ = 2/(2/3 + 0.123)`
(2.5327 m). Because `z_oh = z_om` the two logarithms are equal, so the kernel is their square
over `κ² U` and never negative: it is 0 at `h₀` (zero resistance) and positive again for
`h₀ < h < 3`, so the resistance is not decreasing in canopy height. (For `h ≥ 3` the argument is
`≤ 0`; `Real.log` takes `|x|`, the Float `log` gives NaN or `-inf`.) -/
@[eemt_divergence] theorem aeroResistanceLogLaw_printed_witness {U : ℝ} (hU : 0 < U) :
    (∀ h : ℝ, 2 / (2 / 3 + 0.123) ≤ h → ¬ (0.123 * h < 2 - 2 * h / 3)) ∧
      aeroResistanceLogLaw 2 2 (2 * (2 / (2 / 3 + 0.123)) / 3) (0.123 * (2 / (2 / 3 + 0.123)))
        (0.123 * (2 / (2 / 3 + 0.123))) U = 0 ∧
      ∀ h : ℝ, 2 / (2 / 3 + 0.123) < h → h < 3 →
        0 < aeroResistanceLogLaw 2 2 (2 * h / 3) (0.123 * h) (0.123 * h) U := by
  have hh0 : (0 : ℝ) < 2 / (2 / 3 + 0.123) := by norm_num
  refine ⟨fun h hge => ?_, ?_, fun h hgt hlt3 => ?_⟩
  · rw [div_le_iff₀ (by norm_num)] at hge
    intro hc; linarith
  · rw [aeroResistanceLogLaw_real]
    have h1 : (2 - 2 * (2 / (2 / 3 + 0.123)) / 3) / (0.123 * (2 / (2 / 3 + 0.123))) = (1 : ℝ) := by
      norm_num
    rw [h1, Real.log_one]; simp
  · have hpos : 0 < h := lt_trans hh0 hgt
    have hd : 0 < 0.123 * h := by positivity
    have hn : 0 < 2 - 2 * h / 3 := by linarith
    have hx1 : (2 - 2 * h / 3) / (0.123 * h) < 1 := by
      rw [div_lt_one hd]
      rw [div_lt_iff₀ (by norm_num)] at hgt
      linarith
    have hl : Real.log ((2 - 2 * h / 3) / (0.123 * h)) < 0 := Real.log_neg (div_pos hn hd) hx1
    rw [aeroResistanceLogLaw_real]
    exact div_pos (mul_pos_of_neg_of_neg hl hl) (by positivity)

/-- SDR-050 A: with the measurement heights 2 m above the canopy (`z_m = z_h = h + 2`) the
resistance is defined and positive for every canopy height `h > 0`. -/
theorem aeroResistanceVeg_pos {h U : ℝ} (hh : 0 < h) (hU : 0 < U) : 0 < aeroResistanceVeg h U := by
  rw [aeroResistanceVeg_real']
  apply aeroResistanceLogLaw_pos <;> norm_num <;> nlinarith

/-- X (docs): `docs/workflows/index.md:622` gives `208/u · ln(2/(0.1 h))`, which is 0 at
`h = 20` m and negative for every `h > 20`, `u > 0` (under the docs' own `h = 2 LAI`, LAI > 10). -/
@[eemt_divergence] theorem legacy_docs_ra_sign {u : ℝ} (hu : 0 < u) :
    Legacy.Docs.raDocs (20 : ℝ) u = 0 ∧ ∀ h : ℝ, 20 < h → Legacy.Docs.raDocs h u < 0 := by
  have e : ∀ h : ℝ, Legacy.Docs.raDocs h u = 208 / u * Real.log (2 / (1 / 10 * h)) := fun h => by
    show 208.0 / u * Real.log (2.0 / (0.1 * h)) = _; norm_num
  refine ⟨?_, fun h hh => ?_⟩
  · rw [e]; norm_num
  · rw [e]
    apply mul_neg_of_pos_of_neg (by positivity)
    apply Real.log_neg (by positivity)
    rw [div_lt_one (by positivity)]; linarith

end EEMT
