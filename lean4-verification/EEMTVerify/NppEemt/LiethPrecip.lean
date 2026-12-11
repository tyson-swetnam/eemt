-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTVerify.NppEemt.LiethTemp
/-!
# `npp_eemt.lieth_precip` and `npp_eemt.lieth_miami_min`

Kernels `EEMT.nppPrecip` and `EEMT.nppMiami` (EEMTKernel.NppEemt). Neither is part of the
published EEMT method (SDR-055 A); the Pinaleno script uses a day-wise hybrid
(`EEMT.Legacy.nppMiamiHybridPinaleno`), which differs from the annual Miami model.

Float/ℝ: no partial operation. `nppPrecip` evaluates `1 - exp(-x)` with cancellation near
`P = 0` (relative error about `ulp / (0.000664 P)`), which the registry tolerance covers with its
absolute part.
-/
namespace EEMT
open Real Filter Topology NppEemt

/-! ## `npp_eemt.lieth_precip` -/

@[eemt_bridge] theorem nppPrecip_real' (P : ℝ) :
    nppPrecip P = 3000.0 * (1.0 - Real.exp (-(0.000664 * P))) := rfl

@[eemt_bridge] theorem nppPrecip_real (P : ℝ) :
    nppPrecip P = 3000 * (1 - Real.exp (-(0.000664 * P))) := by
  rw [nppPrecip_real']; norm_num

/-- W (restated): no partial operation; the kernel is continuous on ℝ. -/
theorem nppPrecip_continuous : Continuous (nppPrecip : ℝ → ℝ) := by
  have e : (nppPrecip : ℝ → ℝ) = fun P => 3000 * (1 - Real.exp (-(0.000664 * P))) :=
    funext nppPrecip_real
  rw [e]; fun_prop

/-- B: below the asymptote 3000 for every real `P`. -/
theorem nppPrecip_lt_3000 (P : ℝ) : nppPrecip P < 3000 := by
  rw [nppPrecip_real]
  have := Real.exp_pos (-(0.000664 * P))
  linarith

/-- B: `0 ≤ nppPrecip P < 3000` for `P ≥ 0`, and `nppPrecip P < 0` for `P < 0`. -/
theorem nppPrecip_bounds (P : ℝ) :
    (0 ≤ P → 0 ≤ nppPrecip P ∧ nppPrecip P < 3000) ∧ (P < 0 → nppPrecip P < 0) := by
  refine ⟨fun hP => ⟨?_, nppPrecip_lt_3000 P⟩, fun hP => ?_⟩
  · rw [nppPrecip_real]
    have : Real.exp (-(0.000664 * P)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    linarith
  · rw [nppPrecip_real]
    have : 1 < Real.exp (-(0.000664 * P)) := Real.one_lt_exp_iff.mpr (by nlinarith)
    linarith

/-- M: strictly increasing on ℝ. -/
theorem nppPrecip_strictMono : StrictMono (nppPrecip : ℝ → ℝ) := by
  intro a b hab
  simp only [nppPrecip_real]
  have : Real.exp (-(0.000664 * b)) < Real.exp (-(0.000664 * a)) :=
    Real.exp_lt_exp.mpr (by linarith)
  linarith

/-- L: `nppPrecip 0 = 0`. -/
theorem nppPrecip_zero : nppPrecip (0 : ℝ) = 0 := by
  rw [nppPrecip_real]; simp

/-- L: tends to 3000 as `P → +∞`. -/
theorem nppPrecip_tendsto_atTop : Tendsto (nppPrecip : ℝ → ℝ) atTop (𝓝 3000) := by
  have hlin : Tendsto (fun P : ℝ => 0.000664 * P) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num) tendsto_id
  have hexp : Tendsto (fun P : ℝ => Real.exp (-(0.000664 * P))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hexp
  have h2 := (tendsto_const_nhds (x := (3000 : ℝ))).mul h
  have e : (nppPrecip : ℝ → ℝ) = fun P => 3000 * (1 - Real.exp (-(0.000664 * P))) :=
    funext nppPrecip_real
  have h3 : (3000 : ℝ) * (1 - 0) = 3000 := by norm_num
  rw [h3] at h2
  rw [e]; exact h2

/-- U: strict subadditivity, so the term must be evaluated on the annual total; the gap is
`3000 (1 - exp(-0.000664 a))(1 - exp(-0.000664 b)) > 0`. -/
theorem nppPrecip_add_lt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    nppPrecip (a + b) < nppPrecip a + nppPrecip b := by
  simp only [nppPrecip_real]
  have hx : Real.exp (-(0.000664 * a)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hy : Real.exp (-(0.000664 * b)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hxy : Real.exp (-(0.000664 * (a + b))) =
      Real.exp (-(0.000664 * a)) * Real.exp (-(0.000664 * b)) := by
    rw [← Real.exp_add]; ring_nf
  rw [hxy]
  nlinarith [mul_pos (sub_pos.mpr hx) (sub_pos.mpr hy)]

/-! ## `npp_eemt.lieth_miami_min` -/

@[eemt_bridge] theorem nppMiami_real' (T P : ℝ) :
    nppMiami T P = fmin (nppTemp T) (nppPrecip P) := rfl

@[eemt_bridge] theorem nppMiami_real (T P : ℝ) :
    nppMiami T P = min (nppTemp T) (nppPrecip P) := by
  rw [nppMiami_real', fmin_real]

/-- B: for `P ≥ 0`, `0 ≤ nppMiami < 3000` and it is below both terms. -/
theorem nppMiami_bounds (T : ℝ) {P : ℝ} (hP : 0 ≤ P) :
    0 ≤ nppMiami T P ∧ nppMiami T P < 3000 ∧ nppMiami T P ≤ nppTemp T ∧
      nppMiami T P ≤ nppPrecip P := by
  rw [nppMiami_real]
  have h1 := nppTemp_pos T
  have h2 := ((nppPrecip_bounds P).1 hP).1
  refine ⟨le_min h1.le h2, ?_, min_le_left _ _, min_le_right _ _⟩
  exact lt_of_le_of_lt (min_le_left _ _) (nppTemp_lt_3000 T)

/-- M: monotone in `T` for fixed `P` and in `P` for fixed `T`. -/
theorem nppMiami_mono (T P : ℝ) :
    Monotone (fun T' => nppMiami T' P) ∧ Monotone (fun P' => nppMiami T P') := by
  refine ⟨fun a b hab => ?_, fun a b hab => ?_⟩
  · simp only [nppMiami_real]
    exact min_le_min_right _ (nppTemp_strictMono.monotone hab)
  · simp only [nppMiami_real]
    exact min_le_min_left _ (nppPrecip_strictMono.monotone hab)

/-- L: `nppMiami T 0 = 0`, and `nppMiami T P = nppTemp T` when `nppTemp T ≤ nppPrecip P`. -/
theorem nppMiami_special (T P : ℝ) :
    nppMiami T 0 = 0 ∧ (nppTemp T ≤ nppPrecip P → nppMiami T P = nppTemp T) := by
  refine ⟨?_, fun h => by rw [nppMiami_real]; exact min_eq_left h⟩
  rw [nppMiami_real, nppPrecip_zero]
  exact min_eq_right (nppTemp_pos T).le

@[eemt_bridge] theorem Legacy.nppMiamiHybridPinaleno_real (days : List ℝ) (P : ℝ) :
    Legacy.nppMiamiHybridPinaleno days P =
      (days.map fun T => if 0 < T then min (nppTemp T) (nppPrecip P) / 365 else 0).sum := by
  unfold Legacy.nppMiamiHybridPinaleno
  rw [sumL_real]
  apply sum_map_congr
  intro T _
  rw [fmin_real]; norm_num

/-- X (SDR-055): the Pinaleno day-wise hybrid is not the annual Miami model. Witness: 365 days at
`-1 °C` (mean `-1 °C`) and `P = 850 mm`: the hybrid gives 0 (its `T > 0` guard), the annual model
`min(nppTemp (-1), nppPrecip 850) > 0`. -/
@[eemt_divergence] theorem nppMiamiHybrid_ne :
    (List.replicate 365 (-1 : ℝ)).sum / 365 = -1 ∧
      Legacy.nppMiamiHybridPinaleno (List.replicate 365 (-1 : ℝ)) 850 = 0 ∧
      0 < nppMiami (-1 : ℝ) (850 : ℝ) ∧
      Legacy.nppMiamiHybridPinaleno (List.replicate 365 (-1 : ℝ)) 850 ≠
        nppMiami (-1 : ℝ) (850 : ℝ) := by
  have hz : Legacy.nppMiamiHybridPinaleno (List.replicate 365 (-1 : ℝ)) 850 = 0 := by
    rw [Legacy.nppMiamiHybridPinaleno_real, List.map_replicate, List.sum_replicate]
    have h : ¬ (0 : ℝ) < -1 := by norm_num
    simp only [h, ite_false, smul_zero]
  have hp : 0 < nppMiami (-1 : ℝ) (850 : ℝ) := by
    rw [nppMiami_real]
    have h2 : 0 < nppPrecip (850 : ℝ) := by
      rw [← nppPrecip_zero]; exact nppPrecip_strictMono (by norm_num)
    exact lt_min (nppTemp_pos _) h2
  refine ⟨by rw [List.sum_replicate, nsmul_eq_mul]; norm_num, hz, hp, ?_⟩
  rw [hz]; exact hp.ne

end EEMT
