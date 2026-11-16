-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTVerify.Pet.Bridges
/-!
# Documented-only forms: `pet.surface_resistance_lai`, `pet.canopy_height_from_lai`,
`pet.hargreaves_samani`

The first two rows have no source: their kernels are the documentation's own code
(`EEMT.Legacy.Docs.*`), kept to state why it cannot reproduce the paper (SDR-024 A). Hargreaves-
Samani is FAO-56 Eq. 52; the docs label a different, damaged formula "simplified Hamon".

Float/ℝ differences: `Real.sqrt` of a negative number is 0 (Float: NaN); vectors keep
`T_max ≥ T_min`.
-/
namespace EEMT
open Real

/-! ## `pet.surface_resistance_lai` (docs form, no source) -/

/-- B: for every `LAI > 0` the unclipped docs resistance `1/(0.008 (1 - e^{-LAI/2}))` exceeds
`1/0.008 = 125` s m⁻¹. -/
theorem surfaceResistanceLaiUnclipped_gt {lai : ℝ} (hl : 0 < lai) :
    125 < Legacy.Docs.surfaceResistanceLaiUnclipped lai := by
  rw [Legacy.Docs.surfaceResistanceLaiUnclipped_real]
  have he : Real.exp (-(1 / 2) * lai) < 1 := by
    have := Real.exp_lt_exp.mpr (show -(1 / 2) * lai < 0 by linarith)
    rwa [Real.exp_zero] at this
  have hp : 0 < Real.exp (-(1 / 2) * lai) := Real.exp_pos _
  rw [lt_div_iff₀ (by nlinarith)]
  nlinarith

/-- B: hence the clipped docs value is above 125 s m⁻¹ for every `LAI` (with the conductance
floor and the clip), so it is never in the paper's range [38, 55] s m⁻¹. -/
theorem surfaceResistanceLai_gt (lai : ℝ) : 125 < Legacy.Docs.surfaceResistanceLai lai := by
  rw [Legacy.Docs.surfaceResistanceLai_real]
  dsimp only
  have hp : 0 < Real.exp (-(1 / 2) * lai) := Real.exp_pos _
  set g := 8 / 1000 * (1 - Real.exp (-(1 / 2) * lai)) with hgdef
  have hg : g < 8 / 1000 := by rw [hgdef]; nlinarith
  have hr : 125 < 1 / (if g < 1 / 10 ^ 6 then 1 / 10 ^ 6 else g) := by
    split_ifs with h
    · norm_num
    · have hg0 : 0 < g := lt_of_lt_of_le (by norm_num) (not_lt.mp h)
      rw [lt_div_iff₀ hg0]; linarith
  set r := 1 / (if g < 1 / 10 ^ 6 then 1 / 10 ^ 6 else g)
  split_ifs with h1 h2
  · linarith
  · norm_num
  · exact hr

/-- M: the unclipped docs resistance is strictly decreasing in `LAI > 0`. -/
theorem surfaceResistanceLaiUnclipped_strictAntiOn :
    StrictAntiOn (fun lai : ℝ => Legacy.Docs.surfaceResistanceLaiUnclipped lai) (Set.Ioi 0) := by
  intro x hx y hy hxy
  simp only [Set.mem_Ioi] at hx hy
  simp only [Legacy.Docs.surfaceResistanceLaiUnclipped_real]
  have ex : Real.exp (-(1 / 2) * x) < 1 := by
    have := Real.exp_lt_exp.mpr (show -(1 / 2) * x < 0 by linarith)
    rwa [Real.exp_zero] at this
  have hxy' : Real.exp (-(1 / 2) * y) < Real.exp (-(1 / 2) * x) :=
    Real.exp_lt_exp.mpr (by linarith)
  apply div_lt_div_of_pos_left one_pos (by nlinarith) (by nlinarith)

/-! ## `pet.canopy_height_from_lai` (docs form, no source) -/

/-- X: the two docs copies disagree for every `LAI > 0` (`2.0 LAI < 2.5 LAI`). -/
theorem canopyHeightFromLai_docs_disagree {lai : ℝ} (hl : 0 < lai) :
    Legacy.Docs.canopyHeightFromLai 2.0 lai < Legacy.Docs.canopyHeightFromLai 2.5 lai := by
  rw [Legacy.Docs.canopyHeightFromLai_real, Legacy.Docs.canopyHeightFromLai_real]
  nlinarith

/-! ## `pet.hargreaves_samani` (documented only) -/

/-- W: for `T_max ≥ T_min` the kernel uses the true square root: it is FAO-56 Eq. 52 with a number
`s ≥ 0`, `s · s = T_max - T_min`. -/
theorem hargreavesSamani_sqrt_wd {Tm Tx Tn Ra : ℝ} (h : Tn ≤ Tx) :
    ∃ s : ℝ, 0 ≤ s ∧ s * s = Tx - Tn ∧ hargreavesSamani Tm Tx Tn Ra = 0.0023 * (Tm + 17.8) * s * Ra :=
  ⟨Real.sqrt (Tx - Tn), Real.sqrt_nonneg _, Real.mul_self_sqrt (by linarith), rfl⟩

/-- B: `T_mean ≥ -17.8`, `R_a ≥ 0` give `ET_o ≥ 0` (any `T_max`, `T_min`: `Real.sqrt ≥ 0`). -/
theorem hargreavesSamani_nonneg {Tm Tx Tn Ra : ℝ} (hT : -17.8 ≤ Tm) (hRa : 0 ≤ Ra) :
    0 ≤ hargreavesSamani Tm Tx Tn Ra := by
  rw [hargreavesSamani_real]
  have : 0 ≤ Tm + 178 / 10 := by linarith
  positivity

/-- L: no diurnal range, no ET. -/
theorem hargreavesSamani_no_range (Tm T Ra : ℝ) : hargreavesSamani Tm T T Ra = 0 := by
  rw [hargreavesSamani_real]; simp

/-- X (docs, SDR-024): `docs/examples/index.md:406-407` subtracts 273.15 from Daymet
temperatures that are already in °C; its "simplified Hamon" is then 0 for every temperature up to
273.15 °C, i.e. for any real climate. -/
@[eemt_divergence] theorem legacy_docs_simplified_hamon_zero {t : ℝ} (ht : t ≤ 273.15) :
    Legacy.Docs.petSimplifiedHamon t = 0 := by
  show (let tc := t - 273.15
        0.0023 * (tc + 17.8) * Real.sqrt (if tc < (0.0 : ℝ) then 0.0 else tc) * 58.93) = 0
  dsimp only
  split_ifs with h
  · norm_num
  · have : t - 273.15 = 0 := by linarith [not_lt.mp h]
    rw [this]; norm_num

end EEMT
