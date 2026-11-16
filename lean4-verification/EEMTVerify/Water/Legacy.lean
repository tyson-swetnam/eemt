-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTVerify.Water.Twi
import EEMTVerify.Water.Mcwi
/-!
# Divergence theorems: legacy code and documentation against the canonical water kernels

Each legacy transcription in `EEMTKernel.WaterLegacy` is compared with the canonical kernel of
the approved decision. The divergences in the other water modules (`legacyPython_aetBudyko_agree`,
`legacySmoke_area_eq`, `twiFloored_vs_docs`, `mcwiMedian_sum`, `mcwiMedian_witness`,
`mcwiReemt_one`, `fGuarded_redundant`, `d8Docs_rotated`) sit next to the kernels they concern.
-/
namespace EEMT
open Real

/-- X (SDR-006 A): reemt.sh:201 does not clamp: `P − E` equals `max(0, P − E)` iff `E ≤ P`;
witness `P = 20`, `E = 80`: `−60` against `0`. -/
@[eemt_divergence] theorem legacyReemt_peffTrad (P E : ℝ) :
    (Legacy.Reemt.peffTrad P E = peffTrad P E ↔ E ≤ P) ∧
      Legacy.Reemt.peffTrad (20 : ℝ) 80 = -60 ∧ peffTrad (20 : ℝ) 80 = 0 := by
  refine ⟨?_, by rw [Legacy.Reemt.peffTrad_real']; norm_num,
    by rw [peffTrad_real]; norm_num⟩
  rw [Legacy.Reemt.peffTrad_real', peffTrad_real]
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    rw [max_eq_left (by linarith)] at h
    linarith
  · intro h; rw [max_eq_right (by linarith)]

/-- X (SDR-052 A): the documented TOPO-VEG form `P − A` (no clamp) equals the paper's value iff
`A ≤ P`; witness `P = 20`, `A = 50`: `−30` against `0`. -/
@[eemt_divergence] theorem legacyDocs_peffTopoVeg (P A : ℝ) :
    (Legacy.Docs.peffTopoVeg P A = peffTopoVeg P A ↔ A ≤ P) ∧
      Legacy.Docs.peffTopoVeg (20 : ℝ) 50 = -30 ∧ peffTopoVeg (20 : ℝ) 50 = 0 := by
  have h := legacyReemt_peffTrad P A
  refine ⟨?_, by rw [Legacy.Docs.peffTopoVeg_real']; norm_num,
    by rw [peffTopoVeg_eq_clamp]; norm_num⟩
  rw [peffTopoVeg_eq_peffTrad, Legacy.Docs.peffTopoVeg_real', ← Legacy.Reemt.peffTrad_real']
  exact h.1

/-- X: the legacy Python ratio `PET / max(P, 1e-10)` (0 where `P ≤ 0`) equals the aridity index
for `P ≥ 1e-10` and at `P = 0` (over ℝ both are `0` there; the Float kernel is non-finite at
`P = 0`, outside its domain `P > 0`). So on `P ≥ 0` they differ only on `0 < P < 1e-10`, e.g.
`P = 1e-11`, `PET = 1`: `1e10` against `1e11`. For `P < 0` and `PET ≠ 0` they differ: the ratio
is `0`, the index `PET / P ≠ 0`. -/
@[eemt_divergence] theorem legacyPython_petRatio {P E : ℝ} :
    ((1 / 10000000000 : ℝ) ≤ P → Legacy.Python.petRatio P E = aridity E P) ∧
      Legacy.Python.petRatio 0 E = aridity E 0 ∧
      (P < 0 → E ≠ 0 → Legacy.Python.petRatio P E ≠ aridity E P) ∧
      Legacy.Python.petRatio (1 / 100000000000 : ℝ) 1 = 10000000000 ∧
      aridity (1 : ℝ) (1 / 100000000000) = 100000000000 := by
  refine ⟨fun h => ?_, ?_, fun hP hE => ?_, ?_, ?_⟩
  · have hP : 0 < P := lt_of_lt_of_le (by norm_num) h
    rw [Legacy.Python.petRatio_real, ite_eq_left hP, max_eq_left h, aridity_real']
  · rw [Legacy.Python.petRatio_real, ite_eq_right (lt_irrefl 0), aridity_real', div_zero]
  · rw [Legacy.Python.petRatio_real, ite_eq_right (not_lt.mpr hP.le), aridity_real']
    exact (div_ne_zero hE hP.ne).symm
  · rw [Legacy.Python.petRatio_real]; norm_num
  · rw [aridity_real']; norm_num

/-- X (SDR-016 A): the smoke-test index `ln(n · 100 / max(tan β, 0.001))` is the canonical floored
index of the pseudo-specific area `a = 10 n` plus `ln 10` (total area on a 10 m grid), and where
the floor is inactive it is `λ(a) + ln 10`. -/
@[eemt_divergence] theorem legacySmoke_twi {n β : ℝ} (hn : 0 < n) :
    Legacy.Smoke.twi n β = twiFloored (specificCatchmentArea n 10 10 10) β 0.001 + Real.log 10 ∧
      (0.001 ≤ Real.tan β →
        Legacy.Smoke.twi n β = twi (specificCatchmentArea n 10 10 10) β + Real.log 10) := by
  have hsca : specificCatchmentArea n 10 10 10 = n * 10 := by
    rw [specificCatchmentArea_real']; ring
  have hm : 0 < max (Real.tan β) (1 / 1000) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have h1 : Legacy.Smoke.twi n β =
      twiFloored (specificCatchmentArea n 10 10 10) β 0.001 + Real.log 10 := by
    rw [Legacy.Smoke.twi_real, twiFloored_real, hsca, show (0.001 : ℝ) = 1 / 1000 by norm_num,
      show n * 100 / max (Real.tan β) (1 / 1000) = (n * 10 / max (Real.tan β) (1 / 1000)) * 10 by
        ring,
      Real.log_mul (by positivity) (by norm_num)]
  refine ⟨h1, fun h => ?_⟩
  rw [h1, twiFloored_eq_twi h]

/-- X (SDR-016 A): precompute_twi.sh feeds a radian slope to r.mapcalc's degree `tan`, so it
evaluates the smoke-test form at `β π / 180`. Where both floors are inactive it exceeds the
smoke-test value by `ln(tan β / tan(β π/180)) ≥ ln(180/π)` (≈ 4.048). -/
@[eemt_divergence] theorem legacyPrecompute_twi {n β : ℝ} (hn : 0 < n) (h0 : 0 < β)
    (h1 : β < π / 2) (hf : 0.001 ≤ Real.tan (β * π / 180)) :
    Legacy.Precompute.twi n β = Legacy.Smoke.twi n (β * π / 180) ∧
      Legacy.Precompute.twi n β =
        Legacy.Smoke.twi n β + Real.log (Real.tan β / Real.tan (β * π / 180)) ∧
      Legacy.Smoke.twi n β + Real.log (180 / π) ≤ Legacy.Precompute.twi n β := by
  have hdeg := tan_degree_bounds h0 h1
  have hs : 0 < Real.tan (β * π / 180) := lt_of_lt_of_le (by norm_num) hf
  have ht : 0.001 ≤ Real.tan β := by
    have : Real.tan (β * π / 180) ≤ Real.tan β := by
      have hpi := pi_pos
      have := hdeg.2.1
      have htb := tan_pos_of_mem h0 h1
      nlinarith [pi_lt_four]
    linarith
  have e1 : Legacy.Precompute.twi n β = Legacy.Smoke.twi n (β * π / 180) := by
    rw [Legacy.Precompute.twi_real, Legacy.Smoke.twi_real, abs_of_pos hn]
  have hf' : (1 / 1000 : ℝ) ≤ Real.tan (β * π / 180) := by norm_num at hf ⊢; linarith
  have ht' : (1 / 1000 : ℝ) ≤ Real.tan β := by norm_num at ht ⊢; linarith
  have htb : 0 < Real.tan β := by linarith
  have e2 : Legacy.Precompute.twi n β =
      Legacy.Smoke.twi n β + Real.log (Real.tan β / Real.tan (β * π / 180)) := by
    rw [e1, Legacy.Smoke.twi_real, Legacy.Smoke.twi_real, max_eq_left hf', max_eq_left ht',
      Real.log_div (by positivity) hs.ne', Real.log_div (by positivity) htb.ne',
      Real.log_div htb.ne' hs.ne']
    ring
  refine ⟨e1, e2, ?_⟩
  rw [e2]; linarith [hdeg.2.2]

/-- X (SDR-052 A): reemt.sh:194 is the gated canonical AET wherever `prcp > 0` (at `prcp = 0`
r.mapcalc yields `NULL`, which the transcription does not represent). -/
@[eemt_divergence] theorem legacyReemt_aetZb {T P E : ℝ} (hP : 0 < P) :
    Legacy.Reemt.aetZb T P E = aetGated T (aetBudyko P E) := by
  rw [Legacy.Reemt.aetZb_real, aetGated_real, aetBudyko_real', aetBudykoW_real,
    ite_eq_right (not_le.mpr hP), ← budykoRatio_eq_reemt]

end EEMT
