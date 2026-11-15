-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTVerify.RealInst
import EEMTKernel.Water
import EEMTKernel.WaterLegacy
/-!
# Bridges of the water kernels

Two bridges per kernel (`EEMTVerify.RealInst`): `foo_real'` keeps the kernel's decimal literals
and is proved by `rfl`; `foo_real` states the Mathlib-native form. Composite kernels are bridged
to their sub-kernels at `ℝ` (each sub-kernel has its own bridges). Bridges say that the generic
definition unfolds as written; they are not properties and are excluded from theorem counts.
The legacy transcriptions get the same treatment (they are definitions, not claims).
-/
namespace EEMT
open Real

/-! ## Helpers -/

@[eemt_bridge] theorem Water.pos_real' (x : ℝ) : Water.pos x = if x < 0.0 then 0.0 else x := rfl

@[eemt_bridge] theorem Water.pos_real (x : ℝ) : Water.pos x = max 0 x := by
  rw [Water.pos_real', show (0.0 : ℝ) = 0 by norm_num]
  split_ifs with h
  · exact (max_eq_left h.le).symm
  · exact (max_eq_right (not_lt.mp h)).symm

@[eemt_bridge] theorem Water.maxOf_real' (x y : ℝ) : Water.maxOf x y = if x < y then y else x :=
  rfl

@[eemt_bridge] theorem Water.maxOf_real (x y : ℝ) : Water.maxOf x y = max x y := by
  rw [Water.maxOf_real']
  split_ifs with h
  · exact (max_eq_right h.le).symm
  · exact (max_eq_left (not_lt.mp h)).symm

@[eemt_bridge] theorem Water.minOf_real' (x y : ℝ) : Water.minOf x y = if x < y then x else y :=
  rfl

@[eemt_bridge] theorem Water.minOf_real (x y : ℝ) : Water.minOf x y = min x y := by
  rw [Water.minOf_real']
  split_ifs with h
  · exact (min_eq_left h.le).symm
  · exact (min_eq_right (not_lt.mp h)).symm

@[eemt_bridge] theorem Water.listSum_real' (x : ℝ) (xs : List ℝ) :
    Water.listSum (x :: xs) = x + Water.listSum xs := rfl

@[eemt_bridge] theorem Water.listSum_real (l : List ℝ) : Water.listSum l = l.sum := by
  induction l with
  | nil => show (0.0 : ℝ) = 0; norm_num
  | cons x xs ih => rw [Water.listSum_real', ih, List.sum_cons]

@[eemt_bridge] theorem Water.listLen_real' (x : ℝ) (xs : List ℝ) :
    Water.listLen (x :: xs) = 1.0 + Water.listLen xs := rfl

@[eemt_bridge] theorem Water.listLen_real (l : List ℝ) : Water.listLen l = (l.length : ℝ) := by
  induction l with
  | nil => show (0.0 : ℝ) = _; norm_num
  | cons x xs ih =>
    rw [Water.listLen_real', ih, List.length_cons, show (1.0 : ℝ) = 1 by norm_num]; push_cast; ring

/-! ## Balance, aridity, Budyko -/

@[eemt_bridge] theorem subsurfaceFlux_real' (P aet sr : ℝ) :
    subsurfaceFlux P aet sr = (P - aet) - sr := rfl

@[eemt_bridge] theorem subsurfaceFlux_real (P aet sr : ℝ) :
    subsurfaceFlux P aet sr = P - aet - sr := rfl

@[eemt_bridge] theorem aridity_real' (E P : ℝ) : aridity E P = E / P := rfl

@[eemt_bridge] theorem aridity_real (E P : ℝ) : aridity E P = E * P⁻¹ := div_eq_mul_inv E P

@[eemt_bridge] theorem budykoRatio_real' (φ ω : ℝ) :
    budykoRatio φ ω = 1.0 + φ - (1.0 + φ ^ ω) ^ (1.0 / ω) := rfl

@[eemt_bridge] theorem budykoRatio_real (φ ω : ℝ) :
    budykoRatio φ ω = 1 + φ - (1 + φ ^ ω) ^ (1 / ω) := by
  rw [budykoRatio_real']; norm_num

@[eemt_bridge] theorem aetBudykoW_real' (P E ω : ℝ) :
    aetBudykoW P E ω = if P ≤ 0.0 then 0.0 else P * budykoRatio (E / P) ω := rfl

@[eemt_bridge] theorem aetBudykoW_real (P E ω : ℝ) :
    aetBudykoW P E ω = if P ≤ 0 then 0 else P * budykoRatio (E / P) ω := by
  rw [aetBudykoW_real', show (0.0 : ℝ) = 0 by norm_num]

@[eemt_bridge] theorem aetBudyko_real' (P E : ℝ) : aetBudyko P E = aetBudykoW P E 2.63 := rfl

/-- VZJ Eq. 8 with `ω = 2.63`, fully unfolded. -/
@[eemt_bridge] theorem aetBudyko_real (P E : ℝ) :
    aetBudyko P E = aetBudykoW P E (263 / 100) := by
  rw [aetBudyko_real', show (2.63 : ℝ) = 263 / 100 by norm_num]

@[eemt_bridge] theorem aetGated_real' (T aet : ℝ) :
    aetGated T aet = if 0.0 < T then aet else 0.0 := rfl

@[eemt_bridge] theorem aetGated_real (T aet : ℝ) :
    aetGated T aet = if 0 < T then aet else 0 := by
  rw [aetGated_real', show (0.0 : ℝ) = 0 by norm_num]

/-! ## Effective precipitation -/

@[eemt_bridge] theorem peffBudykoW_real' (P E ω : ℝ) :
    peffBudykoW P E ω = P - aetBudykoW P E ω := rfl

@[eemt_bridge] theorem peffBudykoW_real (P E ω : ℝ) :
    peffBudykoW P E ω = P - (if P ≤ 0 then 0 else P * budykoRatio (E / P) ω) := by
  rw [peffBudykoW_real', aetBudykoW_real]

@[eemt_bridge] theorem peffBudyko_real' (P E : ℝ) : peffBudyko P E = peffBudykoW P E 2.63 := rfl

@[eemt_bridge] theorem peffBudyko_real (P E : ℝ) :
    peffBudyko P E = peffBudykoW P E (263 / 100) := by
  rw [peffBudyko_real', show (2.63 : ℝ) = 263 / 100 by norm_num]

@[eemt_bridge] theorem peffTrad_real' (P E : ℝ) : peffTrad P E = Water.pos (P - E) := rfl

@[eemt_bridge] theorem peffTrad_real (P E : ℝ) : peffTrad P E = max 0 (P - E) := by
  rw [peffTrad_real', Water.pos_real]

@[eemt_bridge] theorem peffTopoVeg_real' (P A : ℝ) : peffTopoVeg P A = P - Water.minOf A P := rfl

@[eemt_bridge] theorem peffTopoVeg_real (P A : ℝ) : peffTopoVeg P A = P - min A P := by
  rw [peffTopoVeg_real', Water.minOf_real]

@[eemt_bridge] theorem peffFixedFraction_real' (P : ℝ) : peffFixedFraction P = 0.3 * P := rfl

@[eemt_bridge] theorem peffFixedFraction_real (P : ℝ) : peffFixedFraction P = 3 / 10 * P := by
  rw [peffFixedFraction_real']; norm_num

/-! ## Wetness index -/

@[eemt_bridge] theorem specificCatchmentArea_real' (n cx cy w : ℝ) :
    specificCatchmentArea n cx cy w = n * cx * cy / w := rfl

@[eemt_bridge] theorem specificCatchmentArea_real (n cx cy w : ℝ) :
    specificCatchmentArea n cx cy w = n * cx * cy * w⁻¹ := div_eq_mul_inv _ _

@[eemt_bridge] theorem twi_real' (a β : ℝ) : twi a β = Real.log (a / Real.tan β) := rfl

@[eemt_bridge] theorem twi_real (a β : ℝ) : twi a β = Real.log (a * (Real.tan β)⁻¹) := by
  rw [twi_real', div_eq_mul_inv]

@[eemt_bridge] theorem twiFloored_real' (a β tmin : ℝ) :
    twiFloored a β tmin = Real.log (a / Water.maxOf (Real.tan β) tmin) := rfl

@[eemt_bridge] theorem twiFloored_real (a β tmin : ℝ) :
    twiFloored a β tmin = Real.log (a / max (Real.tan β) tmin) := by
  rw [twiFloored_real', Water.maxOf_real]

@[eemt_bridge] theorem sagaSuction_real' (t β : ℝ) :
    sagaSuction t β = (1.0 / t ^ β) ^ Real.exp (t ^ β) := rfl

@[eemt_bridge] theorem sagaSuction_real (t β : ℝ) :
    sagaSuction t β = (1 / t ^ β) ^ Real.exp (t ^ β) := by
  rw [sagaSuction_real']; norm_num

@[eemt_bridge] theorem mcwiMean_real' (l : List ℝ) :
    mcwiMean l = Water.listSum l / Water.listLen l := rfl

@[eemt_bridge] theorem mcwiMean_real (l : List ℝ) : mcwiMean l = l.sum / l.length := by
  rw [mcwiMean_real', Water.listSum_real, Water.listLen_real]

@[eemt_bridge] theorem mcwiAlphaEq9_real' (l : List ℝ) :
    mcwiAlphaEq9 l = l.map fun x => x / mcwiMean l := rfl

@[eemt_bridge] theorem mcwiAlphaEq9_real (l : List ℝ) :
    mcwiAlphaEq9 l = l.map fun x => x / (l.sum / l.length) := by
  rw [mcwiAlphaEq9_real', mcwiMean_real]

@[eemt_bridge] theorem mcwiAlpha_real' (l : List ℝ) :
    mcwiAlpha l = mcwiAlphaEq9 (l.map Water.pos) := rfl

@[eemt_bridge] theorem mcwiAlpha_real (l : List ℝ) :
    mcwiAlpha l = mcwiAlphaEq9 (l.map fun x => max 0 x) := by
  rw [mcwiAlpha_real']
  congr 1
  exact List.map_congr_left fun x _ => Water.pos_real x

@[eemt_bridge] theorem redistributedFlux_real' (a P : ℝ) : redistributedFlux a P = a * P := rfl

@[eemt_bridge] theorem redistributedFlux_real (a P : ℝ) : redistributedFlux a P = P * a :=
  mul_comm a P

@[eemt_bridge] theorem mcwiDocs_real' (lam pbar lbar : ℝ) :
    mcwiDocs lam pbar lbar = lam * (pbar / lbar) := rfl

@[eemt_bridge] theorem mcwiDocs_real (lam pbar lbar : ℝ) :
    mcwiDocs lam pbar lbar = lam * pbar / lbar := by
  rw [mcwiDocs_real', mul_div_assoc]

@[eemt_bridge] theorem minmaxWeight_real' (m mmin mmax c : ℝ) :
    minmaxWeight m mmin mmax c = c * ((m - mmin) / (mmax - mmin)) + (1.0 - c) := rfl

@[eemt_bridge] theorem minmaxWeight_real (m mmin mmax c : ℝ) :
    minmaxWeight m mmin mmax c = c * ((m - mmin) / (mmax - mmin)) + (1 - c) := by
  rw [minmaxWeight_real']; norm_num

/-! ## Flow routing -/

@[eemt_bridge] theorem d8Drop_real' (dz d c : ℝ) : d8Drop dz d c = dz / (d * c) := rfl

@[eemt_bridge] theorem d8Drop_real (dz d c : ℝ) : d8Drop dz d c = dz * (d * c)⁻¹ :=
  div_eq_mul_inv _ _

@[eemt_bridge] theorem mfdFraction_real' (s : ℝ) (all : List ℝ) (p : ℝ) :
    mfdFraction s all p = s ^ p / Water.listSum (all.map fun x => x ^ p) := rfl

@[eemt_bridge] theorem mfdFraction_real (s : ℝ) (all : List ℝ) (p : ℝ) :
    mfdFraction s all p = s ^ p / (all.map fun x => x ^ p).sum := by
  rw [mfdFraction_real', Water.listSum_real]

@[eemt_bridge] theorem bilinear_real' (fx fy l00 l10 l01 l11 : ℝ) :
    bilinear fx fy l00 l10 l01 l11 =
      (1.0 - fy) * ((1.0 - fx) * l00 + fx * l10) + fy * ((1.0 - fx) * l01 + fx * l11) := rfl

@[eemt_bridge] theorem bilinear_real (fx fy l00 l10 l01 l11 : ℝ) :
    bilinear fx fy l00 l10 l01 l11 =
      (1 - fy) * ((1 - fx) * l00 + fx * l10) + fy * ((1 - fx) * l01 + fx * l11) := by
  rw [bilinear_real']; norm_num

/-! ## Documentation-only forms -/

@[eemt_bridge] theorem zhang2001_real' (φ w : ℝ) :
    zhang2001 φ w = (1.0 + w * φ) / (1.0 + w * φ + 1.0 / φ) := rfl

@[eemt_bridge] theorem zhang2001_real (φ w : ℝ) :
    zhang2001 φ w = (1 + w * φ) / (1 + w * φ + 1 / φ) := by
  rw [zhang2001_real']; norm_num

@[eemt_bridge] theorem rainFraction_real' (T : ℝ) :
    rainFraction T = if T ≤ -1.0 then 0.0 else if 3.0 ≤ T then 1.0 else (T + 1.0) / 4.0 := rfl

@[eemt_bridge] theorem rainFraction_real (T : ℝ) :
    rainFraction T = if T ≤ -1 then 0 else if 3 ≤ T then 1 else (T + 1) / 4 := by
  rw [rainFraction_real', show (-1.0 : ℝ) = -1 by norm_num, show (3.0 : ℝ) = 3 by norm_num,
    show (0.0 : ℝ) = 0 by norm_num, show (1.0 : ℝ) = 1 by norm_num,
    show (4.0 : ℝ) = 4 by norm_num]

@[eemt_bridge] theorem rainAmount_real' (T P : ℝ) : rainAmount T P = rainFraction T * P := rfl

@[eemt_bridge] theorem rainAmount_real (T P : ℝ) : rainAmount T P = P * rainFraction T :=
  mul_comm _ _

@[eemt_bridge] theorem snowAmount_real' (T P : ℝ) :
    snowAmount T P = (1.0 - rainFraction T) * P := rfl

@[eemt_bridge] theorem snowAmount_real (T P : ℝ) :
    snowAmount T P = (1 - rainFraction T) * P := by
  rw [snowAmount_real']; norm_num

@[eemt_bridge] theorem rainSnowAmounts_real' (T P : ℝ) :
    rainSnowAmounts T P = (rainAmount T P, snowAmount T P) := rfl

@[eemt_bridge] theorem rainSnowAmounts_real (T P : ℝ) :
    rainSnowAmounts T P = (rainFraction T * P, (1 - rainFraction T) * P) := by
  rw [rainSnowAmounts_real', rainAmount_real', snowAmount_real]

/-! ## Legacy transcriptions -/

namespace Legacy

@[eemt_bridge] theorem Reemt.peffTrad_real' (P E : ℝ) : Reemt.peffTrad P E = P - E := rfl
@[eemt_bridge] theorem Reemt.peffTrad_real (P E : ℝ) : Reemt.peffTrad P E = P + -E :=
  sub_eq_add_neg P E

@[eemt_bridge] theorem Reemt.mcwiAlpha_real' (x : ℝ) : Reemt.mcwiAlpha x = x / x := rfl
@[eemt_bridge] theorem Reemt.mcwiAlpha_real (x : ℝ) : Reemt.mcwiAlpha x = x * x⁻¹ :=
  div_eq_mul_inv x x

@[eemt_bridge] theorem Reemt.budykoInline_real' (φ : ℝ) :
    Reemt.budykoInline φ = 1.0 + φ - (1.0 + φ ^ (2.63 : ℝ)) ^ (1.0 / (2.63 : ℝ)) := rfl
@[eemt_bridge] theorem Reemt.budykoInline_real (φ : ℝ) :
    Reemt.budykoInline φ = 1 + φ - (1 + φ ^ (263 / 100 : ℝ)) ^ (1 / (263 / 100 : ℝ)) := by
  rw [Reemt.budykoInline_real']; norm_num

@[eemt_bridge] theorem Reemt.aetZb_real' (T P E : ℝ) :
    Reemt.aetZb T P E = if 0.0 < T then P * Reemt.budykoInline (E / P) else 0.0 := rfl
@[eemt_bridge] theorem Reemt.aetZb_real (T P E : ℝ) :
    Reemt.aetZb T P E = if 0 < T then P * Reemt.budykoInline (E / P) else 0 := by
  rw [Reemt.aetZb_real', show (0.0 : ℝ) = 0 by norm_num]

@[eemt_bridge] theorem Reemt.fGuarded_real' (P a peff : ℝ) :
    Reemt.fGuarded P a peff = if 0.0 < P then a * peff else 0.0 := rfl
@[eemt_bridge] theorem Reemt.fGuarded_real (P a peff : ℝ) :
    Reemt.fGuarded P a peff = if 0 < P then a * peff else 0 := by
  rw [Reemt.fGuarded_real', show (0.0 : ℝ) = 0 by norm_num]

@[eemt_bridge] theorem Python.petRatio_real' (P E : ℝ) :
    Python.petRatio P E = if 0.0 < P then E / EEMT.Water.maxOf P 1e-10 else 0.0 := rfl
@[eemt_bridge] theorem Python.petRatio_real (P E : ℝ) :
    Python.petRatio P E = if 0 < P then E / max P (1 / 10000000000) else 0 := by
  rw [Python.petRatio_real', EEMT.Water.maxOf_real, show (0.0 : ℝ) = 0 by norm_num,
    show (1e-10 : ℝ) = 1 / 10000000000 by norm_num]

@[eemt_bridge] theorem Python.aetBudyko_real' (P E : ℝ) :
    Python.aetBudyko P E = P * EEMT.budykoRatio (Python.petRatio P E) 2.63 := rfl
@[eemt_bridge] theorem Python.aetBudyko_real (P E : ℝ) :
    Python.aetBudyko P E = P * EEMT.budykoRatio (Python.petRatio P E) (263 / 100) := by
  rw [Python.aetBudyko_real', show (2.63 : ℝ) = 263 / 100 by norm_num]

@[eemt_bridge] theorem Python.mcwiAlphaMedian_real' (x med : ℝ) :
    Python.mcwiAlphaMedian x med =
      x / (if med < 0.0 then med else if 0.0 < med then med else 1.0) := rfl
@[eemt_bridge] theorem Python.mcwiAlphaMedian_real (x med : ℝ) :
    Python.mcwiAlphaMedian x med = x / (if med = 0 then 1 else med) := by
  rw [Python.mcwiAlphaMedian_real', show (0.0 : ℝ) = 0 by norm_num,
    show (1.0 : ℝ) = 1 by norm_num]
  rcases lt_trichotomy med 0 with h | h | h
  · simp [h, h.ne]
  · simp [h]
  · simp [h, h.ne', not_lt.mpr h.le]

@[eemt_bridge] theorem Smoke.twi_real' (n β : ℝ) :
    Smoke.twi n β = Real.log (n * 100.0 / EEMT.Water.maxOf (Real.tan β) 0.001) := rfl
@[eemt_bridge] theorem Smoke.twi_real (n β : ℝ) :
    Smoke.twi n β = Real.log (n * 100 / max (Real.tan β) (1 / 1000)) := by
  rw [Smoke.twi_real', EEMT.Water.maxOf_real]; norm_num

@[eemt_bridge] theorem Smoke.area_real' (n c : ℝ) : Smoke.area n c = n * c * c := rfl
@[eemt_bridge] theorem Smoke.area_real (n c : ℝ) : Smoke.area n c = n * c ^ 2 := by
  rw [Smoke.area_real']; ring

@[eemt_bridge] theorem Precompute.twi_real' (n β : ℝ) :
    Precompute.twi n β =
      Real.log (|n| * 100.0 / EEMT.Water.maxOf (Real.tan (β * Real.pi / 180.0)) 0.001) := rfl
@[eemt_bridge] theorem Precompute.twi_real (n β : ℝ) :
    Precompute.twi n β =
      Real.log (|n| * 100 / max (Real.tan (β * Real.pi / 180)) (1 / 1000)) := by
  rw [Precompute.twi_real', EEMT.Water.maxOf_real]; norm_num

@[eemt_bridge] theorem Docs.peffTopoVeg_real' (P A : ℝ) : Docs.peffTopoVeg P A = P - A := rfl
@[eemt_bridge] theorem Docs.peffTopoVeg_real (P A : ℝ) : Docs.peffTopoVeg P A = P + -A :=
  sub_eq_add_neg P A

@[eemt_bridge] theorem Docs.twiAngleFloor_real' (a β : ℝ) :
    Docs.twiAngleFloor a β = Real.log (a / Real.tan (EEMT.Water.maxOf β 0.001)) := rfl
@[eemt_bridge] theorem Docs.twiAngleFloor_real (a β : ℝ) :
    Docs.twiAngleFloor a β = Real.log (a / Real.tan (max β (1 / 1000))) := by
  rw [Docs.twiAngleFloor_real', EEMT.Water.maxOf_real]; norm_num

end Legacy
end EEMT
