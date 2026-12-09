-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTKernel.Elem
/-!
# Water-balance and wetness-index kernels (family `water`)

Registry rows: `equations/registry.toml`, family `water`. Every kernel is generic over `Elem`
and uses decimal literals only; branches are `if a < b` / `if a ≤ b` (the class has no `max`,
`min` or list sum, so the helpers in `EEMT.Water` write them out).

Canonical forms (approved science decisions, `equations/decisions.toml`):

* SDR-014 A: Fu form of the Budyko curve with `ω = 2.63` (VZJ Eq. 8); `AET = 0` for `PPT ≤ 0`;
  the kernel requires `PET ≥ 0`.
* SDR-015 C and SDR-042 B: every kernel takes depths (mm = kg m⁻²) over one period, the same
  period for every input; the driver chooses the period (monthly by default, as published, or
  daily). The kernels are homogeneous of degree 0 or 1 in those depths, so the period length does
  not enter them; the theorems in `EEMTVerify.Water` state what changes between a daily and a
  monthly evaluation (Minkowski inequality).
* SDR-006 A and SDR-052 A: `P_eff,trad = max(0, PPT − PET)`, `P_eff,topo = PPT − AET_ZB`,
  `P_eff,topoveg = PPT − min(AET_pm, PPT)`; the temperature gate on AET is kept as a documented
  implementation rule.
* SDR-016 A: `λ = ln(a / tan β)` with `a = n c_x c_y / w` in metres; flat cells by a floor on the
  gradient.
* SDR-011 A: `α_i = max(0, λ_i) / mean_j max(0, λ_j)` (VZJ Eq. 9 with the approved rule for
  `λ ≤ 0`) and `F_i = α_i P_eff,i` (VZJ Eq. 10).

Documentation-only and legacy-tool forms (SDR-024, SDR-067) are kernels too, so that they can be
refuted or bounded: `zhang2001`, `rainFraction`, `rainSnowAmounts`, `peffFixedFraction`,
`mcwiDocs`, `minmaxWeight`, `mfdFraction`, `d8Drop`, `bilinear`, `sagaSuction`.
-/
namespace EEMT
variable {α : Type} [Elem α]

namespace Water

/-- `max 0 x`, written as a branch. -/
def pos (x : α) : α := if x < 0.0 then 0.0 else x

/-- `max x y`, written as a branch. -/
def maxOf (x y : α) : α := if x < y then y else x

/-- `min x y`, written as a branch. -/
def minOf (x y : α) : α := if x < y then x else y

/-- Sum of a list (right fold, so `listSum [a, b, c] = a + (b + (c + 0))`). -/
def listSum : List α → α
  | [] => 0.0
  | x :: xs => x + listSum xs

/-- Length of a list as an element of the carrier. -/
def listLen : List α → α
  | [] => 0.0
  | _ :: xs => 1.0 + listLen xs

end Water

/-! ## Balance, aridity, Budyko -/

/-- `water.balance_identity` (SDR-052 A): the subsurface flux `F = (PPT − AET) − SR`
(VZJ Eq. 7 rearranged; `SR` is surface runoff, negative for run-on). -/
def subsurfaceFlux (P aet sr : α) : α := (P - aet) - sr

/-- `water.aridity_index`: `φ = PET / PPT` (VZJ p. 7). Argument order: PET first. -/
def aridity (E P : α) : α := E / P

/-- `water.budyko_fu_ratio` (SDR-014 A): `F_ω(φ) = 1 + φ − (1 + φ^ω)^(1/ω)` (VZJ Eq. 8, Fu
form), for `φ ≥ 0`, `ω ≥ 1`. -/
def budykoRatio (φ ω : α) : α :=
  1.0 + φ - Elem.rpow (1.0 + Elem.rpow φ ω) (1.0 / ω)

/-- Budyko AET with a free exponent: `0` for `PPT ≤ 0`, else `PPT · F_ω(PET / PPT)`. -/
def aetBudykoW (P E ω : α) : α :=
  if P ≤ 0.0 then 0.0 else P * budykoRatio (E / P) ω

/-- `water.aet_budyko` (SDR-014 A): Zhang-Budyko AET, `ω = 2.63` (VZJ Eq. 8). Inputs are depths
over one period (SDR-015 C, SDR-042 B); `PET ≥ 0` is a precondition. -/
def aetBudyko (P E : α) : α := aetBudykoW P E 2.63

/-- `water.aet_frozen_guard` (SDR-052 A, implementation rule, unsourced): AET is 0 unless the
topographically modified mean temperature is above 0 °C (reemt.sh:194). -/
def aetGated (T aet : α) : α := if 0.0 < T then aet else 0.0

/-! ## Effective precipitation -/

/-- `PPT − AET_ZB` with a free exponent. -/
def peffBudykoW (P E ω : α) : α := P - aetBudykoW P E ω

/-- `water.peff_budyko` (SDR-052 A): `P_eff,topo = PPT − AET_ZB`, `ω = 2.63`. -/
def peffBudyko (P E : α) : α := peffBudykoW P E 2.63

/-- `water.peff_trad` (SDR-006 A): `P_eff,trad = max(0, PPT − PET)` per period. -/
def peffTrad (P E : α) : α := Water.pos (P - E)

/-- `water.peff_topoveg` (SDR-052 A): the paper's rule as printed (VZJ p. 8): `AET = AET_pm`,
except `AET = PPT` where `AET_pm > PPT`; then `P_eff = PPT − AET`. -/
def peffTopoVeg (P A : α) : α := P - Water.minOf A P

/-- `water.peff_fixed_fraction` (SDR-024, illustrative notebook form): `P_eff = 0.3 P`. -/
def peffFixedFraction (P : α) : α := 0.3 * P

/-! ## Wetness index -/

/-- `water.specific_catchment_area` (SDR-016 A): `a = n c_x c_y / w` (m) from a cell count `n`,
cell sizes `c_x`, `c_y` (m) and the contour width `w` (m). -/
def specificCatchmentArea (n cx cy w : α) : α := n * cx * cy / w

/-- `water.twi` (SDR-016 A): `λ = ln(a / tan β)`, `a` in metres, `β` in radians. -/
def twi (a β : α) : α := Elem.log (a / Elem.tan β)

/-- `water.twi_slope_floor` (SDR-016 A, flat-cell rule): `λ_f = ln(a / max(tan β, t_min))`. -/
def twiFloored (a β tmin : α) : α := Elem.log (a / Water.maxOf (Elem.tan β) tmin)

/-- `water.saga_wetness_index`, the suction factor only (SAGA_Wetness_Index.cpp:281-282):
`s(β) = (1 / t^β)^(exp(t^β))`. -/
def sagaSuction (t β : α) : α :=
  Elem.rpow (1.0 / Elem.rpow t β) (Elem.exp (Elem.rpow t β))

/-- Arithmetic mean of a list (`0/0` for the empty list; callers keep lists non-empty). -/
def mcwiMean (l : List α) : α := Water.listSum l / Water.listLen l

/-- VZJ Eq. 9 as printed: `α_i = λ_i / mean(λ)`. -/
def mcwiAlphaEq9 (l : List α) : List α := l.map fun x => x / mcwiMean l

/-- `water.mcwi_alpha` (SDR-011 A): VZJ Eq. 9 with the approved rule for `λ ≤ 0`:
`α_i = max(0, λ_i) / mean_j max(0, λ_j)`. -/
def mcwiAlpha (l : List α) : List α := mcwiAlphaEq9 (l.map Water.pos)

/-- `water.redistributed_flux` (SDR-011 A): `F_i = α_i P_eff,i` (VZJ Eq. 10). -/
def redistributedFlux (a P : α) : α := a * P

/-- `water.mcwi_docs_scaled` (docs only, SDR-024): `MCWI_i = λ_i · P̄ / λ̄`. -/
def mcwiDocs (lam pbar lbar : α) : α := lam * (pbar / lbar)

/-- `water.redistribution_minmax` (docs only, SDR-024): the min-max weight
`w_i = c (m_i − m_min)/(m_max − m_min) + (1 − c)` (docs/algorithms/topographic-analysis.md,
`redistribute_water_mcwi`). -/
def minmaxWeight (m mmin mmax c : α) : α := c * ((m - mmin) / (mmax - mmin)) + (1.0 - c)

/-! ## Flow routing (records of tools and documentation) -/

/-- `water.flow_accumulation_d8_numpy`: the drop per metre `s = Δz / (d · c)` of
scripts/eemt_smoke_test.py, with `d = 1` (cardinal) or `d = 1.414` (diagonal, not √2) and the
cell size `c`. -/
def d8Drop (dz d c : α) : α := dz / (d * c)

/-- `water.flow_routing_docs`: the MFD fraction `f_k = s_k^p / Σ_m s_m^p` of the documentation's
`mfd_flow_distribution` (`p = 1.1` there); `all` lists the drops of every lower neighbour. -/
def mfdFraction (s : α) (all : List α) (p : α) : α :=
  Elem.rpow s p / Water.listSum (all.map fun x => Elem.rpow x p)

/-- `water.twi_taudem_opentopo`: bilinear interpolation (gdalwarp `-r bilinear`) of the four
neighbouring values at fractional offsets `fx, fy ∈ [0, 1]`. -/
def bilinear (fx fy l00 l10 l01 l11 : α) : α :=
  (1.0 - fy) * ((1.0 - fx) * l00 + fx * l10) + fy * ((1.0 - fx) * l01 + fx * l11)

/-! ## Documentation-only forms -/

/-- `water.aet_zhang2001` (recalled; docs/workflows/index.md:360-363):
`F_Z(φ; w) = (1 + w φ) / (1 + w φ + 1/φ)`. -/
def zhang2001 (φ w : α) : α := (1.0 + w * φ) / (1.0 + w * φ + 1.0 / φ)

/-- `water.rain_fraction` (SDR-024, SDR-067 A; docs only): linear ramp from `-1 °C` to `3 °C`. -/
def rainFraction (T : α) : α :=
  if T ≤ -1.0 then 0.0 else if 3.0 ≤ T then 1.0 else (T + 1.0) / 4.0

/-- Rain part `f_rain(T) · P`. -/
def rainAmount (T P : α) : α := rainFraction T * P

/-- Snow part `(1 − f_rain(T)) · P`. -/
def snowAmount (T P : α) : α := (1.0 - rainFraction T) * P

/-- `water.rain_snow_amounts` (SDR-024, SDR-067 A; docs only): `(P_rain, P_snow)`. -/
def rainSnowAmounts (T P : α) : α × α := (rainAmount T P, snowAmount T P)

end EEMT
