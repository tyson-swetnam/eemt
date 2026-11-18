-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTVerify.NppEemt.NppCanopy
import EEMTVerify.NppEemt.LiethTemp
/-!
# `npp_eemt.e_bio`: biological energy, `E_BIO = NPP · h_BIO` (SDR-003 A, SDR-004 A)

Kernel `EEMT.eBio`, period form: NPP in g m⁻² per period to J m⁻² per period,
`eBio x = x / 1000 · 22e6`. Flux form `EEMT.eBioFlux` (kg in, `· 22e6`). The legacy r.mapcalc
copy (`EEMT.Legacy.eBioReemt`, reemt.sh:200,211) omits the `/1000`.
-/
namespace EEMT
open NppEemt _root_.EEMT.Units

@[eemt_bridge] theorem Legacy.eBioReemt_real (x : ℝ) : Legacy.eBioReemt x = x * 22000000 := by
  show x * (22000000.0 : ℝ) = _; norm_num

@[eemt_bridge] theorem Doc.eBio222_real (x : ℝ) : Doc.eBio222 x = x / 1000 * 22200000 := by
  show x / (1000.0 : ℝ) * 22200000.0 = _; norm_num

@[eemt_bridge] theorem Doc.eBioHHV_real (x : ℝ) : Doc.eBioHHV x = x / 1000 * 20250000 := by
  show x / (1000.0 : ℝ) * 20250000.0 = _; norm_num

/-- W (restated): no partial operation (division by the literal 1000 only); continuous. -/
theorem eBio_continuous : Continuous (eBio : ℝ → ℝ) := by
  have e : (eBio : ℝ → ℝ) = fun x => x / 1000 * 22000000 := funext eBio_real
  rw [e]; fun_prop

/-- E_BIO of an NPP amount, at quantity level: `(g m⁻²) · (J kg⁻¹)` is an energy per area. -/
noncomputable def eBioQ (npp : Qty Dim.arealMass) : Qty Dim.energyPerArea := npp * hBioQ

/-- U: read in g m⁻², `eBioQ` is `eBio x = 22000 x` J m⁻² and `0.022 x` MJ m⁻². The `/1000` of the
kernel is exactly the g-to-kg factor; the legacy form without it is not this quantity. -/
@[eemt_unit_bridge] theorem eBio_units (x : ℝ) :
    (eBioQ (Qty.of x gPerM2)).valIn jPerM2 = eBio x ∧ eBio x = 22000 * x ∧
      (eBioQ (Qty.of x gPerM2)).valIn mjPerM2 = 0.022 * x := by
  have h1 : (eBioQ (Qty.of x gPerM2)).valIn jPerM2 = 22000 * x := by
    simp only [eBioQ, hBioQ, Qty.valIn, Qty.mul_si, Qty.of_si, gPerM2, jPerM2, jPerKg,
      Unit.div_factor, Unit.mul_factor, gram, meter, joule, kilogram]
    norm_num; ring
  have h2 : eBio x = 22000 * x := by rw [eBio_real]; ring
  refine ⟨by rw [h1, h2], h2, ?_⟩
  simp only [eBioQ, hBioQ, Qty.valIn, Qty.mul_si, Qty.of_si, gPerM2, mjPerM2, jPerKg,
    Unit.div_factor, Unit.mul_factor, gram, meter, joule, kilogram, megajoule]
  norm_num; ring

/-- X (SDR-003; restated: the clause about the removed v4.16.0 Lean `eBio` is not checkable in
this project): the legacy r.mapcalc form is exactly 1000 times the canonical value. -/
@[eemt_divergence] theorem eBioReemt_eq (x : ℝ) : Legacy.eBioReemt x = 1000 * eBio x := by
  rw [Legacy.eBioReemt_real, eBio_real]; ring

/-- B: `eBio x ≥ 0 ↔ x ≥ 0`; composed with Lieth, `0 < eBio (nppTemp T) < 66e6` J m⁻² yr⁻¹. -/
theorem eBio_bounds (x T : ℝ) :
    (0 ≤ eBio x ↔ 0 ≤ x) ∧ 0 < eBio (nppTemp T) ∧ eBio (nppTemp T) < 66000000 := by
  have hp := nppTemp_pos T
  have hl := nppTemp_lt_3000 T
  refine ⟨?_, ?_, ?_⟩
  · rw [eBio_real]; constructor <;> intro h <;> linarith
  · rw [eBio_real]; linarith
  · rw [eBio_real]; linarith

/-- M: strictly increasing and additive, so E_BIO of a sum of period shares is the sum of the
period E_BIO. -/
theorem eBio_strictMono_add :
    StrictMono (eBio : ℝ → ℝ) ∧ ∀ a b : ℝ, eBio (a + b) = eBio a + eBio b := by
  refine ⟨fun a b hab => ?_, fun a b => ?_⟩
  · simp only [eBio_real]; linarith
  · simp only [eBio_real]; ring

/-- L: `eBio 0 = 0`. -/
theorem eBio_zero : eBio (0 : ℝ) = 0 := by rw [eBio_real]; norm_num

/-- X (flux/period): converting an annual amount (kg m⁻² yr⁻¹) to a per-second flux and back
gives the direct annual value; and the period form is the flux form applied to kilograms. -/
theorem eBioFlux_period (x : ℝ) :
    eBioFlux (x / (365 * 86400)) * (365 * 86400) = eBioFlux x ∧ eBio x = eBioFlux (x / 1000) := by
  constructor
  · rw [eBioFlux_real, eBioFlux_real]; field_simp
  · rw [eBio_real, eBioFlux_real]

/-- X (SDR-004 B and C): with `h_BIO = 22.2 MJ kg⁻¹` the value is `22.2/22` times the canonical
one; with the wood heating value `20.25 MJ kg⁻¹` it is `20.25/22` times. -/
@[eemt_divergence] theorem eBio_hBio_variants (x : ℝ) :
    Doc.eBio222 x = (22.2 / 22) * eBio x ∧ Doc.eBioHHV x = (20.25 / 22) * eBio x := by
  rw [Doc.eBio222_real, Doc.eBioHHV_real, eBio_real]
  constructor <;> ring

end EEMT
