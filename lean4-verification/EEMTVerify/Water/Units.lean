-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTVerify.Water.Mcwi
import EEMTVerify.Units.SI
/-!
# Unit bridges of the water kernels (SDR-042 B: depths per period)

The water kernels take and return depths over one period. A quantity version of each kernel is
defined on SI values (`Qty Dim.length`, metres); the unit bridge states that reading the inputs
in millimetres, evaluating in SI and reading the result in millimetres gives the kernel's value,
that the same result read in metres is `1/1000` of it, and that with `ρ_w = 1000 kg m⁻³` the depth
is the same number of kg m⁻². These hold because the kernels are homogeneous of degree 1; a kernel
that mixed a rate with a total, or that was not homogeneous, would fail them.
-/
namespace EEMT
open _root_.EEMT.Units

/-! ## Homogeneity of the clamp kernels -/

theorem peffTrad_homogeneous {P E c : ℝ} (hc : 0 ≤ c) :
    peffTrad (c * P) (c * E) = c * peffTrad P E := by
  rw [peffTrad_real, peffTrad_real, ← mul_sub, mul_max_of_nonneg _ _ hc, mul_zero]

/-! ## Quantity versions -/

/-- Budyko AET on depths (SI). -/
noncomputable def aetBudykoQ (p e : Qty Dim.length) : Qty Dim.length := ⟨aetBudyko p.si e.si⟩

/-- `P_eff,topo` on depths (SI). -/
noncomputable def peffBudykoQ (p e : Qty Dim.length) : Qty Dim.length := ⟨peffBudyko p.si e.si⟩

/-- `P_eff,trad` on depths (SI). -/
noncomputable def peffTradQ (p e : Qty Dim.length) : Qty Dim.length := ⟨peffTrad p.si e.si⟩

/-- `P_eff,topoveg` on depths (SI). -/
noncomputable def peffTopoVegQ (p a : Qty Dim.length) : Qty Dim.length :=
  ⟨peffTopoVeg p.si a.si⟩

@[eemt_helper] theorem mm_si (x : ℝ) : (Qty.of x millimeter).si = 1 / 1000 * x := by
  simp only [Qty.of_si, millimeter]; ring

@[eemt_helper] theorem valIn_mm (q : Qty Dim.length) : q.valIn millimeter = 1000 * q.si := by
  simp only [Qty.valIn, millimeter]; field_simp

@[eemt_helper] theorem valIn_m (q : Qty Dim.length) : q.valIn meter = q.si := by
  simp only [Qty.valIn, meter, div_one]

@[eemt_helper] theorem rho_mm_kg (q : Qty Dim.length) : (rhoWater * q : Qty Dim.arealMass).valIn kgPerM2 =
    1000 * q.si := by
  simp only [rhoWater, kgPerM3, kgPerM2, kilogram, meter, Qty.valIn, Qty.mul_si, Qty.of_si,
    Unit.mul_factor, Unit.div_factor]
  ring

/-- U (`water.aet_budyko`): mm in, mm out; the same value in kg m⁻²; `1/1000` of it in metres. -/
@[eemt_unit_bridge] theorem aetBudyko_units {p e : ℝ} (hp : 0 ≤ p) (he : 0 ≤ e) :
    (aetBudykoQ (Qty.of p millimeter) (Qty.of e millimeter)).valIn millimeter = aetBudyko p e ∧
      (aetBudykoQ (Qty.of p millimeter) (Qty.of e millimeter)).valIn meter =
        aetBudyko p e / 1000 ∧
      (rhoWater * aetBudykoQ (Qty.of p millimeter) (Qty.of e millimeter) :
        Qty Dim.arealMass).valIn kgPerM2 = aetBudyko p e := by
  have h : aetBudyko (1 / 1000 * p) (1 / 1000 * e) = 1 / 1000 * aetBudyko p e := by
    simp only [aetBudyko_eq_W]
    exact aetBudykoW_homogeneous hp he (by norm_num) (by norm_num)
  simp only [valIn_mm, valIn_m, rho_mm_kg, aetBudykoQ, mm_si, h]
  refine ⟨by ring, by ring, by ring⟩

/-- U (`water.peff_budyko`). -/
@[eemt_unit_bridge] theorem peffBudyko_units {p e : ℝ} (hp : 0 ≤ p) (he : 0 ≤ e) :
    (peffBudykoQ (Qty.of p millimeter) (Qty.of e millimeter)).valIn millimeter =
        peffBudyko p e ∧
      (rhoWater * peffBudykoQ (Qty.of p millimeter) (Qty.of e millimeter) :
        Qty Dim.arealMass).valIn kgPerM2 = peffBudyko p e := by
  have h : peffBudyko (1 / 1000 * p) (1 / 1000 * e) = 1 / 1000 * peffBudyko p e := by
    simp only [peffBudyko_real']
    rw [show (2.63 : ℝ) = 263 / 100 by norm_num]
    exact peffBudykoW_homogeneous hp he (by norm_num) (by norm_num)
  simp only [valIn_mm, rho_mm_kg, peffBudykoQ, mm_si, h]
  refine ⟨by ring, by ring⟩

/-- U (`water.peff_trad`): mm per month in, mm (= kg m⁻²) per month out. -/
@[eemt_unit_bridge] theorem peffTrad_units (p e : ℝ) :
    (peffTradQ (Qty.of p millimeter) (Qty.of e millimeter)).valIn millimeter = peffTrad p e ∧
      (rhoWater * peffTradQ (Qty.of p millimeter) (Qty.of e millimeter) :
        Qty Dim.arealMass).valIn kgPerM2 = peffTrad p e := by
  have h : peffTrad (1 / 1000 * p) (1 / 1000 * e) = 1 / 1000 * peffTrad p e :=
    peffTrad_homogeneous (by norm_num)
  simp only [valIn_mm, rho_mm_kg, peffTradQ, mm_si, h]
  refine ⟨by ring, by ring⟩

/-- U (`water.peff_topoveg`). -/
@[eemt_unit_bridge] theorem peffTopoVeg_units (p a : ℝ) :
    (peffTopoVegQ (Qty.of p millimeter) (Qty.of a millimeter)).valIn millimeter =
        peffTopoVeg p a ∧
      (rhoWater * peffTopoVegQ (Qty.of p millimeter) (Qty.of a millimeter) :
        Qty Dim.arealMass).valIn kgPerM2 = peffTopoVeg p a := by
  have h := peffTrad_units p a
  simp only [peffTopoVegQ, peffTradQ, peffTopoVeg_eq_peffTrad] at h ⊢
  exact h

/-- U (`water.redistributed_flux`): `α` is a pure number, so `F` has the unit of `P_eff`. -/
@[eemt_unit_bridge] theorem redistributedFlux_units (a p : ℝ) :
    (a • Qty.of p millimeter).valIn millimeter = redistributedFlux a p ∧
      (rhoWater * (a • Qty.of p millimeter) : Qty Dim.arealMass).valIn kgPerM2 =
        redistributedFlux a p := by
  simp only [valIn_mm, rho_mm_kg, Qty.smul_si, mm_si, redistributedFlux_real']
  refine ⟨by ring, by ring⟩

/-- U (`water.specific_catchment_area`): an area divided by a length is a length:
`(n c² m²) / (c m)` read in metres is `a`. -/
@[eemt_unit_bridge] theorem sca_units {n c : ℝ} (hc : c ≠ 0) :
    (Qty.cast (Qty.of (n * c * c) (meter * meter) / Qty.of c meter) :
      Qty Dim.length).valIn meter = specificCatchmentArea n c c c := by
  simp only [Qty.cast, Qty.valIn, Qty.div_si, Qty.of_si, Unit.mul_factor, meter,
    specificCatchmentArea_real']
  field_simp

end EEMT
