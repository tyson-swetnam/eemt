-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTVerify.NppEemt.Common
/-!
# Critical-zone energy balance terms (documentation-only relations)

`npp_eemt.energy_total` (VZJ Eq. 1), `npp_eemt.energy_subsurface` (VZJ Eq. 2),
`npp_eemt.energy_lambda_2011` (Rasmussen et al. 2011 Eq. 6) and the component formulas
`npp_eemt.e_et`, `npp_eemt.e_elv`, `npp_eemt.e_geo` (Rasmussen et al. 2011 p. 20). No pipeline
computes them. All terms are W m⁻² (`Dim.energyFlux`). `Units.Dim` has no amount-of-substance
exponent, so in `E_GEO` the mole is read as a pure number (it cancels in the product).
-/
namespace EEMT
open NppEemt _root_.EEMT.Units

/-- A number read in W m⁻². -/
noncomputable def wq (x : ℝ) : Qty Dim.energyFlux := Qty.of x wPerM2

@[eemt_helper] theorem wq_si (x : ℝ) : (wq x).si = x := by
  simp only [wq, Qty.of_si, wPerM2, watt, meter, Unit.div_factor, Unit.mul_factor]; ring

@[eemt_helper] theorem valIn_wPerM2 (q : Qty Dim.energyFlux) : q.valIn wPerM2 = q.si := by
  simp only [Qty.valIn, wPerM2, watt, meter, Unit.div_factor, Unit.mul_factor]; ring

/-! ## `npp_eemt.energy_total` -/

@[eemt_bridge] theorem energyTotal_real' (a b c d e f : ℝ) :
    energyTotal a b c d e f = a + b + c + d + e + f := rfl

@[eemt_bridge] theorem energyTotal_real (a b c d e f : ℝ) :
    energyTotal a b c d e f = a + b + c + d + e + f := by rw [energyTotal_real']

/-- U: as quantities, all six terms are energy fluxes (W m⁻²) and so is the sum. -/
@[eemt_unit_bridge] theorem energyTotal_units (a b c d e f : ℝ) :
    (wq a + wq b + wq c + wq d + wq e + wq f).valIn wPerM2 = energyTotal a b c d e f := by
  simp only [valIn_wPerM2, Qty.add_si, wq_si, energyTotal_real]

/-! ## `npp_eemt.energy_subsurface` -/

@[eemt_bridge] theorem energySubsurface_real' (a b c d e : ℝ) :
    energySubsurface a b c d e = a + b + c + d + e := rfl

@[eemt_bridge] theorem energySubsurface_real (a b c d e : ℝ) :
    energySubsurface a b c d e = a + b + c + d + e := by rw [energySubsurface_real']

/-- U: as quantities, all five terms and the sum are energy fluxes. -/
@[eemt_unit_bridge] theorem energySubsurface_units (a b c d e : ℝ) :
    (wq a + wq b + wq c + wq d + wq e).valIn wPerM2 = energySubsurface a b c d e := by
  simp only [valIn_wPerM2, Qty.add_si, wq_si, energySubsurface_real]

/-- L (helper, as the row asks): `E_Subsurface - E_ELEV - E_GEO - Σ E_i = E_ePPT + E_BIO`. -/
@[eemt_helper] theorem energySubsurface_sub (a b c d e : ℝ) :
    energySubsurface a b c d e - c - d - e = a + b := by
  rw [energySubsurface_real]; ring

/-- B: if `E_ELEV`, `E_GEO` and `Σ E_i` are `≥ 0`, EEMT `= E_ePPT + E_BIO ≤ E_Subsurface`. -/
theorem energySubsurface_ge {c d e : ℝ} (a b : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) :
    a + b ≤ energySubsurface a b c d e := by
  rw [energySubsurface_real]; linarith

/-- `npp_eemt.energy_total` L (restated; placed after the Eq. 2 bridges it uses): the planned
identity linking Eq. 1 to EEMT holds exactly when `E_PPT` (heat of all precipitation, Eq. 1) equals `E_ePPT` (effective precipitation, Eq. 2-3), for all
values of every term. First conjunct: `E_Total - E_ET - E_ELEV - E_GEO - Σ E_i = E_ePPT + E_BIO`
(EEMT) iff `E_PPT = E_ePPT`. Second: `E_Total - E_ET = E_Subsurface` (Eq. 2) iff
`E_PPT = E_ePPT`. So with `E_PPT = 10`, `E_ePPT = 4`, `E_BIO = 3` W m⁻² (other terms 0) the left
side is 13 and EEMT is 7. -/
theorem energyTotal_eemt_iff (et ePpt' eePpt eBio' eElev eGeo' eI : ℝ) :
    (energyTotal et ePpt' eBio' eElev eGeo' eI - et - eElev - eGeo' - eI = eePpt + eBio' ↔
        ePpt' = eePpt) ∧
      (energyTotal et ePpt' eBio' eElev eGeo' eI - et =
          energySubsurface eePpt eBio' eElev eGeo' eI ↔ ePpt' = eePpt) := by
  rw [energyTotal_real, energySubsurface_real]
  constructor <;> constructor <;> intro h <;> linarith

/-! ## `npp_eemt.energy_lambda_2011` -/

@[eemt_bridge] theorem energyLambda2011_real' (a b c d e x : ℝ) :
    energyLambda2011 a b c d e x = a + b + c + d + e + x := rfl

@[eemt_bridge] theorem energyLambda2011_real (a b c d e x : ℝ) :
    energyLambda2011 a b c d e x = a + b + c + d + e + x := by rw [energyLambda2011_real']

/-- U: as quantities, all six terms and `Λ` are energy fluxes. -/
@[eemt_unit_bridge] theorem energyLambda2011_units (a b c d e x : ℝ) :
    (wq a + wq b + wq c + wq d + wq e + wq x).valIn wPerM2 = energyLambda2011 a b c d e x := by
  simp only [valIn_wPerM2, Qty.add_si, wq_si, energyLambda2011_real]

/-- L (helper, as the row asks): with `E_PPT (2011) = E_ePPT (VZJ)` and `ξ = Σ E_i`,
`Λ = E_ET + E_Subsurface`. -/
@[eemt_helper] theorem energyLambda2011_eq (et ePpt' eBio' eElv' eGeo' xi : ℝ) :
    energyLambda2011 et ePpt' eBio' eElv' eGeo' xi =
      et + energySubsurface ePpt' eBio' eElv' eGeo' xi := by
  rw [energyLambda2011_real, energySubsurface_real]; ring

/-! ## `npp_eemt.e_et` -/

@[eemt_bridge] theorem eEt_real' (et hv : ℝ) : eEt et hv = et * hv := rfl

@[eemt_bridge] theorem eEt_real (et hv : ℝ) : eEt et hv = et * hv := by rw [eEt_real']

/-- U: `(kg m⁻² s⁻¹)(J kg⁻¹) = W m⁻²`; with `h_v = 2.45e6 J kg⁻¹`, 1 mm of water evaporated
(1 kg m⁻²) is 2.45 MJ m⁻². -/
@[eemt_unit_bridge] theorem eEt_units (et hv : ℝ) :
    (Qty.of et kgPerM2PerS * Qty.of hv jPerKg : Qty Dim.energyFlux).valIn wPerM2 = eEt et hv ∧
      (Qty.of 1 kgPerM2 * Qty.of 2450000 jPerKg : Qty Dim.energyPerArea).valIn mjPerM2 =
        2.45 := by
  constructor
  · simp only [Qty.valIn, Qty.mul_si, Qty.of_si, kgPerM2PerS, jPerKg, wPerM2, kilogram, meter,
      second, joule, watt, Unit.div_factor, Unit.mul_factor, eEt_real]
    ring
  · simp only [Qty.valIn, Qty.mul_si, Qty.of_si, kgPerM2, jPerKg, mjPerM2, kilogram, meter,
      joule, megajoule, Unit.div_factor, Unit.mul_factor]
    norm_num

/-- M: for `h_v > 0`, monotone and additive in `ET`. -/
theorem eEt_mono {hv : ℝ} (hh : 0 < hv) :
    Monotone (fun et => eEt et hv) ∧ ∀ a b : ℝ, eEt (a + b) hv = eEt a hv + eEt b hv := by
  refine ⟨fun a b hab => ?_, fun a b => ?_⟩
  · simp only [eEt_real]; nlinarith
  · simp only [eEt_real]; ring

/-! ## `npp_eemt.e_elv` -/

@[eemt_bridge] theorem eElv_real' (rho hs u : ℝ) : eElv rho hs u = rho * hs * 9.81 * u := rfl

@[eemt_bridge] theorem eElv_real (rho hs u : ℝ) : eElv rho hs u = rho * hs * (981 / 100) * u := by
  rw [eElv_real']; norm_num

/-- U: `(kg m⁻³ · m)(m s⁻²)(m s⁻¹) = kg s⁻³ = W m⁻²`. -/
@[eemt_unit_bridge] theorem eElv_units (rho hs u : ℝ) :
    ((Qty.of rho kgPerM3 * Qty.of hs meter : Qty Dim.arealMass) * gravQ * Qty.of u mPerS :
        Qty Dim.energyFlux).valIn wPerM2 = eElv rho hs u := by
  simp only [Qty.valIn, Qty.mul_si, Qty.of_si, kgPerM3, gravQ, mPerS2, mPerS, wPerM2, kilogram,
    meter, second, watt, Unit.div_factor, Unit.mul_factor, eElv_real]
  ring

/-- B: `E_ELV ≥ 0` when `ρ, H_S, U ≥ 0`. -/
theorem eElv_nonneg {rho hs u : ℝ} (hr : 0 ≤ rho) (hh : 0 ≤ hs) (hu : 0 ≤ u) :
    0 ≤ eElv rho hs u := by
  rw [eElv_real]; positivity

/-! ## `npp_eemt.e_geo` -/

@[eemt_bridge] theorem eGeo_real' (nFlux dG : ℝ) : eGeo nFlux dG = nFlux * dG := rfl

@[eemt_bridge] theorem eGeo_real (nFlux dG : ℝ) : eGeo nFlux dG = nFlux * dG := by rw [eGeo_real']

/-- U (restated, the mole read as a pure number): `(mol m⁻² s⁻¹)(J mol⁻¹) = W m⁻²`. -/
@[eemt_unit_bridge] theorem eGeo_units (nFlux dG : ℝ) :
    (Qty.of nFlux molPerM2PerS * Qty.of dG jPerMol : Qty Dim.energyFlux).valIn wPerM2 =
      eGeo nFlux dG := by
  simp only [Qty.valIn, Qty.mul_si, Qty.of_si, molPerM2PerS, jPerMol, joule, wPerM2, watt, meter,
    Unit.div_factor, Unit.mul_factor, eGeo_real]
  ring

end EEMT
