-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTVerify.BiomassSupport.Common
import EEMTVerify.Units.Temperature
/-!
# Critical-zone thermodynamics: exergy balance, first and second law, exergy, NPP definition

Rows `support.exergy_balance_eq7`, `support.cz_exergy_balance`, `support.first_law`,
`support.second_law`, `support.exergy_definition`, `support.npp_definition` (tier 2; SDR-061 A:
rate forms, `σ ≥ 0`, the standard exergy, the source's symbols).

These are statements of physical laws and definitions, not computed by any pipeline. What can be
checked is their dimensional consistency (unit bridges: each law is written once at quantity level,
where only like dimensions add) and their elementary consequences.
-/
namespace EEMT.Support

/-- W m⁻² K⁻¹ (local entropy production per area). -/
noncomputable def wPerM2K : Units.Unit ⟨0, 1, -3, -1⟩ := Units.wPerM2 / Units.kelvin
/-- W K⁻¹ (entropy production rate). -/
noncomputable def wPerK : Units.Unit ⟨2, 1, -3, -1⟩ := Units.watt / Units.kelvin
/-- J K⁻¹ (entropy). -/
noncomputable def jPerK : Units.Unit ⟨2, 1, -2, -1⟩ := Units.joule / Units.kelvin
/-- m³. -/
noncomputable def m3 : Units.Unit Units.Dim.volume := Units.meter * Units.meter * Units.meter

/-! ## `support.exergy_balance_eq7` -/

/-- Bridge 1. -/
@[eemt_bridge] theorem exergyStoredRate_real' (flow destroyed : ℝ) :
    exergyStoredRate flow destroyed = flow - destroyed := rfl

/-- Bridge 2 (no literals: the same statement). -/
@[eemt_bridge] theorem exergyStoredRate_real (flow destroyed : ℝ) :
    exergyStoredRate flow destroyed = flow - destroyed := exergyStoredRate_real' flow destroyed

/-- B: `χ_DESTROYED ≥ 0` implies `Δχ_STORED ≤ χ_FLOW`; steady state `Δχ_STORED = 0` iff
`χ_FLOW = χ_DESTROYED`. -/
theorem exergyStoredRate_bounds (flow destroyed : ℝ) :
    (0 ≤ destroyed → exergyStoredRate flow destroyed ≤ flow) ∧
      (exergyStoredRate flow destroyed = 0 ↔ flow = destroyed) := by
  rw [exergyStoredRate_real]
  exact ⟨fun h => by linarith, sub_eq_zero⟩

/-! ## `support.cz_exergy_balance` -/

/-- Bridge 1. -/
@[eemt_bridge] theorem czExergyBalance_real' (lam T sigma : ℝ) :
    czExergyBalance lam T sigma = exergyStoredRate lam (T * sigma) := rfl

/-- Bridge 2. -/
@[eemt_bridge] theorem czExergyBalance_real (lam T sigma : ℝ) :
    czExergyBalance lam T sigma = lam - T * sigma := czExergyBalance_real' lam T sigma

/-- The critical-zone exergy balance as quantities: an absolute temperature times a local entropy
production (W m⁻² K⁻¹) is an energy flux, the dimension of `Λ`. -/
noncomputable def czExergyBalanceQ (lam : Units.Qty Units.Dim.energyFlux) (T : Units.AbsTemp)
    (sigma : Units.Qty ⟨0, 1, -3, -1⟩) : Units.Qty Units.Dim.energyFlux :=
  let destroyed : Units.Qty Units.Dim.energyFlux := T.toQty * sigma
  lam - destroyed

/-- U: `T [K] · σ [W m⁻² K⁻¹]` has dimension M T⁻³, that of `Λ`; the kernel's number is `ΔΦ_CZ`
in W m⁻². And the time derivative of a stock in J m⁻² is a flux in W m⁻². -/
@[eemt_unit_bridge] theorem czExergyBalance_units (lam T sigma : ℝ) :
    (czExergyBalanceQ (Units.Qty.of lam Units.wPerM2) ⟨T⟩ (Units.Qty.of sigma wPerM2K)).valIn
        Units.wPerM2 = czExergyBalance lam T sigma ∧
      Units.Dim.energyPerArea - Units.Dim.time = Units.Dim.energyFlux := by
  refine ⟨?_, by decide⟩
  simp only [czExergyBalanceQ, wPerM2K, Units.wPerM2, Units.watt, Units.meter, Units.kelvin,
    Units.AbsTemp.toQty, Units.Qty.valIn, Units.Qty.sub_si, Units.Qty.mul_si, Units.Qty.of_si,
    Units.Unit.div_factor, Units.Unit.mul_factor, czExergyBalance_real]
  ring

/-- L: steady state `ΔΦ_CZ = 0` iff `Λ = T σ` (the flow exergy is fully destroyed). -/
theorem czExergyBalance_steady (lam T sigma : ℝ) :
    czExergyBalance lam T sigma = 0 ↔ lam = T * sigma := by
  rw [czExergyBalance_real, sub_eq_zero]

/-- B: `σ ≥ 0` and `T > 0` imply `ΔΦ_CZ ≤ Λ`. -/
theorem czExergyBalance_le {lam T sigma : ℝ} (hT : 0 < T) (hs : 0 ≤ sigma) :
    czExergyBalance lam T sigma ≤ lam := by
  rw [czExergyBalance_real]
  have := mul_nonneg hT.le hs
  linarith

/-! ## `support.first_law` -/

/-- Bridge 1. -/
@[eemt_bridge] theorem firstLawRate_real' (qDot wDot : ℝ) : firstLawRate qDot wDot = qDot - wDot :=
  rfl

/-- Bridge 2 (no literals: the same statement). -/
@[eemt_bridge] theorem firstLawRate_real (qDot wDot : ℝ) : firstLawRate qDot wDot = qDot - wDot :=
  firstLawRate_real' qDot wDot

/-- The first law in rate form as quantities: heat and work rates are powers. -/
noncomputable def firstLawQ (qDot wDot : Units.Qty Units.Dim.power) : Units.Qty Units.Dim.power :=
  qDot - wDot

/-- U: `dU/dt` has dimension M L² T⁻³ (an energy per time); with `Q̇`, `Ẇ` as rates the law is
consistent and the kernel's number is `dU/dt` in W. With `Q`, `W` as energies (the docs' legend)
it is not: an energy is not a power. -/
@[eemt_unit_bridge] theorem firstLawRate_units (qDot wDot : ℝ) :
    (firstLawQ (Units.Qty.of qDot Units.watt) (Units.Qty.of wDot Units.watt)).valIn Units.watt =
        firstLawRate qDot wDot ∧
      Units.Dim.energy - Units.Dim.time = Units.Dim.power ∧
      Units.Dim.energy ≠ Units.Dim.power := by
  refine ⟨?_, by decide, by decide⟩
  simp only [firstLawQ, Units.watt, Units.Qty.valIn, Units.Qty.sub_si, Units.Qty.of_si,
    firstLawRate_real]
  ring

/-! ## `support.second_law` -/

/-- Bridge 1. -/
@[eemt_bridge] theorem entropyRate_real' (qDot T sigma : ℝ) :
    entropyRate qDot T sigma = qDot / T + sigma := rfl

/-- Bridge 2 (no literals: the same statement). -/
@[eemt_bridge] theorem entropyRate_real (qDot T sigma : ℝ) :
    entropyRate qDot T sigma = qDot / T + sigma := entropyRate_real' qDot T sigma

/-- The entropy balance as quantities: a heat rate over an absolute temperature and a production
rate, both W K⁻¹. -/
noncomputable def entropyRateQ (qDot : Units.Qty Units.Dim.power) (T : Units.AbsTemp)
    (sigma : Units.Qty ⟨2, 1, -3, -1⟩) : Units.Qty ⟨2, 1, -3, -1⟩ :=
  let exchange : Units.Qty ⟨2, 1, -3, -1⟩ := qDot / T.toQty
  exchange + sigma

/-- U: `Q̇/T` and `σ` both have dimension M L² T⁻³ Θ⁻¹ and the kernel's number is `dS/dt` in
W K⁻¹. The per-area `σ` of docs/background/index.md:36 (W m⁻² K⁻¹) has a different dimension. -/
@[eemt_unit_bridge] theorem entropyRate_units (qDot T sigma : ℝ) :
    (entropyRateQ (Units.Qty.of qDot Units.watt) ⟨T⟩ (Units.Qty.of sigma wPerK)).valIn wPerK =
        entropyRate qDot T sigma ∧
      Units.Dim.power - Units.Dim.temp = (⟨2, 1, -3, -1⟩ : Units.Dim) ∧
      (⟨0, 1, -3, -1⟩ : Units.Dim) ≠ ⟨2, 1, -3, -1⟩ := by
  refine ⟨?_, by decide, by decide⟩
  simp only [entropyRateQ, wPerK, Units.watt, Units.kelvin, Units.AbsTemp.toQty, Units.Qty.valIn,
    Units.Qty.add_si, Units.Qty.div_si, Units.Qty.of_si, Units.Unit.div_factor, entropyRate_real]
  ring

/-! ## `support.exergy_definition` -/

/-- Bridge 1. -/
@[eemt_bridge] theorem exergy_real' (U V S U0 V0 S0 p0 T0 : ℝ) :
    exergy U V S U0 V0 S0 p0 T0 = (U - U0) + p0 * (V - V0) - T0 * (S - S0) := rfl

/-- Bridge 2 (no literals: the same statement). -/
@[eemt_bridge] theorem exergy_real (U V S U0 V0 S0 p0 T0 : ℝ) :
    exergy U V S U0 V0 S0 p0 T0 = (U - U0) + p0 * (V - V0) - T0 * (S - S0) :=
  exergy_real' U V S U0 V0 S0 p0 T0

/-- The exergy as quantities: each of the three terms must be an energy for the sum to exist. -/
noncomputable def exergyQ (U U0 : Units.Qty Units.Dim.energy) (V V0 : Units.Qty Units.Dim.volume)
    (S S0 : Units.Qty ⟨2, 1, -2, -1⟩) (p0 : Units.Qty Units.Dim.pressure) (T0 : Units.AbsTemp) :
    Units.Qty Units.Dim.energy :=
  let work : Units.Qty Units.Dim.energy := p0 * (V - V0)
  let heat : Units.Qty Units.Dim.energy := T0.toQty * (S - S0)
  (U - U0) + work - heat

/-- U: each term (`U − U₀`, `p₀ (V − V₀)`, `T₀ (S − S₀)`) has dimension M L² T⁻²; the kernel's
number is `X` in J. -/
@[eemt_unit_bridge] theorem exergy_units (U V S U0 V0 S0 p0 T0 : ℝ) :
    (exergyQ (Units.Qty.of U Units.joule) (Units.Qty.of U0 Units.joule) (Units.Qty.of V m3)
      (Units.Qty.of V0 m3) (Units.Qty.of S jPerK) (Units.Qty.of S0 jPerK)
      (Units.Qty.of p0 Units.pascal) ⟨T0⟩).valIn Units.joule = exergy U V S U0 V0 S0 p0 T0 := by
  simp only [exergyQ, m3, jPerK, Units.joule, Units.meter, Units.kelvin, Units.pascal,
    Units.AbsTemp.toQty, Units.Qty.valIn, Units.Qty.add_si, Units.Qty.sub_si, Units.Qty.mul_si,
    Units.Qty.of_si, Units.Unit.div_factor, Units.Unit.mul_factor, exergy_real]
  ring

/-- L: `X = 0` at the dead state, and the docs' short form `U − T₀ S` equals `X` only up to the
constant `U₀ + p₀ V₀ − T₀ S₀` and the volume term `p₀ V` (so only at constant volume does it differ
from `X` by a constant). -/
theorem exergy_dead_state (U V S U0 V0 S0 p0 T0 : ℝ) :
    exergy U0 V0 S0 U0 V0 S0 p0 T0 = 0 ∧
      exergy U V S U0 V0 S0 p0 T0 = (U - T0 * S) + p0 * V - (U0 + p0 * V0 - T0 * S0) := by
  simp only [exergy_real]
  constructor <;> ring

/-! ## `support.npp_definition` -/

/-- Bridge 1. -/
@[eemt_bridge] theorem nppDefinition_real' (gpp pr : ℝ) : nppDefinition gpp pr = gpp - pr := rfl

/-- Bridge 2 (no literals: the same statement). -/
@[eemt_bridge] theorem nppDefinition_real (gpp pr : ℝ) : nppDefinition gpp pr = gpp - pr :=
  nppDefinition_real' gpp pr

end EEMT.Support
