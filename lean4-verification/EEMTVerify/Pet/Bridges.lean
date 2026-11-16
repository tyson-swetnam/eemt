-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTVerify.RealInst
/-!
# Bridges for the `pet` kernels

Two bridges per kernel (`EEMTVerify.RealInst`): `foo_real'` keeps the kernel's decimal literals
and is `rfl`; `foo_real` uses Mathlib numerals. Every property theorem in `EEMTVerify.Pet.*`
starts from `foo_real`. Bridges are not properties and are not counted as theorems.
-/
namespace EEMT
open Real

/-! ## Local Tetens copies -/

@[eemt_bridge] theorem Pet.svp_real' (T : ℝ) :
    Pet.svp T = 0.6108 * Real.exp (17.27 * T / (T + 237.3)) := rfl
@[eemt_bridge] theorem Pet.svp_real (T : ℝ) :
    Pet.svp T = 6108 / 10000 * Real.exp (1727 / 100 * T / (T + 2373 / 10)) := by
  rw [Pet.svp_real']; norm_num

@[eemt_bridge] theorem Pet.svpMean_real' (tmin tmax : ℝ) :
    Pet.svpMean tmin tmax = (Pet.svp tmax + Pet.svp tmin) / 2.0 := rfl
@[eemt_bridge] theorem Pet.svpMean_real (tmin tmax : ℝ) :
    Pet.svpMean tmin tmax = (Pet.svp tmax + Pet.svp tmin) / 2 := by
  rw [Pet.svpMean_real']; norm_num

/-! ## Hamon -/

@[eemt_bridge] theorem satVapourDensity_real' (e T : ℝ) :
    satVapourDensity e T = 216.7 * e / (T + 273.3) := rfl
@[eemt_bridge] theorem satVapourDensity_real (e T : ℝ) :
    satVapourDensity e T = 2167 / 10 * e / (T + 2733 / 10) := by
  rw [satVapourDensity_real']; norm_num

@[eemt_bridge] theorem hamon1963_real' (D r K : ℝ) :
    hamon1963 D r K = 0.1651 * (D / 12.0) * r * K := rfl
@[eemt_bridge] theorem hamon1963_real (D r K : ℝ) :
    hamon1963 D r K = 1651 / 10000 * (D / 12) * r * K := by
  rw [hamon1963_real']; norm_num

@[eemt_bridge] theorem hamonDaily_real' (D e T : ℝ) :
    hamonDaily D e T = if (0.0 : ℝ) < e then 29.8 * D * e / (T + 273.2) else 0.0 := rfl
@[eemt_bridge] theorem hamonDaily_real (D e T : ℝ) :
    hamonDaily D e T = if 0 < e then 298 / 10 * D * e / (T + 2732 / 10) else 0 := by
  rw [hamonDaily_real']; norm_num

@[eemt_bridge] theorem hamonHaithShoemaker_real' (H e T : ℝ) :
    hamonHaithShoemaker H e T = 2.1 * (H * H) * e / (T + 273.2) := rfl
@[eemt_bridge] theorem hamonHaithShoemaker_real (H e T : ℝ) :
    hamonHaithShoemaker H e T = 21 / 10 * H ^ 2 * e / (T + 2732 / 10) := by
  rw [hamonHaithShoemaker_real']; norm_num; ring

@[eemt_bridge] theorem petHamon_real' (H e T : ℝ) :
    petHamon H e T = if T ≤ (0.0 : ℝ) then 0.0 else hamonHaithShoemaker H e T := rfl
@[eemt_bridge] theorem petHamon_real (H e T : ℝ) :
    petHamon H e T = if T ≤ 0 then 0 else 21 / 10 * H ^ 2 * e / (T + 2732 / 10) := by
  rw [petHamon_real', hamonHaithShoemaker_real]; norm_num

@[eemt_bridge] theorem hamonPeriod_real' (n x : ℝ) : hamonPeriod n x = n * x := rfl
@[eemt_bridge] theorem hamonPeriod_real (n x : ℝ) : hamonPeriod n x = n * x := by
  rw [hamonPeriod_real']

/-! ## Aerodynamic resistance -/

@[eemt_bridge] theorem aeroResistanceOpenWater_real' (zm z0 U : ℝ) :
    aeroResistanceOpenWater zm z0 U =
      4.72 * (Real.log (zm / z0) * Real.log (zm / z0)) / (1.0 + 0.536 * U) := rfl
@[eemt_bridge] theorem aeroResistanceOpenWater_real (zm z0 U : ℝ) :
    aeroResistanceOpenWater zm z0 U =
      472 / 100 * Real.log (zm / z0) ^ 2 / (1 + 536 / 1000 * U) := by
  rw [aeroResistanceOpenWater_real']; norm_num; ring

@[eemt_bridge] theorem aeroResistanceLogLaw_real' (zm zh d zom zoh U : ℝ) :
    aeroResistanceLogLaw zm zh d zom zoh U =
      Real.log ((zm - d) / zom) * Real.log ((zh - d) / zoh) / (0.41 * 0.41 * U) := rfl
@[eemt_bridge] theorem aeroResistanceLogLaw_real (zm zh d zom zoh U : ℝ) :
    aeroResistanceLogLaw zm zh d zom zoh U =
      Real.log ((zm - d) / zom) * Real.log ((zh - d) / zoh) / (1681 / 10000 * U) := by
  rw [aeroResistanceLogLaw_real']; norm_num

@[eemt_bridge] theorem aeroResistanceVeg_real' (h U : ℝ) :
    aeroResistanceVeg h U =
      aeroResistanceLogLaw (h + 2.0) (h + 2.0) (2.0 * h / 3.0) (0.123 * h) (0.123 * h) U := rfl
@[eemt_bridge] theorem aeroResistanceVeg_real (h U : ℝ) :
    aeroResistanceVeg h U =
      Real.log ((h + 2 - 2 * h / 3) / (123 / 1000 * h)) ^ 2 / (1681 / 10000 * U) := by
  rw [aeroResistanceVeg_real', aeroResistanceLogLaw_real]; norm_num; ring

/-! ## Radiation -/

@[eemt_bridge] theorem netShortwave_real' (S a : ℝ) : netShortwave S a = (1.0 - a) * S := rfl
@[eemt_bridge] theorem netShortwave_real (S a : ℝ) : netShortwave S a = (1 - a) * S := by
  rw [netShortwave_real']; norm_num

@[eemt_bridge] theorem netLongwaveCloudTerm_real' (r : ℝ) :
    netLongwaveCloudTerm r = 1.35 * (if (1.0 : ℝ) < r then 1.0 else r) - 0.35 := rfl
@[eemt_bridge] theorem netLongwaveCloudTerm_real (r : ℝ) :
    netLongwaveCloudTerm r = 135 / 100 * min r 1 - 35 / 100 := by
  rw [netLongwaveCloudTerm_real']
  split_ifs with h
  · rw [min_eq_right (by norm_num at h; exact h.le)]; norm_num
  · rw [min_eq_left (by norm_num at h; exact h)]; norm_num

@[eemt_bridge] theorem netLongwaveHumidityTerm_real' (ea : ℝ) :
    netLongwaveHumidityTerm ea = 0.34 - 0.14 * Real.sqrt ea := rfl
@[eemt_bridge] theorem netLongwaveHumidityTerm_real (ea : ℝ) :
    netLongwaveHumidityTerm ea = 34 / 100 - 14 / 100 * Real.sqrt ea := by
  rw [netLongwaveHumidityTerm_real']; norm_num

@[eemt_bridge] theorem netLongwaveTempTerm_real' (a b : ℝ) :
    netLongwaveTempTerm a b = 4.903e-9 * (((a * a) * (a * a) + (b * b) * (b * b)) / 2.0) := rfl
@[eemt_bridge] theorem netLongwaveTempTerm_real (a b : ℝ) :
    netLongwaveTempTerm a b = 4903 / 10 ^ 12 * ((a ^ 4 + b ^ 4) / 2) := by
  rw [netLongwaveTempTerm_real']; norm_num; ring

@[eemt_bridge] theorem netLongwaveFao_real' (a b ea r : ℝ) :
    netLongwaveFao a b ea r =
      netLongwaveTempTerm a b * netLongwaveHumidityTerm ea * netLongwaveCloudTerm r := rfl
@[eemt_bridge] theorem netLongwaveFao_real (a b ea r : ℝ) :
    netLongwaveFao a b ea r = 4903 / 10 ^ 12 * ((a ^ 4 + b ^ 4) / 2) *
      (34 / 100 - 14 / 100 * Real.sqrt ea) * (135 / 100 * min r 1 - 35 / 100) := by
  rw [netLongwaveFao_real', netLongwaveTempTerm_real, netLongwaveHumidityTerm_real,
    netLongwaveCloudTerm_real]

@[eemt_bridge] theorem netRadiation_real' (S a L : ℝ) :
    netRadiation S a L =
      if netShortwave S a + L < (0.0 : ℝ) then 0.0 else netShortwave S a + L := rfl
@[eemt_bridge] theorem netRadiation_real (S a L : ℝ) :
    netRadiation S a L = if (1 - a) * S + L < 0 then 0 else (1 - a) * S + L := by
  rw [netRadiation_real', netShortwave_real]; norm_num

@[eemt_bridge] theorem soilHeatFluxMonthly_real' (Tn Tp : ℝ) :
    soilHeatFluxMonthly Tn Tp = 0.07 * (Tn - Tp) := rfl
@[eemt_bridge] theorem soilHeatFluxMonthly_real (Tn Tp : ℝ) :
    soilHeatFluxMonthly Tn Tp = 7 / 100 * (Tn - Tp) := by
  rw [soilHeatFluxMonthly_real']; norm_num

@[eemt_bridge] theorem soilHeatFluxMonthlyBackward_real' (Ti Tp : ℝ) :
    soilHeatFluxMonthlyBackward Ti Tp = 0.14 * (Ti - Tp) := rfl
@[eemt_bridge] theorem soilHeatFluxMonthlyBackward_real (Ti Tp : ℝ) :
    soilHeatFluxMonthlyBackward Ti Tp = 14 / 100 * (Ti - Tp) := by
  rw [soilHeatFluxMonthlyBackward_real']; norm_num

/-! ## Penman -/

@[eemt_bridge] theorem equilibriumEvaporation_real' (D g R : ℝ) :
    equilibriumEvaporation D g R = D * R / (2.45e6 * (D + g)) := rfl
@[eemt_bridge] theorem equilibriumEvaporation_real (D g R : ℝ) :
    equilibriumEvaporation D g R = D * R / (2450000 * (D + g)) := by
  rw [equilibriumEvaporation_real']; norm_num

@[eemt_bridge] theorem penmanAerodynamicTerm_real' (rho v tau ra D g : ℝ) :
    penmanAerodynamicTerm rho v tau ra D g =
      rho * 1013.0 * v * tau / (ra * 2.45e6 * (D + g)) := rfl
@[eemt_bridge] theorem penmanAerodynamicTerm_real (rho v tau ra D g : ℝ) :
    penmanAerodynamicTerm rho v tau ra D g =
      rho * 1013 * v * tau / (ra * 2450000 * (D + g)) := by
  rw [penmanAerodynamicTerm_real']; norm_num

@[eemt_bridge] theorem penmanCombination_real' (D g R rho v tau ra : ℝ) :
    penmanCombination D g R rho v tau ra =
      equilibriumEvaporation D g R + penmanAerodynamicTerm rho v tau ra D g := rfl
@[eemt_bridge] theorem penmanCombination_real (D g R rho v tau ra : ℝ) :
    penmanCombination D g R rho v tau ra =
      D * R / (2450000 * (D + g)) + rho * 1013 * v * tau / (ra * 2450000 * (D + g)) := by
  rw [penmanCombination_real', equilibriumEvaporation_real, penmanAerodynamicTerm_real]

@[eemt_bridge] theorem penmanCombinationOneFraction_real' (D g R rho v tau ra : ℝ) :
    penmanCombinationOneFraction D g R rho v tau ra =
      (D * R + rho * 1013.0 * v * tau / ra) / (2.45e6 * (D + g)) := rfl
@[eemt_bridge] theorem penmanCombinationOneFraction_real (D g R rho v tau ra : ℝ) :
    penmanCombinationOneFraction D g R rho v tau ra =
      (D * R + rho * 1013 * v * tau / ra) / (2450000 * (D + g)) := by
  rw [penmanCombinationOneFraction_real']; norm_num

@[eemt_bridge] theorem petPenman_real' (T D g R rho v tau ra : ℝ) :
    petPenman T D g R rho v tau ra =
      if T ≤ (0.0 : ℝ) then 0.0 else penmanCombination D g R rho v tau ra := rfl
@[eemt_bridge] theorem petPenman_real (T D g R rho v tau ra : ℝ) :
    petPenman T D g R rho v tau ra =
      if T ≤ 0 then 0 else penmanCombination D g R rho v tau ra := by
  rw [petPenman_real']; norm_num

@[eemt_bridge] theorem penmanOpenWater_real' (D g R U Dv : ℝ) :
    penmanOpenWater D g R U Dv =
      D / (D + g) * R + g / (D + g) * (6.43 * (1.0 + 0.536 * U) * Dv / 2.45) := rfl
@[eemt_bridge] theorem penmanOpenWater_real (D g R U Dv : ℝ) :
    penmanOpenWater D g R U Dv =
      D / (D + g) * R + g / (D + g) * (643 / 100 * (1 + 536 / 1000 * U) * Dv / (245 / 100)) := by
  rw [penmanOpenWater_real']; norm_num

@[eemt_bridge] theorem priestleyTaylor_real' (a D g A : ℝ) :
    priestleyTaylor a D g A = a * D * A / (2.45 * (D + g)) := rfl
@[eemt_bridge] theorem priestleyTaylor_real (a D g A : ℝ) :
    priestleyTaylor a D g A = a * D * A / (245 / 100 * (D + g)) := by
  rw [priestleyTaylor_real']; norm_num

@[eemt_bridge] theorem penmanMonteith_real' (D g A rho v ra rs : ℝ) :
    penmanMonteith D g A rho v ra rs =
      (D * A + rho * 1013.0 * v / ra) / (D + g * (1.0 + rs / ra)) := rfl
@[eemt_bridge] theorem penmanMonteith_real (D g A rho v ra rs : ℝ) :
    penmanMonteith D g A rho v ra rs =
      (D * A + rho * 1013 * v / ra) / (D + g * (1 + rs / ra)) := by
  rw [penmanMonteith_real']; norm_num

@[eemt_bridge] theorem fao56ReferenceEt0_real' (D g R T u v : ℝ) :
    fao56ReferenceEt0 D g R T u v =
      (0.408 * D * R + g * (900.0 / (T + 273.0)) * u * v) / (D + g * (1.0 + 0.34 * u)) := rfl
@[eemt_bridge] theorem fao56ReferenceEt0_real (D g R T u v : ℝ) :
    fao56ReferenceEt0 D g R T u v =
      (408 / 1000 * D * R + g * (900 / (T + 273)) * u * v) / (D + g * (1 + 34 / 100 * u)) := by
  rw [fao56ReferenceEt0_real']; norm_num

@[eemt_bridge] theorem hargreavesSamani_real' (Tm Tx Tn Ra : ℝ) :
    hargreavesSamani Tm Tx Tn Ra = 0.0023 * (Tm + 17.8) * Real.sqrt (Tx - Tn) * Ra := rfl
@[eemt_bridge] theorem hargreavesSamani_real (Tm Tx Tn Ra : ℝ) :
    hargreavesSamani Tm Tx Tn Ra = 23 / 10000 * (Tm + 178 / 10) * Real.sqrt (Tx - Tn) * Ra := by
  rw [hargreavesSamani_real']; norm_num

@[eemt_bridge] theorem petTopoPeriod_real' (n S a Tx Tn ea r T D g rho v ra : ℝ) :
    petTopoPeriod n S a Tx Tn ea r T D g rho v ra =
      petPenman T D g (1.0e6 * netRadiation S a (0.0 - n * netLongwaveFao Tx Tn ea r)) rho v
        (86400.0 * n) ra := rfl
@[eemt_bridge] theorem petTopoPeriod_real (n S a Tx Tn ea r T D g rho v ra : ℝ) :
    petTopoPeriod n S a Tx Tn ea r T D g rho v ra =
      petPenman T D g (1000000 * netRadiation S a (-(n * netLongwaveFao Tx Tn ea r))) rho v
        (86400 * n) ra := by
  rw [petTopoPeriod_real']; norm_num

/-! ## Documented forms used as row kernels -/

@[eemt_bridge] theorem Legacy.Docs.surfaceResistanceLai_real' (lai : ℝ) :
    Legacy.Docs.surfaceResistanceLai lai =
      (let g := 0.008 * (1.0 - Real.exp (-0.5 * lai))
       let r := 1.0 / (if g < (1.0e-6 : ℝ) then 1.0e-6 else g)
       if r < (38.0 : ℝ) then 38.0 else if (1000.0 : ℝ) < r then 1000.0 else r) := rfl
@[eemt_bridge] theorem Legacy.Docs.surfaceResistanceLai_real (lai : ℝ) :
    Legacy.Docs.surfaceResistanceLai lai =
      (let g := 8 / 1000 * (1 - Real.exp (-(1 / 2) * lai))
       let r := 1 / (if g < 1 / 10 ^ 6 then 1 / 10 ^ 6 else g)
       if r < 38 then 38 else if 1000 < r then 1000 else r) := by
  rw [Legacy.Docs.surfaceResistanceLai_real']; norm_num

@[eemt_bridge] theorem Legacy.Docs.surfaceResistanceLaiUnclipped_real' (lai : ℝ) :
    Legacy.Docs.surfaceResistanceLaiUnclipped lai =
      1.0 / (0.008 * (1.0 - Real.exp (-0.5 * lai))) := rfl
@[eemt_bridge] theorem Legacy.Docs.surfaceResistanceLaiUnclipped_real (lai : ℝ) :
    Legacy.Docs.surfaceResistanceLaiUnclipped lai =
      1 / (8 / 1000 * (1 - Real.exp (-(1 / 2) * lai))) := by
  rw [Legacy.Docs.surfaceResistanceLaiUnclipped_real']; norm_num

@[eemt_bridge] theorem Legacy.Docs.canopyHeightFromLai_real' (c lai : ℝ) :
    Legacy.Docs.canopyHeightFromLai c lai = c * lai := rfl
@[eemt_bridge] theorem Legacy.Docs.canopyHeightFromLai_real (c lai : ℝ) :
    Legacy.Docs.canopyHeightFromLai c lai = c * lai := by
  rw [Legacy.Docs.canopyHeightFromLai_real']

end EEMT
