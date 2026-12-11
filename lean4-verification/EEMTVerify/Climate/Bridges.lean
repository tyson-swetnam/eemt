-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTVerify.RealInst
import EEMTKernel.ClimateLegacy
/-!
# Climate kernels at ℝ: bridges

For every kernel of `EEMTKernel.Climate` and `EEMTKernel.ClimateLegacy` two bridges, both tagged
`@[eemt_bridge]` (never counted as theorems): `foo_real'` keeps the kernel's decimal literals and is
proved by `rfl`; `foo_real` uses Mathlib numerals where a literal is an integer and is proved by
`rw [foo_real']; norm_num` (for kernels whose literals are all non-integers the two statements
coincide). Every property theorem in `EEMTVerify.Climate.*` starts from `foo_real`.
-/
namespace EEMT.Climate
open Real

/-! ## Temperature -/

@[eemt_bridge] theorem lapseRateDefault_real' : (lapseRateDefault : ℝ) = 0.00649 := rfl
@[eemt_bridge] theorem lapseRateDefault_real : (lapseRateDefault : ℝ) = 649 / 100000 := by
  rw [lapseRateDefault_real']; norm_num

@[eemt_bridge] theorem lapseAdjust_real' (G T zr z : ℝ) :
    lapseAdjust G T zr z = T - G * (z - zr) := rfl
@[eemt_bridge] theorem lapseAdjust_real (G T zr z : ℝ) :
    lapseAdjust G T zr z = T - G * (z - zr) := by rw [lapseAdjust_real']

@[eemt_bridge] theorem meanTemp_real' (a b : ℝ) : meanTemp a b = (a + b) / 2.0 := rfl
@[eemt_bridge] theorem meanTemp_real (a b : ℝ) : meanTemp a b = (a + b) / 2 := by
  rw [meanTemp_real']; norm_num

@[eemt_bridge] theorem solarIndex_real' (t f : ℝ) : solarIndex t f = t / f := rfl
@[eemt_bridge] theorem solarIndex_real (t f : ℝ) : solarIndex t f = t / f := by
  rw [solarIndex_real']

@[eemt_bridge] theorem invDiff_real' (S : ℝ) : invDiff S = S - 1.0 / S := rfl
@[eemt_bridge] theorem invDiff_real (S : ℝ) : invDiff S = S - 1 / S := by
  rw [invDiff_real']; norm_num

@[eemt_bridge] theorem laiFactor_real' (L Lm : ℝ) : laiFactor L Lm = 1.0 - L / Lm := rfl
@[eemt_bridge] theorem laiFactor_real (L Lm : ℝ) : laiFactor L Lm = 1 - L / Lm := by
  rw [laiFactor_real']; norm_num

@[eemt_bridge] theorem solarTerm_real' (C S L Lm : ℝ) :
    solarTerm C S L Lm = C * (S - 1.0 / S) * (1.0 - L / Lm) := rfl
@[eemt_bridge] theorem solarTerm_real (C S L Lm : ℝ) :
    solarTerm C S L Lm = C * (S - 1 / S) * (1 - L / Lm) := by
  rw [solarTerm_real']; norm_num

@[eemt_bridge] theorem topoTemp_real' (G C tB zB z S L Lm : ℝ) :
    topoTemp G C tB zB z S L Lm = tB - G * (z - zB) + C * (S - 1.0 / S) * (1.0 - L / Lm) := rfl
@[eemt_bridge] theorem topoTemp_real (G C tB zB z S L Lm : ℝ) :
    topoTemp G C tB zB z S L Lm = tB - G * (z - zB) + C * (S - 1 / S) * (1 - L / Lm) := by
  rw [topoTemp_real']; norm_num

/-- Left fold of `+` from `a` is `a` plus the sum. -/
@[eemt_helper] theorem foldl_add_eq (xs : List ℝ) (a : ℝ) :
    xs.foldl (· + ·) a = a + xs.sum := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons, List.sum_cons, ih]; ring

/-- Left fold counting from `a` is `a` plus the length. -/
@[eemt_helper] theorem foldl_count_eq (xs : List ℝ) (a : ℝ) :
    xs.foldl (fun n _ => n + 1) a = a + xs.length := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons, List.length_cons, ih]; push_cast; ring

@[eemt_bridge] theorem sumList_real' (xs : List ℝ) : sumList xs = xs.foldl (· + ·) 0.0 := rfl
@[eemt_bridge] theorem sumList_real (xs : List ℝ) : sumList xs = xs.sum := by
  rw [sumList_real']
  have h : ((0.0 : ℝ)) = 0 := by norm_num
  rw [h, foldl_add_eq]; ring

@[eemt_bridge] theorem countList_real' (xs : List ℝ) :
    countList xs = xs.foldl (fun n _ => n + 1.0) 0.0 := rfl
@[eemt_bridge] theorem countList_real (xs : List ℝ) : countList xs = xs.length := by
  rw [countList_real']
  have h0 : ((0.0 : ℝ)) = 0 := by norm_num
  have h1 : ((1.0 : ℝ)) = 1 := by norm_num
  rw [h0, h1, foldl_count_eq]; ring

@[eemt_bridge] theorem blockMean_real' (zs : List ℝ) : blockMean zs = sumList zs / countList zs :=
  rfl
@[eemt_bridge] theorem blockMean_real (zs : List ℝ) : blockMean zs = zs.sum / zs.length := by
  rw [blockMean_real', sumList_real, countList_real]

@[eemt_bridge] theorem weightedSum_real' (ws xs : List ℝ) :
    weightedSum ws xs = sumList (List.zipWith (· * ·) ws xs) := rfl
@[eemt_bridge] theorem weightedSum_real (ws xs : List ℝ) :
    weightedSum ws xs = (List.zipWith (· * ·) ws xs).sum := by
  rw [weightedSum_real', sumList_real]

@[eemt_bridge] theorem refElevation_real' (ws zs : List ℝ) :
    refElevation ws zs = weightedSum ws zs := rfl
@[eemt_bridge] theorem refElevation_real (ws zs : List ℝ) :
    refElevation ws zs = (List.zipWith (· * ·) ws zs).sum := by
  rw [refElevation_real', weightedSum_real]

@[eemt_bridge] theorem sunsetTemp_real' (a b : ℝ) : sunsetTemp a b = a + 0.39 * (b - a) := rfl
@[eemt_bridge] theorem sunsetTemp_real (a b : ℝ) : sunsetTemp a b = a + 0.39 * (b - a) := by
  rw [sunsetTemp_real']

@[eemt_bridge] theorem diurnalDay_real' (h a b : ℝ) :
    diurnalDay h a b = a + (b - a) * Real.sin (Real.pi * (h - 6.0) / 18.0) := rfl
@[eemt_bridge] theorem diurnalDay_real (h a b : ℝ) :
    diurnalDay h a b = a + (b - a) * Real.sin (Real.pi * (h - 6) / 18) := by
  rw [diurnalDay_real']; norm_num

@[eemt_bridge] theorem diurnalNight_real' (τ a b : ℝ) :
    diurnalNight τ a b = sunsetTemp a b - (sunsetTemp a b - a) * Real.sin (Real.pi * τ / 30.0) :=
  rfl
@[eemt_bridge] theorem diurnalNight_real (τ a b : ℝ) :
    diurnalNight τ a b =
      (a + 0.39 * (b - a)) - (a + 0.39 * (b - a) - a) * Real.sin (Real.pi * τ / 30) := by
  rw [diurnalNight_real', sunsetTemp_real]; norm_num

@[eemt_bridge] theorem diurnalTemp_real' (h a b : ℝ) :
    diurnalTemp h a b =
      if h < 6.0 then diurnalNight (h + 9.0) a b
      else if h ≤ 15.0 then diurnalDay h a b else diurnalNight (h - 15.0) a b := rfl
@[eemt_bridge] theorem diurnalTemp_real (h a b : ℝ) :
    diurnalTemp h a b =
      if h < 6 then diurnalNight (h + 9) a b
      else if h ≤ 15 then diurnalDay h a b else diurnalNight (h - 15) a b := by
  rw [diurnalTemp_real']; norm_num

/-! ## Vapour pressure -/

@[eemt_bridge] theorem tetensExponent_real' (T : ℝ) :
    tetensExponent T = 17.27 * T / (T + 237.3) := rfl
@[eemt_bridge] theorem tetensExponent_real (T : ℝ) :
    tetensExponent T = 17.27 * T / (T + 237.3) := by rw [tetensExponent_real']

@[eemt_bridge] theorem svp_real' (T : ℝ) :
    svp T = 0.6108 * Real.exp (17.27 * T / (T + 237.3)) := rfl
@[eemt_bridge] theorem svp_real (T : ℝ) :
    svp T = 0.6108 * Real.exp (17.27 * T / (T + 237.3)) := by rw [svp_real']

@[eemt_bridge] theorem svpMean_real' (a b : ℝ) : svpMean a b = (svp b + svp a) / 2.0 := rfl
@[eemt_bridge] theorem svpMean_real (a b : ℝ) : svpMean a b = (svp b + svp a) / 2 := by
  rw [svpMean_real']; norm_num

@[eemt_bridge] theorem vapourPressureFromTmin_real' (a : ℝ) :
    vapourPressureFromTmin a = svp a := rfl
@[eemt_bridge] theorem vapourPressureFromTmin_real (a : ℝ) :
    vapourPressureFromTmin a = 0.6108 * Real.exp (17.27 * a / (a + 237.3)) := by
  rw [vapourPressureFromTmin_real', svp_real]

@[eemt_bridge] theorem paToKPa_real' (vp : ℝ) : paToKPa vp = vp / 1000.0 := rfl
@[eemt_bridge] theorem paToKPa_real (vp : ℝ) : paToKPa vp = vp / 1000 := by
  rw [paToKPa_real']; norm_num

@[eemt_bridge] theorem vpd_real' (es ea : ℝ) : vpd es ea = es - ea := rfl
@[eemt_bridge] theorem vpd_real (es ea : ℝ) : vpd es ea = es - ea := by rw [vpd_real']

@[eemt_bridge] theorem eaFromRh_real' (rh es : ℝ) : eaFromRh rh es = rh / 100.0 * es := rfl
@[eemt_bridge] theorem eaFromRh_real (rh es : ℝ) : eaFromRh rh es = rh / 100 * es := by
  rw [eaFromRh_real']; norm_num

@[eemt_bridge] theorem relHum_real' (ea T : ℝ) : relHum ea T = 100.0 * ea / svp T := rfl
@[eemt_bridge] theorem relHum_real (ea T : ℝ) : relHum ea T = 100 * ea / svp T := by
  rw [relHum_real']; norm_num

@[eemt_bridge] theorem specHum_real' (ea p : ℝ) : specHum ea p = 0.622 * ea / (p - 0.378 * ea) :=
  rfl
@[eemt_bridge] theorem specHum_real (ea p : ℝ) : specHum ea p = 0.622 * ea / (p - 0.378 * ea) := by
  rw [specHum_real']

@[eemt_bridge] theorem dewPointWith_real' (e0 ea : ℝ) :
    dewPointWith e0 ea = 237.3 * Real.log (ea / e0) / (17.27 - Real.log (ea / e0)) := rfl
@[eemt_bridge] theorem dewPointWith_real (e0 ea : ℝ) :
    dewPointWith e0 ea = 237.3 * Real.log (ea / e0) / (17.27 - Real.log (ea / e0)) := by
  rw [dewPointWith_real']

@[eemt_bridge] theorem dewPoint_real' (ea : ℝ) : dewPoint ea = dewPointWith 0.6108 ea := rfl
@[eemt_bridge] theorem dewPoint_real (ea : ℝ) :
    dewPoint ea = 237.3 * Real.log (ea / 0.6108) / (17.27 - Real.log (ea / 0.6108)) := by
  rw [dewPoint_real', dewPointWith_real]

@[eemt_bridge] theorem svpCC_real' (T : ℝ) :
    svpCC T = 611.73 * Real.exp (2501000.0 / 461.50 * (1.0 / 273.16 - 1.0 / T)) := rfl
@[eemt_bridge] theorem svpCC_real (T : ℝ) :
    svpCC T = 611.73 * Real.exp (2501000 / 461.5 * (1 / 273.16 - 1 / T)) := by
  rw [svpCC_real']; norm_num

@[eemt_bridge] theorem svpSlope_real' (T : ℝ) :
    svpSlope T = 4098.0 * svp T / ((T + 237.3) * (T + 237.3)) := rfl
@[eemt_bridge] theorem svpSlope_real (T : ℝ) :
    svpSlope T = 4098 * (0.6108 * Real.exp (17.27 * T / (T + 237.3))) / (T + 237.3) ^ 2 := by
  rw [svpSlope_real', svp_real]; norm_num; ring

@[eemt_bridge] theorem svpSlopeFit_real' (T : ℝ) :
    svpSlopeFit T = 0.04145 * Real.exp (0.06088 * T) := rfl
@[eemt_bridge] theorem svpSlopeFit_real (T : ℝ) :
    svpSlopeFit T = 0.04145 * Real.exp (0.06088 * T) := by rw [svpSlopeFit_real']

/-! ## Atmosphere -/

@[eemt_bridge] theorem pressureFao_real' (z : ℝ) :
    pressureFao z = 101.3 * ((293.0 - 0.0065 * z) / 293.0) ^ (5.26 : ℝ) := rfl
@[eemt_bridge] theorem pressureFao_real (z : ℝ) :
    pressureFao z = 101.3 * ((293 - 0.0065 * z) / 293) ^ (5.26 : ℝ) := by
  rw [pressureFao_real']; norm_num

@[eemt_bridge] theorem pressureIso_real' (p0 g M R T0 z : ℝ) :
    pressureIso p0 g M R T0 z = p0 * Real.exp (-(g * M * z) / (R * T0)) := rfl
@[eemt_bridge] theorem pressureIso_real (p0 g M R T0 z : ℝ) :
    pressureIso p0 g M R T0 z = p0 * Real.exp (-(g * M * z) / (R * T0)) := by
  rw [pressureIso_real']

@[eemt_bridge] theorem latentHeat_real' : (latentHeat : ℝ) = 2.45 := rfl
@[eemt_bridge] theorem latentHeat_real : (latentHeat : ℝ) = 49 / 20 := by
  rw [latentHeat_real']; norm_num

@[eemt_bridge] theorem latentHeatLinear_real' (T : ℝ) :
    latentHeatLinear T = 2.501 - 0.002361 * T := rfl
@[eemt_bridge] theorem latentHeatLinear_real (T : ℝ) :
    latentHeatLinear T = 2.501 - 0.002361 * T := by rw [latentHeatLinear_real']

@[eemt_bridge] theorem psychro_real' (P : ℝ) : psychro P = 0.001013 * P / (0.622 * 2.45) := rfl
@[eemt_bridge] theorem psychro_real (P : ℝ) : psychro P = 0.001013 * P / (0.622 * 2.45) := by
  rw [psychro_real']

@[eemt_bridge] theorem virtualTemp_real' (T : ℝ) : virtualTemp T = 1.01 * (T + 273.0) := rfl
@[eemt_bridge] theorem virtualTemp_real (T : ℝ) : virtualTemp T = 1.01 * (T + 273) := by
  rw [virtualTemp_real']; norm_num

@[eemt_bridge] theorem airDensity_real' (P T : ℝ) :
    airDensity P T = 3.486 * P / (1.01 * (T + 273.0)) := rfl
@[eemt_bridge] theorem airDensity_real (P T : ℝ) :
    airDensity P T = 3.486 * P / (1.01 * (T + 273)) := by
  rw [airDensity_real']; norm_num

/-! ## Legacy forms -/
namespace Legacy

@[eemt_bridge] theorem lapseReemt_real' (T zr z : ℝ) :
    lapseReemt T zr z = T - 0.00649 * (z - zr) := rfl
@[eemt_bridge] theorem lapseReemt_real (T zr z : ℝ) :
    lapseReemt T zr z = T - 0.00649 * (z - zr) := by rw [lapseReemt_real']

@[eemt_bridge] theorem tmeanReemt_real' (a b : ℝ) : tmeanReemt a b = (b + a) / 2.0 := rfl
@[eemt_bridge] theorem tmeanReemt_real (a b : ℝ) : tmeanReemt a b = (b + a) / 2 := by
  rw [tmeanReemt_real']; norm_num

@[eemt_bridge] theorem svpGuarded_real' (T : ℝ) :
    svpGuarded T = if 0.0 < T then 0.6108 * Real.exp (17.27 * T / (T + 237.3)) else 0.0 := rfl
@[eemt_bridge] theorem svpGuarded_real (T : ℝ) :
    svpGuarded T = if 0 < T then 0.6108 * Real.exp (17.27 * T / (T + 237.3)) else 0 := by
  rw [svpGuarded_real']; norm_num

@[eemt_bridge] theorem esGuarded_real' (a b : ℝ) :
    esGuarded a b =
      if 0.0 < tmeanReemt a b then (svpGuarded b + svpGuarded a) / 2.0 else 0.0 := rfl
@[eemt_bridge] theorem esGuarded_real (a b : ℝ) :
    esGuarded a b = if 0 < (b + a) / 2 then (svpGuarded b + svpGuarded a) / 2 else 0 := by
  rw [esGuarded_real', tmeanReemt_real]; norm_num

@[eemt_bridge] theorem svpGuardedHPa_real' (T : ℝ) :
    svpGuardedHPa T = if 0.0 < T then 6.108 * Real.exp (17.27 * T / (T + 237.3)) else 0.0 := rfl
@[eemt_bridge] theorem svpGuardedHPa_real (T : ℝ) :
    svpGuardedHPa T = if 0 < T then 6.108 * Real.exp (17.27 * T / (T + 237.3)) else 0 := by
  rw [svpGuardedHPa_real']; norm_num

@[eemt_bridge] theorem vpSTopo_real' (a b : ℝ) :
    vpSTopo a b =
      if 0.0 < tmeanReemt a b then (svpGuardedHPa b + svpGuardedHPa a) / 2.0 else 0.0 := rfl
@[eemt_bridge] theorem vpSTopo_real (a b : ℝ) :
    vpSTopo a b = if 0 < (b + a) / 2 then (svpGuardedHPa b + svpGuardedHPa a) / 2 else 0 := by
  rw [vpSTopo_real', tmeanReemt_real]; norm_num

@[eemt_bridge] theorem svpPrinted12_real' (T : ℝ) :
    svpPrinted12 T = 0.6108 * Real.exp (12.27 * T / (T + 237.3)) := rfl
@[eemt_bridge] theorem svpPrinted12_real (T : ℝ) :
    svpPrinted12 T = 0.6108 * Real.exp (12.27 * T / (T + 237.3)) := by rw [svpPrinted12_real']

@[eemt_bridge] theorem svpBase10_real' (T : ℝ) :
    svpBase10 T = 6.11 * (10.0 : ℝ) ^ (7.5 * T / (237.3 + T)) := rfl
@[eemt_bridge] theorem svpBase10_real (T : ℝ) :
    svpBase10 T = 6.11 * (10 : ℝ) ^ (7.5 * T / (237.3 + T)) := by
  rw [svpBase10_real']; norm_num

@[eemt_bridge] theorem vpLocPython_real' (T : ℝ) :
    vpLocPython T = 6.11 * (10.0 : ℝ) ^ (7.5 * T / (237.3 + T + 0.0000000001)) := rfl
@[eemt_bridge] theorem vpLocPython_real (T : ℝ) :
    vpLocPython T = 6.11 * (10 : ℝ) ^ (7.5 * T / (237.3 + T + 0.0000000001)) := by
  rw [vpLocPython_real']; norm_num

@[eemt_bridge] theorem vpLocReemt_real' (T : ℝ) :
    vpLocReemt T = 6.11 * ((10.0 : ℝ) ^ (7.5 * T) / (237.3 + T)) := rfl
@[eemt_bridge] theorem vpLocReemt_real (T : ℝ) :
    vpLocReemt T = 6.11 * ((10 : ℝ) ^ (7.5 * T) / (237.3 + T)) := by
  rw [vpLocReemt_real']; norm_num

@[eemt_bridge] theorem gPsy_real' (P : ℝ) : gPsy P = 1013.0 * P := rfl
@[eemt_bridge] theorem gPsy_real (P : ℝ) : gPsy P = 1013 * P := by rw [gPsy_real']; norm_num

@[eemt_bridge] theorem pressureReemt_real' (z : ℝ) :
    pressureReemt z = 101.3 * ((293.0 - 0.00649 * z) / 293.0) ^ (5.26 : ℝ) := rfl
@[eemt_bridge] theorem pressureReemt_real (z : ℝ) :
    pressureReemt z = 101.3 * ((293 - 0.00649 * z) / 293) ^ (5.26 : ℝ) := by
  rw [pressureReemt_real']; norm_num

@[eemt_bridge] theorem pressureIsoReemt_real' (z : ℝ) :
    pressureIsoReemt z = 101325.0 * Real.exp (-9.80665 * 0.289644 * z / (8.31447 * 288.15)) :=
  rfl
@[eemt_bridge] theorem pressureIsoReemt_real (z : ℝ) :
    pressureIsoReemt z = 101325 * Real.exp (-9.80665 * 0.289644 * z / (8.31447 * 288.15)) := by
  rw [pressureIsoReemt_real']; norm_num

@[eemt_bridge] theorem rhoA_real' (p T : ℝ) : rhoA p T = p / (287.35 * T * 273.125) := rfl
@[eemt_bridge] theorem rhoA_real (p T : ℝ) : rhoA p T = p / (287.35 * T * 273.125) := by
  rw [rhoA_real']

@[eemt_bridge] theorem rhoAReemt_real' (z T : ℝ) : rhoAReemt z T = rhoA (pressureIsoReemt z) T :=
  rfl
@[eemt_bridge] theorem rhoAReemt_real (z T : ℝ) :
    rhoAReemt z T = 101325 * Real.exp (-9.80665 * 0.289644 * z / (8.31447 * 288.15)) /
      (287.35 * T * 273.125) := by
  rw [rhoAReemt_real', rhoA_real, pressureIsoReemt_real]

@[eemt_bridge] theorem tmaxTopoReemt_real' (a S : ℝ) : tmaxTopoReemt a S = a + (S - 1.0 / S) :=
  rfl
@[eemt_bridge] theorem tmaxTopoReemt_real (a S : ℝ) : tmaxTopoReemt a S = a + (S - 1 / S) := by
  rw [tmaxTopoReemt_real']; norm_num

@[eemt_bridge] theorem tmeanTopoSeaz_real' (a b S : ℝ) :
    tmeanTopoSeaz a b S = (b + a) / 2.0 + (S - 1.0 / S) / 2.0 := rfl
@[eemt_bridge] theorem tmeanTopoSeaz_real (a b S : ℝ) :
    tmeanTopoSeaz a b S = (b + a) / 2 + (S - 1 / S) / 2 := by
  rw [tmeanTopoSeaz_real']; norm_num

@[eemt_bridge] theorem clip_real' (x : ℝ) :
    clip x = if x < 0.01 then 0.01 else if 100.0 < x then 100.0 else x := rfl
@[eemt_bridge] theorem clip_real (x : ℝ) :
    clip x = if x < 0.01 then 0.01 else if 100 < x then 100 else x := by
  rw [clip_real']; norm_num

@[eemt_bridge] theorem solarIndexProxy_real' (t m : ℝ) :
    solarIndexProxy t m = clip (if 0.0000000001 < m then t / m else 1.0) := rfl
@[eemt_bridge] theorem solarIndexProxy_real (t m : ℝ) :
    solarIndexProxy t m = clip (if 0.0000000001 < m then t / m else 1) := by
  rw [solarIndexProxy_real']; norm_num

@[eemt_bridge] theorem mVp_real' (T : ℝ) : mVp T = 0.04145 * Real.exp (0.06088 * T) := rfl
@[eemt_bridge] theorem mVp_real (T : ℝ) : mVp T = 0.04145 * Real.exp (0.06088 * T) := by
  rw [mVp_real']

end Legacy
end EEMT.Climate
