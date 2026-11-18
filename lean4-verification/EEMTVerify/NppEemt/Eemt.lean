-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTVerify.NppEemt.NppTrad
import EEMTVerify.NppEemt.EBio
import EEMTVerify.NppEemt.EPpt
/-!
# `npp_eemt.eemt_sum`, `npp_eemt.eemt_annual` and the three EEMT bindings

* `EEMT.eemtMJ a b = (a + b) / 1e6`: `EEMT = E_PPT + E_BIO` in J m⁻² per period, reported in
  MJ m⁻² per period (SDR-023 A).
* `EEMT.eemtAnnual`: `Σ_i (E_PPT,i + E_BIO,i)` over the periods of a year.
* Compositions (VZJ 2015 p. 9 bindings): `EEMT.eemtTradAnnualMJ` (Lieth NPP with the wet-month
  mask and day shares, clamped `E_PPT`), `EEMT.eemtTopoAnnualMJ` (floored NPP_TOPO, `F_i` from the
  water family) and the EXPERIMENTAL `EEMT.eemtTopoVegAnnualMJ` (SDR-050 A, Eq. 12 NPP).

What is proved is about these formulas over ℝ, not about the inputs (PET, `F_i`) that other
families compute.
-/
namespace EEMT
open NppEemt _root_.EEMT.Units

@[eemt_bridge] theorem eemtMJ_real' (a b : ℝ) : eemtMJ a b = (a + b) / 1000000.0 := rfl

@[eemt_bridge] theorem eemtMJ_real (a b : ℝ) : eemtMJ a b = (a + b) / 1000000 := by
  rw [eemtMJ_real']; norm_num

@[eemt_bridge] theorem eemtAnnual_real' (ms : List (ℝ × ℝ)) :
    eemtAnnual ms = sumL (ms.map fun m => m.1 + m.2) := rfl

@[eemt_bridge] theorem eemtAnnual_real (ms : List (ℝ × ℝ)) :
    eemtAnnual ms = (ms.map fun m => m.1 + m.2).sum := by
  rw [eemtAnnual_real', sumL_real]

@[eemt_bridge] theorem eemtTradAnnualMJ_real (ms : List (ℝ × ℝ × ℝ × ℝ)) :
    eemtTradAnnualMJ ms =
      ((ms.map fun m => ePptTradMonth m.2.1 m.2.2.1 m.1).sum + eBio (nppTradAnnual ms)) /
        1000000 := by
  show eemtMJ (sumL _) _ = _
  rw [eemtMJ_real, sumL_real]

@[eemt_bridge] theorem eemtTopoAnnualMJ_real (ms : List (ℝ × ℝ)) (z n : ℝ) :
    eemtTopoAnnualMJ ms z n =
      ((ms.map fun m => ePpt m.1 (deltaT m.2)).sum + eBio (nppTopo z n)) / 1000000 := by
  show eemtMJ (sumL _) _ = _
  rw [eemtMJ_real, sumL_real]

@[eemt_bridge] theorem eemtTopoVegAnnualMJ_real (ms : List (ℝ × ℝ)) (h : ℝ) :
    eemtTopoVegAnnualMJ ms h =
      ((ms.map fun m => ePpt m.1 (deltaT m.2)).sum + eBio (nppCanopy h)) / 1000000 := by
  show eemtMJ (sumL _) _ = _
  rw [eemtMJ_real, sumL_real]

@[eemt_bridge] theorem Legacy.eemtTradReemt_real (prcp petTrad tmean tmax tmin : ℝ) :
    Legacy.eemtTradReemt prcp petTrad tmean tmax tmin =
      (Legacy.ePptTradReemt prcp petTrad tmean +
        (if 0 < tmean then Legacy.eBioReemt (Legacy.nppTradReemt tmean tmax tmin) else 0)) /
        1000000 := by
  show (Legacy.ePptTradReemt prcp petTrad tmean +
      (if (0.0 : ℝ) < tmean then Legacy.eBioReemt (Legacy.nppTradReemt tmean tmax tmin)
        else (0.0 : ℝ))) / (1000000.0 : ℝ) = _
  norm_num

@[eemt_helper] theorem eBio_eq_mul (x : ℝ) : eBio x = x * 22000 := by rw [eBio_real]; ring

/-! ## `npp_eemt.eemt_sum` -/

/-- U: at quantity level `EEMT = E_PPT + E_BIO` adds two quantities of the same dimension; an
energy per area (J m⁻², a period total) and an energy flux (W m⁻², a rate) have different
dimensions, so `Qty` cannot add them. Read in J m⁻² and reported in MJ m⁻², the sum is the
kernel. -/
@[eemt_unit_bridge] theorem eemt_units (a b : ℝ) :
    (Qty.of a jPerM2 + Qty.of b jPerM2).valIn mjPerM2 = eemtMJ a b ∧
      (Qty.of a wPerM2 + Qty.of b wPerM2).valIn wPerM2 = a + b ∧
      Dim.energyFlux ≠ Dim.energyPerArea := by
  refine ⟨?_, ?_, by decide⟩
  · simp only [Qty.valIn, Qty.add_si, Qty.of_si, jPerM2, mjPerM2, joule, megajoule, meter,
      Unit.div_factor, Unit.mul_factor, eemtMJ_real]
    ring
  · simp only [Qty.valIn, Qty.add_si, Qty.of_si, wPerM2, watt, meter, Unit.div_factor,
      Unit.mul_factor]
    ring

/-- B (part): `eemtMJ ≥ 0` when both components are `≥ 0`. -/
theorem eemtMJ_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ eemtMJ a b := by
  rw [eemtMJ_real]; positivity

/-- M (helper, as the row asks): monotone in each component. -/
@[eemt_helper] theorem eemtMJ_mono {a a' b b' : ℝ} (ha : a ≤ a') (hb : b ≤ b') :
    eemtMJ a b ≤ eemtMJ a' b' := by
  rw [eemtMJ_real, eemtMJ_real]
  exact div_le_div_of_nonneg_right (by linarith) (by norm_num)

/-- B (part): canonical EEMT_TRAD is non-negative (clamped `P_eff`, `ΔT ≥ 0`, Lieth NPP > 0)
whenever every period length is `≥ 0`. -/
theorem eemtTradAnnualMJ_nonneg {ms : List (ℝ × ℝ × ℝ × ℝ)} (hd : ∀ m ∈ ms, 0 ≤ m.2.2.2) :
    0 ≤ eemtTradAnnualMJ ms := by
  rw [eemtTradAnnualMJ_real]
  have h1 : 0 ≤ (ms.map fun m => ePptTradMonth m.2.1 m.2.2.1 m.1).sum :=
    sum_map_nonneg fun m _ => (ePptTradMonth_bounds _ _ _).1
  have h2 : 0 ≤ eBio (nppTradAnnual ms) :=
    (eBio_bounds _ 0).1.mpr (nppTradAnnual_nonneg hd)
  positivity

/-- B (part): EEMT_TOPO with the floored NPP_TOPO (the annual value, i.e. shares summing to one)
is at least `2.2 MJ m⁻² yr⁻¹` provided `F_i ≥ 0` in every period. -/
theorem eemtTopoAnnualMJ_ge {ms : List (ℝ × ℝ)} (z n : ℝ) (hF : ∀ m ∈ ms, 0 ≤ m.1) :
    2.2 ≤ eemtTopoAnnualMJ ms z n := by
  rw [eemtTopoAnnualMJ_real]
  have h1 : 0 ≤ (ms.map fun m => ePpt m.1 (deltaT m.2)).sum :=
    sum_map_nonneg fun m hm => (ePpt_sign _ _).1 (hF m hm) (deltaT_bounds _).1
  have h2 := (eBio_nppTopo_ge z n).1
  rw [le_div_iff₀ (by norm_num)]
  linarith

/-- B (part): without `F_i ≥ 0` the bound is false. Witness from the row: `α = -0.02228`,
`P_eff = 500 mm` (`F = -11.14 kg m⁻²`), `T = 15 °C`, `NPP_TOPO = 100` (`z = 0`, `n = 0`):
EEMT_TOPO = 1.501522 MJ m⁻² < 2.2. -/
theorem eemtTopoAnnualMJ_witness :
    eemtTopoAnnualMJ [((-0.02228 : ℝ) * 500, (15 : ℝ))] 0 0 = 1.501522 := by
  rw [eemtTopoAnnualMJ_real]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, deltaT_real, ePpt_real,
    eBio_real, nppTopo_real]
  rw [max_eq_left (by norm_num : (0.39 : ℝ) * 0 + 346 * 0 - 187 ≤ 100),
    max_eq_right (by norm_num : (0 : ℝ) ≤ 15)]
  norm_num

/-- B (EXPERIMENTAL EEMT_TOPO-VEG, SDR-050 A): non-negative when every `F_i ≥ 0` and the canopy
height lies in the Eq. 12 domain `[0, 26]` m (then `E_BIO ≥ 1.0945 MJ m⁻² yr⁻¹`). -/
theorem eemtTopoVegAnnualMJ_ge {ms : List (ℝ × ℝ)} {h : ℝ} (hF : ∀ m ∈ ms, 0 ≤ m.1)
    (h0 : 0 ≤ h) (h26 : h ≤ 26) : 1.0945 ≤ eemtTopoVegAnnualMJ ms h := by
  rw [eemtTopoVegAnnualMJ_real]
  have h1 : 0 ≤ (ms.map fun m => ePpt m.1 (deltaT m.2)).sum :=
    sum_map_nonneg fun m hm => (ePpt_sign _ _).1 (hF m hm) (deltaT_bounds _).1
  have h2 := (nppCanopy_bounds h0 h26).1
  rw [eBio_real, le_div_iff₀ (by norm_num)]
  nlinarith

/-- Composition (VZJ p. 9: "for each pixel on a monthly basis"): the annual EEMT_TRAD equals the
sum of the monthly EEMT values `eemtMJ (E_PPT,i) (E_BIO(NPP_i))` (`E_BIO` is linear). -/
theorem eemtTradAnnualMJ_monthly (ms : List (ℝ × ℝ × ℝ × ℝ)) :
    eemtTradAnnualMJ ms =
      (ms.map fun m => eemtMJ (ePptTradMonth m.2.1 m.2.2.1 m.1)
        (eBio (nppTradMonth m.1 m.2.1 m.2.2.1 m.2.2.2))).sum := by
  have hb : eBio (nppTradAnnual ms) =
      (ms.map fun m => eBio (nppTradMonth m.1 m.2.1 m.2.2.1 m.2.2.2)).sum := by
    rw [nppTradAnnual_real', sumL_real]
    simp only [eBio_eq_mul]
    rw [sum_map_mul_right]
  rw [eemtTradAnnualMJ_real, hb]
  simp only [eemtMJ_real]
  rw [sum_map_div_right, sum_map_add]

/-- `exp 1.315 < 3.725`, from `exp 1 < 2.7182818286` and five Taylor terms of `exp 0.315`
(`Real.exp_bound`). -/
@[eemt_helper] theorem exp_1315_lt : Real.exp 1.315 < 3.725 := by
  have h1 := Real.exp_one_lt_d9
  have hb := Real.exp_bound (x := 0.315)
    (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 0.315)]; norm_num) (n := 5) (by norm_num)
  have h2 : Real.exp 0.315 ≤ 1.37027 := by
    have := (abs_sub_le_iff.mp hb).1
    norm_num [Finset.sum_range_succ, Nat.factorial] at this
    linarith
  have h3 : Real.exp 1.315 = Real.exp 1 * Real.exp 0.315 := by
    rw [← Real.exp_add]; norm_num
  rw [h3]
  nlinarith [Real.exp_pos 1, Real.exp_pos 0.315]

/-- `nppTemp 0 > 634.92` (the value is 634.954…). -/
@[eemt_helper] theorem nppTemp_gt_63492 : 634.92 < nppTemp (0 : ℝ) := by
  rw [nppTemp_real]
  have h := exp_1315_lt
  have e : (1.315 : ℝ) - 0.119 * 0 = 1.315 := by norm_num
  rw [e, lt_div_iff₀ (by positivity)]
  nlinarith

/-- X (SDR-002, SDR-003): the legacy monthly EEMT_Trad adds the full annual NPP times 1000
(`g` taken as `kg`) to every month: for `T = (tmax + tmin)/2 > 0` it is
`(E_PPT,legacy + 1000 · eBio (nppTemp T)) / 1e6`, which exceeds `13968 MJ m⁻²` whenever
`E_PPT,legacy ≥ 0`. -/
@[eemt_divergence] theorem eemtTradReemt_gt (prcp petTrad tmax tmin : ℝ)
    (hT : 0 < (tmax + tmin) / 2)
    (hE : 0 ≤ Legacy.ePptTradReemt prcp petTrad ((tmax + tmin) / 2)) :
    Legacy.eemtTradReemt prcp petTrad ((tmax + tmin) / 2) tmax tmin =
        (Legacy.ePptTradReemt prcp petTrad ((tmax + tmin) / 2) +
          1000 * eBio (nppTemp ((tmax + tmin) / 2))) / 1000000 ∧
      13968 < Legacy.eemtTradReemt prcp petTrad ((tmax + tmin) / 2) tmax tmin := by
  have hform : Legacy.eemtTradReemt prcp petTrad ((tmax + tmin) / 2) tmax tmin =
      (Legacy.ePptTradReemt prcp petTrad ((tmax + tmin) / 2) +
        1000 * eBio (nppTemp ((tmax + tmin) / 2))) / 1000000 := by
    rw [Legacy.eemtTradReemt_real]
    simp only [hT, ↓reduceIte]
    rw [(nppTradReemt_guard tmax tmin).1 hT, eBioReemt_eq]
  refine ⟨hform, ?_⟩
  rw [hform, eBio_real]
  have h0 := nppTemp_gt_63492
  have hm := nppTemp_strictMono hT
  rw [lt_div_iff₀ (by norm_num)]
  nlinarith

/-! ## `npp_eemt.eemt_annual` -/

/-- B: a sum of non-negative period values is non-negative. -/
theorem eemtAnnual_nonneg {ms : List (ℝ × ℝ)} (h : ∀ m ∈ ms, 0 ≤ m.1 ∧ 0 ≤ m.2) :
    0 ≤ eemtAnnual ms := by
  rw [eemtAnnual_real]
  exact sum_map_nonneg fun m hm => add_nonneg (h m hm).1 (h m hm).2

/-- U: the mean annual flux. With period totals `E_i = E_PPT,i + E_BIO,i` (J m⁻²) and lengths
`d_i > 0` (days), the day-weighted mean of the period fluxes `E_i / (d_i · 86400)` is
`EEMT_yr / (365 · 86400)` W m⁻². -/
@[eemt_unit_bridge] theorem eemtAnnual_mean_flux {ms : List ((ℝ × ℝ) × ℝ)}
    (hd : ∀ m ∈ ms, 0 < m.2) :
    (ms.map fun m => (m.2 / 365) * ((m.1.1 + m.1.2) / (m.2 * 86400))).sum =
      eemtAnnual (ms.map Prod.fst) / (365 * 86400) := by
  have h : ∀ m ∈ ms, (m.2 / 365) * ((m.1.1 + m.1.2) / (m.2 * 86400)) =
      (m.1.1 + m.1.2) / (365 * 86400) := by
    intro m hm
    have := (hd m hm).ne'
    field_simp
  rw [sum_map_congr h, sum_map_div_right, eemtAnnual_real, List.map_map]
  rfl

@[eemt_helper] theorem sum_map_const {ι : Type} (l : List ι) (c : ℝ) :
    (l.map fun _ => c).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons]; push_cast; ring

/-- `docs/workflows/index.md:176-180` form at ℝ, literal-preserving. -/
@[eemt_bridge] theorem Doc.eemtAnnualUnweightedMean_real' (ms : List ((ℝ × ℝ) × ℝ)) :
    Doc.eemtAnnualUnweightedMean ms =
      sumL (ms.map fun m => (m.1.1 + m.1.2) / (m.2 * 86400.0)) /
        sumL (ms.map fun _ => (1.0 : ℝ)) := rfl

/-- The documented form: `(Σ_i E_i / (d_i · 86400)) / n`, `n` the number of periods. -/
@[eemt_bridge] theorem Doc.eemtAnnualUnweightedMean_real (ms : List ((ℝ × ℝ) × ℝ)) :
    Doc.eemtAnnualUnweightedMean ms =
      (ms.map fun m => (m.1.1 + m.1.2) / (m.2 * 86400)).sum / ms.length := by
  rw [Doc.eemtAnnualUnweightedMean_real', sumL_real, sumL_real, sum_map_const]
  norm_num

/-- X (`docs/workflows/index.md:176-180` vs `eemtAnnual`): the documented unweighted mean of the
period fluxes is not the canonical day-weighted mean `eemtAnnual (E_i) / (Σ d_i · 86400)`, both
computed from the same period records `((E_PPT,i, E_BIO,i), d_i)`. Witness: a 31-day period
with `E_i = 31 · 86400 J m⁻²` (flux 1 W m⁻²) and a 28-day period with `E_i = 0`: unweighted
`1/2`, day-weighted `31/59`. -/
@[eemt_divergence] theorem eemtAnnual_unweighted_ne :
    Doc.eemtAnnualUnweightedMean [(((31 * 86400 : ℝ), (0 : ℝ)), (31 : ℝ)), ((0, 0), 28)] = 1 / 2 ∧
      eemtAnnual ([(((31 * 86400 : ℝ), (0 : ℝ)), (31 : ℝ)), ((0, 0), 28)].map Prod.fst) /
          (([(((31 * 86400 : ℝ), (0 : ℝ)), (31 : ℝ)), ((0, 0), 28)].map Prod.snd).sum * 86400) =
        31 / 59 ∧
      Doc.eemtAnnualUnweightedMean [(((31 * 86400 : ℝ), (0 : ℝ)), (31 : ℝ)), ((0, 0), 28)] ≠
        eemtAnnual ([(((31 * 86400 : ℝ), (0 : ℝ)), (31 : ℝ)), ((0, 0), 28)].map Prod.fst) /
          (([(((31 * 86400 : ℝ), (0 : ℝ)), (31 : ℝ)), ((0, 0), 28)].map Prod.snd).sum * 86400) := by
  have h1 : Doc.eemtAnnualUnweightedMean
      [(((31 * 86400 : ℝ), (0 : ℝ)), (31 : ℝ)), ((0, 0), 28)] = 1 / 2 := by
    rw [Doc.eemtAnnualUnweightedMean_real]; norm_num
  have h2 : eemtAnnual ([(((31 * 86400 : ℝ), (0 : ℝ)), (31 : ℝ)), ((0, 0), 28)].map Prod.fst) /
      (([(((31 * 86400 : ℝ), (0 : ℝ)), (31 : ℝ)), ((0, 0), 28)].map Prod.snd).sum * 86400) =
        31 / 59 := by
    rw [eemtAnnual_real]; norm_num
  exact ⟨h1, h2, by rw [h1, h2]; norm_num⟩

/-- X (scope of the divergence): when every period has the same length `d > 0`, the documented
unweighted mean equals the canonical day-weighted mean `eemtAnnual (E_i) / (Σ d_i · 86400)` (for
the empty list both sides are `0` over ℝ). -/
theorem eemtAnnualUnweightedMean_eq_of_const {ms : List ((ℝ × ℝ) × ℝ)} {d : ℝ} (hd : 0 < d)
    (h : ∀ m ∈ ms, m.2 = d) :
    Doc.eemtAnnualUnweightedMean ms =
      eemtAnnual (ms.map Prod.fst) / ((ms.map Prod.snd).sum * 86400) := by
  have hs : (ms.map Prod.snd).sum = ms.length * d := by
    rw [sum_map_congr (g := fun _ => d) h, sum_map_const]
  have hf : (ms.map fun m => (m.1.1 + m.1.2) / (m.2 * 86400)).sum =
      (ms.map fun m => m.1.1 + m.1.2).sum / (d * 86400) := by
    rw [sum_map_congr (g := fun m => (m.1.1 + m.1.2) / (d * 86400))
      (fun m hm => by rw [h m hm]), sum_map_div_right]
  have he : eemtAnnual (ms.map Prod.fst) = (ms.map fun m => m.1.1 + m.1.2).sum := by
    rw [eemtAnnual_real, List.map_map]; rfl
  have hd' := hd.ne'
  rw [Doc.eemtAnnualUnweightedMean_real, hs, hf, he]
  rcases Nat.eq_zero_or_pos ms.length with h0 | h0
  · simp [h0]
  · have hn : (ms.length : ℝ) ≠ 0 := by exact_mod_cast h0.ne'
    field_simp

end EEMT
