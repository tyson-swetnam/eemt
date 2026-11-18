-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTVerify.NppEemt.Common
/-!
# `npp_eemt.npp_topo`: topographic NPP with the 100 g m⁻² yr⁻¹ floor (SDR-013 A)

Kernel `EEMT.nppTopo z n = max(100, 0.39 z + 346 n - 187)`, `z` in m, `n` the northness of
SDR-012 A (`cos(compass aspect) · sin(slope)`, computed by the terrain family). VZJ 2015 Eq. 11.
The legacy copies (`EEMT.Legacy.nppTopoReemt`) have no floor.

The `E_BIO` statements use the canonical `EEMT.eBio` (period form, `/1000`, SDR-003 A).
-/
namespace EEMT
open NppEemt _root_.EEMT.Units

@[eemt_bridge] theorem nppTopo_real' (z n : ℝ) :
    nppTopo z n = fmax 100.0 (0.39 * z + 346.0 * n - 187.0) := rfl

@[eemt_bridge] theorem nppTopo_real (z n : ℝ) :
    nppTopo z n = max 100 (0.39 * z + 346 * n - 187) := by
  rw [nppTopo_real', fmax_real]; norm_num

@[eemt_bridge] theorem eBio_real' (x : ℝ) : eBio x = x / 1000.0 * 22000000.0 := rfl

@[eemt_bridge] theorem eBio_real (x : ℝ) : eBio x = x / 1000 * 22000000 := by
  rw [eBio_real']; norm_num

@[eemt_bridge] theorem Legacy.nppTopoReemt_real (z n : ℝ) :
    Legacy.nppTopoReemt z n = 0.39 * z + 346 * n - 187 := by
  show (0.39 : ℝ) * z + 346.0 * n - 187.0 = _; norm_num

/-- W (restated): no partial operation; the kernel is continuous in `(z, n)`. -/
theorem nppTopo_continuous : Continuous (fun p : ℝ × ℝ => nppTopo p.1 p.2) := by
  simp only [nppTopo_real]; fun_prop

/-- B: `nppTopo z n ≥ 100` everywhere; on `z ≥ 0`, `n ∈ [-1, 1]` it is at most
`max 100 (0.39 z + 159)`. -/
theorem nppTopo_bounds (z n : ℝ) :
    100 ≤ nppTopo z n ∧ (0 ≤ z → -1 ≤ n → n ≤ 1 → nppTopo z n ≤ max 100 (0.39 * z + 159)) := by
  refine ⟨by rw [nppTopo_real]; exact le_max_left _ _, fun _ _ hn1 => ?_⟩
  rw [nppTopo_real]
  exact max_le_max le_rfl (by linarith)

/-- M: monotone in `z` and in `n`; strictly increasing in each where the regression exceeds the
floor. -/
theorem nppTopo_mono (z n : ℝ) :
    Monotone (fun z' => nppTopo z' n) ∧ Monotone (fun n' => nppTopo z n') ∧
      StrictMonoOn (fun z' => nppTopo z' n) {z' | 100 < 0.39 * z' + 346 * n - 187} ∧
      StrictMonoOn (fun n' => nppTopo z n') {n' | 100 < 0.39 * z + 346 * n' - 187} := by
  refine ⟨fun a b hab => ?_, fun a b hab => ?_, fun a ha b hb hab => ?_, fun a ha b hb hab => ?_⟩
  · simp only [nppTopo_real]; exact max_le_max le_rfl (by linarith)
  · simp only [nppTopo_real]; exact max_le_max le_rfl (by linarith)
  · simp only [Set.mem_ofPred_eq] at ha hb
    simp only [nppTopo_real, max_eq_right ha.le, max_eq_right hb.le]; linarith
  · simp only [Set.mem_ofPred_eq] at ha hb
    simp only [nppTopo_real, max_eq_right ha.le, max_eq_right hb.le]; linarith

/-- L: the floor changes the value iff `0.39 z + 346 n < 287`; for `n = 0` iff
`z < 287 / 0.39`. -/
theorem nppTopo_floor_active (z n : ℝ) :
    (0.39 * z + 346 * n - 187 < nppTopo z n ↔ 0.39 * z + 346 * n < 287) ∧
      (0.39 * z - 187 < nppTopo z 0 ↔ z < 287 / 0.39) := by
  constructor
  · rw [nppTopo_real, lt_max_iff]
    constructor
    · rintro (h | h)
      · linarith
      · exact absurd h (lt_irrefl _)
    · intro h; left; linarith
  · rw [nppTopo_real, lt_max_iff, lt_div_iff₀ (by norm_num)]
    constructor
    · rintro (h | h)
      · linarith
      · linarith
    · intro h; left; linarith

/-- X (SDR-013): the legacy form equals the canonical one iff the regression is at least 100. -/
@[eemt_divergence] theorem nppTopoReemt_eq_iff (z n : ℝ) :
    Legacy.nppTopoReemt z n = nppTopo z n ↔ 100 ≤ 0.39 * z + 346 * n - 187 := by
  rw [Legacy.nppTopoReemt_real, nppTopo_real]
  constructor
  · intro h; rw [h]; exact le_max_left _ _
  · intro h; exact (max_eq_right h).symm

/-- X (SDR-013): witness of a negative legacy value inside the domain, `z = 400`, `n = -0.5`. -/
@[eemt_divergence] theorem nppTopoReemt_neg :
    Legacy.nppTopoReemt (400 : ℝ) (-0.5) = -204 ∧ nppTopo (400 : ℝ) (-0.5) = 100 := by
  rw [Legacy.nppTopoReemt_real, nppTopo_real]
  constructor <;> norm_num

/-- X (energy): with the floor, `E_BIO_topo ≥ 100 g m⁻² · 22 kJ g⁻¹ = 2.2 MJ m⁻²` for the year;
without it the same witness gives `-4.488 MJ m⁻²`. -/
@[eemt_divergence] theorem eBio_nppTopo_ge (z n : ℝ) :
    2200000 ≤ eBio (nppTopo z n) ∧ eBio (Legacy.nppTopoReemt (400 : ℝ) (-0.5)) = -4488000 := by
  constructor
  · rw [eBio_real]; have := (nppTopo_bounds z n).1; linarith
  · rw [nppTopoReemt_neg.1, eBio_real]; norm_num

/-- NPP_TOPO as a quantity: a dry-matter mass flux. -/
noncomputable def nppTopoQ (z n : ℝ) : Qty Dim.massFlux := Qty.of (nppTopo z n) gPerM2PerYr

/-- U: the regression returns g m⁻² yr⁻¹; in kg m⁻² yr⁻¹ that is `nppTopo z n / 1000`. -/
@[eemt_unit_bridge] theorem nppTopo_units (z n : ℝ) :
    (nppTopoQ z n).valIn gPerM2PerYr = nppTopo z n ∧
      (nppTopoQ z n).valIn kgPerM2PerYr = nppTopo z n / 1000 := by
  refine ⟨by simp [nppTopoQ], ?_⟩
  simp only [nppTopoQ, Qty.valIn, Qty.of_si, gPerM2PerYr, kgPerM2PerYr, Unit.div_factor,
    Unit.mul_factor, gram, kilogram, meter, year365]
  field_simp

end EEMT
