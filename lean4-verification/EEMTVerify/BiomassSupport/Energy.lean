-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTVerify.BiomassSupport.Common
/-!
# Landscape energy census: HHV mean, tree energy, sums, densities, rasterisation, georeferencing

Rows `biomass.hhv_mean`, `biomass.tree_energy`, `biomass.landscape_energy_sum`,
`biomass.energy_density`, `biomass.density_rasterisation`, `biomass.pixel_centre_georef` (tier 2;
SDR-059, SDR-060).

The numeric checks below are exact arithmetic on the published, rounded figures. They show that
the documented numbers are consistent with each other; they do not validate the census (SDR-060:
plateau duplicates and the area basis).
-/
namespace EEMT
open Set

namespace Biomass

/-! ## `biomass.hhv_mean` (kernel `EEMT.Support.listMean`) -/

/-- B: if every value lies in `[lo, hi]` then so does the mean of a non-empty list (so
`min ≤ mean ≤ max`). -/
theorem listMean_mem_Icc (xs : List ℝ) (hne : xs ≠ []) (lo hi : ℝ)
    (h : ∀ x ∈ xs, lo ≤ x ∧ x ≤ hi) : lo ≤ Support.listMean xs ∧ Support.listMean xs ≤ hi := by
  rw [Support.listMean_real]
  have hn : (0 : ℝ) < xs.length := by
    have := List.length_pos_of_ne_nil hne
    exact_mod_cast this
  have h1 := Support.mul_length_le_sum xs lo fun x hx => (h x hx).1
  have h2 := Support.sum_le_mul_length xs hi fun x hx => (h x hx).2
  constructor
  · rw [le_div_iff₀ hn]; linarith
  · rw [div_le_iff₀ hn]; linarith

/-- The nine HHV values of docs/energetics.md:92-102 (MJ kg⁻¹). -/
noncomputable def hhvDocsTable : List ℝ :=
  [20.02, 20.42, 20.89, 21.05, 19.95, 20.08, 20.17, 20.30, 19.38]

/-- B (instance): the docs-table mean lies in `[19.38, 21.05]`, its minimum and maximum. -/
theorem hhvDocsTable_bounds :
    19.38 ≤ Support.listMean hhvDocsTable ∧ Support.listMean hhvDocsTable ≤ 21.05 := by
  refine listMean_mem_Icc _ (by simp [hhvDocsTable]) _ _ ?_
  intro x hx
  simp only [hhvDocsTable, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with h | h | h | h | h | h | h | h | h <;> subst h <;> norm_num

/-- L: the docs-table mean is `182.26/9` and rounds to 20.25 at two decimals. -/
theorem hhvDocsTable_mean :
    Support.listMean hhvDocsTable = 182.26 / 9 ∧
      20.245 ≤ Support.listMean hhvDocsTable ∧ Support.listMean hhvDocsTable < 20.255 := by
  have e : Support.listMean hhvDocsTable = 182.26 / 9 := by
    rw [Support.listMean_real]; simp only [hhvDocsTable, List.sum_cons, List.sum_nil,
      List.length_cons, List.length_nil]; norm_num
  refine ⟨e, ?_, ?_⟩ <;> rw [e] <;> norm_num

/-- Mean of a list of quantities of one dimension, `(1/n) • Σ q_k` (`0` for the empty list). -/
noncomputable def qtyMean {d : Units.Dim} (qs : List (Units.Qty d)) : Units.Qty d :=
  (qs.length : ℝ)⁻¹ • qs.sum

/-- The SI value of a sum of numbers read in one unit is their sum times the unit's factor. -/
@[eemt_helper] theorem sum_map_of_si {d : Units.Dim} (xs : List ℝ) (u : Units.Unit d) :
    (xs.map fun x => Units.Qty.of x u).sum.si = xs.sum * u.factor := by
  induction xs with
  | nil => simp only [List.map_nil, List.sum_nil, zero_mul]; rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, Units.Qty.add_si, Units.Qty.of_si, ih]
    ring

/-- U: the kernel is the mean of quantities of dimension L² T⁻² (specific energy). For every
unit `u` of specific energy, `listMean` of the numbers read in `u` is the `Qty` mean read back in
`u` (a mean does not change units, and the `1/n` is checked: a sum would fail). In MJ kg⁻¹ the
same mean is `10⁶ ·` the kernel in J kg⁻¹, and `AGB [kg] ·` the mean is an energy whose number in
MJ is `AGB · listMean`. -/
@[eemt_unit_bridge] theorem hhv_units (xs : List ℝ) (agb : ℝ) :
    (∀ u : Units.Unit Units.Dim.specificEnergy,
        Support.listMean xs = (qtyMean (xs.map fun x => Units.Qty.of x u)).valIn u) ∧
      (qtyMean (xs.map fun x => Units.Qty.of x mjPerKg)).valIn Units.jPerKg =
        1000000 * Support.listMean xs ∧
      (Units.Qty.of agb Units.kilogram * qtyMean (xs.map fun x => Units.Qty.of x mjPerKg) :
        Units.Qty Units.Dim.energy).valIn Units.megajoule = agb * Support.listMean xs := by
  refine ⟨fun u => ?_, ?_, ?_⟩
  · have hu := u.pos.ne'
    simp only [Support.listMean_real, qtyMean, Units.Qty.valIn, Units.Qty.smul_si, sum_map_of_si,
      List.length_map]
    field_simp
  · simp only [Support.listMean_real, qtyMean, Units.Qty.valIn, Units.Qty.smul_si, sum_map_of_si,
      List.length_map, mjPerKg, Units.jPerKg, Units.megajoule, Units.kilogram, Units.joule,
      Units.Unit.div_factor]
    ring
  · simp only [Support.listMean_real, qtyMean, Units.Qty.valIn, Units.Qty.mul_si,
      Units.Qty.smul_si, Units.Qty.of_si, sum_map_of_si, List.length_map, mjPerKg,
      Units.megajoule, Units.kilogram, Units.Unit.div_factor]
    ring

/-- Conversion constants for MJ kg⁻¹ (no kernel): 1 MJ kg⁻¹ = 10⁶ J kg⁻¹, and kg × MJ kg⁻¹ is
an energy in MJ. -/
@[eemt_helper] theorem hhv_unit_constants (agb h : ℝ) :
    (Units.Qty.of h mjPerKg).valIn Units.jPerKg = 1000000 * h ∧
      (Units.Qty.of agb Units.kilogram * Units.Qty.of h mjPerKg : Units.Qty Units.Dim.energy).valIn
        Units.megajoule = agb * h := by
  constructor
  · simp only [mjPerKg, Units.jPerKg, Units.megajoule, Units.kilogram, Units.joule,
      Units.Qty.valIn, Units.Qty.of_si, Units.Unit.div_factor]
    ring
  · simp only [mjPerKg, Units.megajoule, Units.kilogram, Units.Qty.valIn, Units.Qty.mul_si,
      Units.Qty.of_si, Units.Unit.div_factor]
    ring

/-! ## `biomass.tree_energy` -/

/-- Bridge 1. -/
@[eemt_bridge] theorem treeEnergy_real' (agb hhv : ℝ) : treeEnergy agb hhv = agb * hhv := rfl

/-- Bridge 2 (no literals: the same statement). -/
@[eemt_bridge] theorem treeEnergy_real (agb hhv : ℝ) : treeEnergy agb hhv = agb * hhv :=
  treeEnergy_real' agb hhv

/-- B: `AGB ≥ 0` and `hhv > 0` imply `E ≥ 0`, and `E = 0 ↔ AGB = 0`. -/
theorem treeEnergy_bounds {agb hhv : ℝ} (ha : 0 ≤ agb) (hh : 0 < hhv) :
    0 ≤ treeEnergy agb hhv ∧ (treeEnergy agb hhv = 0 ↔ agb = 0) := by
  rw [treeEnergy_real]
  exact ⟨mul_nonneg ha hh.le, by constructor <;> intro h <;> simp_all [hh.ne']⟩

/-- M: strictly increasing in AGB for `hhv > 0`. -/
theorem treeEnergy_strictMono {hhv : ℝ} (hh : 0 < hhv) :
    StrictMono fun agb : ℝ => treeEnergy agb hhv := by
  intro a b hab
  simp only [treeEnergy_real]
  exact mul_lt_mul_of_pos_right hab hh

/-- U: a mass (M) times a specific energy (L² T⁻²) is an energy (M L² T⁻²); the kernel's number
is that energy in MJ, and `10⁶` times it in J. -/
@[eemt_unit_bridge] theorem treeEnergy_units (agb hhv : ℝ) :
    (Units.Qty.of agb Units.kilogram * Units.Qty.of hhv mjPerKg :
        Units.Qty Units.Dim.energy).valIn Units.megajoule = treeEnergy agb hhv ∧
      (Units.Qty.of agb Units.kilogram * Units.Qty.of hhv mjPerKg :
        Units.Qty Units.Dim.energy).valIn Units.joule = 1000000 * treeEnergy agb hhv := by
  constructor <;>
  · simp only [treeEnergy_real, mjPerKg, Units.megajoule, Units.kilogram, Units.joule,
      Units.Qty.valIn, Units.Qty.mul_si, Units.Qty.of_si, Units.Unit.div_factor]
    ring

/-! ## `biomass.landscape_energy_sum` (kernel `EEMT.Support.listSum`) -/

/-- B: all `E_i ≥ 0` imply `E_total ≥ 0` and `E_total ≥ E_j` for every `j`. -/
theorem landscapeSum_bounds (Es : List ℝ) (h : ∀ e ∈ Es, 0 ≤ e) :
    0 ≤ Support.listSum Es ∧ ∀ e ∈ Es, e ≤ Support.listSum Es := by
  rw [Support.listSum_real]
  exact ⟨List.sum_nonneg h, List.single_le_sum h⟩

/-- E (two definitions): the sum of per-tree energies equals the tree-energy kernel applied to
the summed biomass, `Σ (AGB_i · h) = (Σ AGB_i) · h`. -/
theorem landscapeSum_eq_treeEnergy_total (agbs : List ℝ) (h : ℝ) :
    Support.listSum (agbs.map fun a => treeEnergy a h) = treeEnergy (Support.listSum agbs) h := by
  simp [Support.listSum_real, treeEnergy_real, List.sum_map_mul_right]

/-- L: published-figure consistency: 28754 Mg at 20.25 MJ kg⁻¹ is 5.822685e8 MJ (rounds to the
published 5.82e8), and 5.82e8 MJ over 253476 trees is between 2296 and 2297 MJ per tree. -/
theorem landscapeSum_published :
    treeEnergy (28754000 : ℝ) 20.25 = 582268500 ∧
      2296 < (5.82e8 : ℝ) / 253476 ∧ (5.82e8 : ℝ) / 253476 < 2297 := by
  rw [treeEnergy_real]; norm_num

/-! ## `biomass.energy_density` -/

/-- Bridge 1. -/
@[eemt_bridge] theorem energyDensity_real' (E A : ℝ) : energyDensity E A = E / A := rfl

/-- Bridge 2 (no literals: the same statement). -/
@[eemt_bridge] theorem energyDensity_real (E A : ℝ) : energyDensity E A = E / A :=
  energyDensity_real' E A

/-- W: for `A ≠ 0` the division is a true division (`e · A = E`); at `A = 0` the ℝ kernel returns
0 while Float returns ±∞ or NaN, so `A = 0` is kept out of the vectors. -/
theorem energyDensity_wellDefined (E : ℝ) :
    (∀ A : ℝ, A ≠ 0 → energyDensity E A * A = E) ∧ energyDensity E 0 = 0 := by
  refine ⟨fun A hA => ?_, ?_⟩
  · rw [energyDensity_real]; field_simp
  · rw [energyDensity_real, div_zero]

/-- Conversion constants (no kernel): 1 km² = 100 ha = 10⁶ m² and 1 MJ = 10⁶ J, so a number in
J km⁻² is `/ 100` in J ha⁻¹ and `/ 10¹²` in MJ m⁻²; 2.24e14 J km⁻² = 2.24e12 J ha⁻¹ =
2.24e6 MJ ha⁻¹ = 224 MJ m⁻². -/
@[eemt_helper] theorem energyDensity_unit_constants (e : ℝ) :
    (Units.Qty.of e jPerKm2).valIn jPerHa = e / 100 ∧
      (Units.Qty.of e jPerKm2).valIn Units.mjPerM2 = e / 1000000000000 ∧
      (Units.Qty.of 2.24e14 jPerKm2).valIn jPerHa = 2.24e12 ∧
      (Units.Qty.of 2.24e14 jPerKm2).valIn mjPerHa = 2.24e6 ∧
      (Units.Qty.of 2.24e14 jPerKm2).valIn Units.mjPerM2 = 224 := by
  simp only [jPerKm2, jPerHa, mjPerHa, Units.mjPerM2, km2, hectare, Units.joule, Units.megajoule,
    Units.meter, Units.Qty.valIn, Units.Qty.of_si, Units.Unit.div_factor, Units.Unit.mul_factor]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- U: the kernel is the quotient of an energy by an area. For every unit `uE` of energy and `uA`
of area, `energyDensity E A` is `(E uE) / (A uA)` read in `uE / uA` (so with E in J and A in km² the
number is in J km⁻²). Read in other units, that density is the kernel `/ 100` in J ha⁻¹ and
`/ 10¹²` in MJ m⁻²; a kernel value of 2.24e14 (J, km²) is 2.24e12 J ha⁻¹ = 2.24e6 MJ ha⁻¹ =
224 MJ m⁻² (the documented chain, docs/energetics.md:171-172). -/
@[eemt_unit_bridge] theorem energyDensity_units (E A : ℝ) :
    (∀ (uE : Units.Unit Units.Dim.energy) (uA : Units.Unit Units.Dim.area),
        energyDensity E A = (Units.Qty.of E uE / Units.Qty.of A uA).valIn (uE / uA)) ∧
      (Units.Qty.of E Units.joule / Units.Qty.of A km2 : Units.Qty Units.Dim.energyPerArea).valIn
        jPerHa = energyDensity E A / 100 ∧
      (Units.Qty.of E Units.joule / Units.Qty.of A km2 : Units.Qty Units.Dim.energyPerArea).valIn
        Units.mjPerM2 = energyDensity E A / 1000000000000 ∧
      (energyDensity E A = 2.24e14 →
        (Units.Qty.of E Units.joule / Units.Qty.of A km2 :
            Units.Qty Units.Dim.energyPerArea).valIn jPerHa = 2.24e12 ∧
          (Units.Qty.of E Units.joule / Units.Qty.of A km2 :
            Units.Qty Units.Dim.energyPerArea).valIn mjPerHa = 2.24e6 ∧
          (Units.Qty.of E Units.joule / Units.Qty.of A km2 :
            Units.Qty Units.Dim.energyPerArea).valIn Units.mjPerM2 = 224) := by
  have key : ∀ (uE : Units.Unit Units.Dim.energy) (uA : Units.Unit Units.Dim.area),
      energyDensity E A = (Units.Qty.of E uE / Units.Qty.of A uA).valIn (uE / uA) := by
    intro uE uA
    have h1 := uE.pos.ne'
    have h2 := uA.pos.ne'
    simp only [energyDensity_real, Units.Qty.valIn, Units.Qty.div_si, Units.Qty.of_si,
      Units.Unit.div_factor]
    rcases eq_or_ne A 0 with rfl | hA
    · simp
    · field_simp
  have hq : (Units.Qty.of E Units.joule / Units.Qty.of A km2 : Units.Qty Units.Dim.energyPerArea) =
      Units.Qty.of (energyDensity E A) jPerKm2 := by
    rw [key Units.joule km2]; exact (Units.Qty.of_valIn _ _).symm
  have c := energyDensity_unit_constants (energyDensity E A)
  refine ⟨key, ?_, ?_, fun he => ?_⟩
  · rw [hq]; exact c.1
  · rw [hq]; exact c.2.1
  · rw [hq, he]; exact (energyDensity_unit_constants 2.24e14).2.2

/-- M: for `E ≥ 0`, antitone in `A` on `(0, ∞)`; for `A > 0`, strictly increasing in `E`. -/
theorem energyDensity_mono :
    (∀ E : ℝ, 0 ≤ E → AntitoneOn (energyDensity E) (Ioi 0)) ∧
      ∀ A : ℝ, 0 < A → StrictMono fun E : ℝ => energyDensity E A := by
  refine ⟨fun E hE a ha b _ hab => ?_, fun A hA a b hab => ?_⟩
  · simp only [energyDensity_real]
    exact div_le_div_of_nonneg_left hE ha hab
  · simp only [energyDensity_real]
    exact div_lt_div_of_pos_right hab hA

/-- L: docs arithmetic only: 5.82e14 J over 2.6 km² lies in (2.238e14, 2.239e14) J km⁻² (the
documented 2.24e14). This does not validate the area. -/
theorem energyDensity_docs :
    2.238e14 < energyDensity (5.82e14 : ℝ) 2.6 ∧ energyDensity (5.82e14 : ℝ) 2.6 < 2.239e14 := by
  rw [energyDensity_real]; norm_num

/-- L: with the area tied to the census extent. The detection interior of the 0.5 m CHM is
`(8680 − 8) (5920 − 8) · 0.25 m² = 12.817216 km²`; the published total 5.822634e14 J over it lies
in (4.542e13, 4.543e13) J km⁻², and the documented 2.24e14 is between 4.93 and 4.94 times larger.
Over the NHDPlus catchment (8.1228e13 J on 1.78844 km²) the density rounds to 4.542e13 J km⁻² as
well (it lies in (4.5415e13, 4.5425e13)). -/
theorem energyDensity_census_extent :
    ((8680 - 8) * (5920 - 8) * 0.25 / 1000000 : ℝ) = 12.817216 ∧
      4.542e13 < energyDensity (5.822634e14 : ℝ) 12.817216 ∧
      energyDensity (5.822634e14 : ℝ) 12.817216 < 4.543e13 ∧
      4.93 < (2.24e14 : ℝ) / energyDensity 5.822634e14 12.817216 ∧
      (2.24e14 : ℝ) / energyDensity 5.822634e14 12.817216 < 4.94 ∧
      4.5415e13 < energyDensity (8.1228e13 : ℝ) 1.78844 ∧
      energyDensity (8.1228e13 : ℝ) 1.78844 < 4.5425e13 := by
  simp only [energyDensity_real]; norm_num

/-! ## `biomass.density_rasterisation` -/

/-- Bridge 1. -/
@[eemt_bridge] theorem cellEnergyDensityHa_real' (sumE cellArea : ℝ) :
    cellEnergyDensityHa sumE cellArea = sumE / (cellArea / 10000.0) := rfl

/-- Bridge 2. -/
@[eemt_bridge] theorem cellEnergyDensityHa_real (sumE cellArea : ℝ) :
    cellEnergyDensityHa sumE cellArea = sumE / (cellArea / 10000) := by
  rw [cellEnergyDensityHa_real']; norm_num

/-- E: mass conservation. If every tree lies in exactly one cell of the grid (`cell i ∈ cells`),
the cell densities times the cell areas in ha sum to the census total:
`Σ_g e_ha(g) · |g|/10⁴ = Σ_i E_i`. -/
theorem cellEnergyDensityHa_conservation {ι γ : Type} [DecidableEq γ] (trees : Finset ι)
    (cells : Finset γ) (cell : ι → γ) (hcell : ∀ i ∈ trees, cell i ∈ cells) (E : ι → ℝ)
    {A : ℝ} (hA : A ≠ 0) :
    ∑ g ∈ cells, cellEnergyDensityHa (∑ i ∈ trees with cell i = g, E i) A * (A / 10000) =
      ∑ i ∈ trees, E i := by
  have hA' : A / 10000 ≠ 0 := div_ne_zero hA (by norm_num)
  simp only [cellEnergyDensityHa_real, div_mul_cancel₀ _ hA']
  exact Finset.sum_fiberwise_of_maps_to hcell E

/-- Conversion constants (no kernel): 1 MJ ha⁻¹ = 100 J m⁻², and a density of `x` MJ ha⁻¹ on a
100 m² cell holds `x/100` MJ. -/
@[eemt_helper] theorem cellEnergyDensityHa_unit_constants (x : ℝ) :
    (Units.Qty.of x mjPerHa).valIn Units.jPerM2 = 100 * x ∧
      (Units.Qty.of x mjPerHa * Units.Qty.of 100 m2 : Units.Qty Units.Dim.energy).valIn
        Units.megajoule = x / 100 := by
  constructor
  · simp only [mjPerHa, Units.jPerM2, hectare, Units.megajoule, Units.joule, Units.meter,
      Units.Qty.valIn, Units.Qty.of_si, Units.Unit.div_factor, Units.Unit.mul_factor]
    ring
  · simp only [mjPerHa, m2, hectare, Units.megajoule, Units.Qty.valIn, Units.Qty.mul_si,
      Units.Qty.of_si, Units.Unit.div_factor]
    ring

/-- U: with the cell's summed energy in MJ and its area in m², the kernel is the quotient
`(sumE MJ) / (A m²)` read in MJ ha⁻¹ (this needs the `/ 10⁴`: 1 ha = 10⁴ m²). Its value read in
J m⁻² is `100 ·` the kernel, and for `A ≠ 0` the kernel's density in MJ ha⁻¹ times the cell area in
m² is the cell's energy `sumE` in MJ (on a 100 m² cell, `x` MJ ha⁻¹ holds `x/100` MJ). -/
@[eemt_unit_bridge] theorem cellEnergyDensityHa_units (sumE A : ℝ) :
    cellEnergyDensityHa sumE A =
        (Units.Qty.of sumE Units.megajoule / Units.Qty.of A m2 :
          Units.Qty Units.Dim.energyPerArea).valIn mjPerHa ∧
      (Units.Qty.of (cellEnergyDensityHa sumE A) mjPerHa).valIn Units.jPerM2 =
        100 * cellEnergyDensityHa sumE A ∧
      (A ≠ 0 → (Units.Qty.of (cellEnergyDensityHa sumE A) mjPerHa * Units.Qty.of A m2 :
        Units.Qty Units.Dim.energy).valIn Units.megajoule = sumE) := by
  refine ⟨?_, (cellEnergyDensityHa_unit_constants _).1, fun hA => ?_⟩
  · simp only [cellEnergyDensityHa_real, mjPerHa, m2, hectare, Units.megajoule, Units.Qty.valIn,
      Units.Qty.div_si, Units.Qty.of_si, Units.Unit.div_factor]
    rcases eq_or_ne A 0 with rfl | hA
    · simp
    · field_simp
  · simp only [cellEnergyDensityHa_real, mjPerHa, m2, hectare, Units.megajoule, Units.Qty.valIn,
      Units.Qty.mul_si, Units.Qty.of_si, Units.Unit.div_factor]
    field_simp

/-! ## `biomass.pixel_centre_georef` -/

/-- Bridge 1. -/
@[eemt_bridge] theorem pixelCentre_real' (origin size idx : ℝ) :
    pixelCentre origin size idx = origin + (idx + 0.5) * size := rfl

/-- Bridge 2. -/
@[eemt_bridge] theorem pixelCentre_real (origin size idx : ℝ) :
    pixelCentre origin size idx = origin + (idx + 1 / 2) * size := by
  rw [pixelCentre_real']; norm_num

/-- L: inverse. `(x − c)/a − ½` is the integer `col` at the centre of pixel `col` and, conversely,
equals an integer `n` only at the centre of pixel `n`; and `⌊(x − c)/a⌋ = col` for every `x` in
the pixel `[c + col·a, c + (col + 1)·a)` (`a > 0`). -/
theorem pixelCentre_inverse {c a : ℝ} (ha : 0 < a) :
    (∀ col : ℤ, (pixelCentre c a col - c) / a - 1 / 2 = col) ∧
      (∀ (x : ℝ) (n : ℤ), (x - c) / a - 1 / 2 = n → x = pixelCentre c a n) ∧
      ∀ (col : ℤ) (x : ℝ), c + col * a ≤ x → x < c + (col + 1) * a →
        Int.floor ((x - c) / a) = col := by
  refine ⟨fun col => ?_, fun x n h => ?_, fun col x h1 h2 => ?_⟩
  · rw [pixelCentre_real]; field_simp; ring
  · rw [pixelCentre_real]
    have : (x - c) / a = n + 1 / 2 := by linarith
    field_simp at this
    linarith
  · rw [Int.floor_eq_iff, le_div_iff₀ ha, div_lt_iff₀ ha]
    constructor <;> linarith

end Biomass
end EEMT
