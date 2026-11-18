-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import EEMTVerify.TerrainHorizon.Aspect
/-!
# Horizon: `horizon.height`, `horizon.curvature_drop`, `horizon.shadow_line_of_sight`,
`horizon.shadow_test`, `horizon.max_search_length`

Kernels `EEMT.Horizon.horizonTan` / `horizonAngle` (fold over samples `(L_k, z_k)`),
`curvatureDropExact` / `curvatureDropApprox`, `shadowLOS`, `isShadowed`, `maxSearchLength`
(EEMTKernel.TerrainHorizon), canonical forms of SDR-037 A and SDR-021 A. The rsun forms (no
curvature, non-strict shadow inequality) and the docs form (no floor) are `EEMT.Legacy.Horizon.*`;
r.horizon's sequential update is `EEMT.Horizon.Grass.horizonTanSeq`.

Float/ℝ: every sample distance must be positive (`x / 0`); the exact curvature drop cancels for
small `L` (absolute, not relative, tolerance in the vectors).
-/
namespace EEMT.Horizon
open Real EEMT.Terrain

/-! ## Running maxima over ℝ -/

@[eemt_helper] theorem maxStep_eq_max (t r : ℝ) : maxStep t r = max t r := by
  show (if t < r then r else t) = max t r
  split_ifs with h
  · exact (max_eq_right h.le).symm
  · exact (max_eq_left (not_lt.mp h)).symm

section Fold
variable {β : Type}

@[eemt_helper] theorem foldl_max_ge_init (f : β → ℝ) (xs : List β) (t : ℝ) :
    t ≤ xs.foldl (fun m s => max m (f s)) t := by
  induction xs generalizing t with
  | nil => exact le_rfl
  | cons x xs ih => exact (le_max_left t (f x)).trans (ih _)

@[eemt_helper] theorem foldl_max_ge_mem (f : β → ℝ) {xs : List β} (t : ℝ) {s : β} (hs : s ∈ xs) :
    f s ≤ xs.foldl (fun m s => max m (f s)) t := by
  induction xs generalizing t with
  | nil => cases hs
  | cons x xs ih =>
    rcases List.mem_cons.mp hs with rfl | h
    · exact (le_max_right t (f s)).trans (foldl_max_ge_init f xs _)
    · exact ih _ h

@[eemt_helper] theorem foldl_max_le (f : β → ℝ) {xs : List β} {t M : ℝ} (ht : t ≤ M)
    (hM : ∀ s ∈ xs, f s ≤ M) : xs.foldl (fun m s => max m (f s)) t ≤ M := by
  induction xs generalizing t with
  | nil => exact ht
  | cons x xs ih =>
    exact ih (max_le ht (hM x List.mem_cons_self)) (fun s hs => hM s (List.mem_cons_of_mem _ hs))

@[eemt_helper] theorem foldl_max_cases (f : β → ℝ) (xs : List β) (t : ℝ) :
    xs.foldl (fun m s => max m (f s)) t = t ∨
      ∃ s ∈ xs, xs.foldl (fun m s => max m (f s)) t = f s := by
  induction xs generalizing t with
  | nil => exact Or.inl rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rcases ih (max t (f x)) with h | ⟨s, hs, h⟩
    · rw [h]
      rcases max_choice t (f x) with h' | h'
      · exact Or.inl h'
      · exact Or.inr ⟨x, List.mem_cons_self, h'⟩
    · exact Or.inr ⟨s, List.mem_cons_of_mem _ hs, h⟩

@[eemt_helper] theorem foldl_max_mono {f g : β → ℝ} {xs : List β} {t t' : ℝ} (ht : t ≤ t')
    (hfg : ∀ s ∈ xs, f s ≤ g s) :
    xs.foldl (fun m s => max m (f s)) t ≤ xs.foldl (fun m s => max m (g s)) t' := by
  induction xs generalizing t t' with
  | nil => exact ht
  | cons x xs ih =>
    exact ih (max_le_max ht (hfg x List.mem_cons_self))
      (fun s hs => hfg s (List.mem_cons_of_mem _ hs))

@[eemt_helper] theorem foldl_max_max_init (f : β → ℝ) (xs : List β) (a b : ℝ) :
    xs.foldl (fun m s => max m (f s)) (max a b) = max a (xs.foldl (fun m s => max m (f s)) b) := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih => simp only [List.foldl_cons]; rw [max_assoc, ih]

@[eemt_helper] theorem foldl_max_comp_mono {φ : ℝ → ℝ} (hφ : Monotone φ) (g : β → ℝ)
    (ys : List β) (t : ℝ) :
    ys.foldl (fun m s => max m (φ (g s))) (φ t) = φ (ys.foldl (fun m s => max m (g s)) t) := by
  induction ys generalizing t with
  | nil => rfl
  | cons x ys ih => simp only [List.foldl_cons]; rw [← hφ.map_max, ih]

end Fold

/-- `atan2(y, x) = arctan(y / x)` for `x > 0`. -/
@[eemt_helper] theorem atan2R_of_pos {x : ℝ} (hx : 0 < x) (y : ℝ) :
    atan2R y x = Real.arctan (y / x) := by
  rw [atan2R_def]
  have hz : (⟨x, y⟩ : ℂ) ≠ 0 := cpx_ne_zero (by nlinarith [mul_self_nonneg y])
  have hb := abs_lt.mp ((Complex.abs_arg_lt_pi_div_two_iff (z := ⟨x, y⟩)).mpr (Or.inl hx))
  have hn : 0 < ‖(⟨x, y⟩ : ℂ)‖ := norm_pos_iff.mpr hz
  have htan : Real.tan (Complex.arg ⟨x, y⟩) = y / x := by
    rw [Real.tan_eq_sin_div_cos, Complex.sin_arg, Complex.cos_arg hz]
    show (y / ‖(⟨x, y⟩ : ℂ)‖) / (x / ‖(⟨x, y⟩ : ℂ)‖) = y / x
    field_simp
  rw [← htan, Real.arctan_tan hb.1 hb.2]

/-! ## Bridges -/

@[eemt_bridge] theorem sampleTan_real (κ : ℝ → ℝ) (z0 L z : ℝ) :
    sampleTan κ z0 L z = (z - z0 - κ L) / L := rfl

@[eemt_bridge] theorem horizonTanWith_real (κ : ℝ → ℝ) (z0 : ℝ) (xs : List (ℝ × ℝ)) :
    horizonTanWith κ z0 xs = xs.foldl (fun m s => max m (sampleTan κ z0 s.1 s.2)) 0 := by
  show xs.foldl (fun t s => maxStep t (sampleTan κ z0 s.1 s.2)) (0.0 : ℝ) = _
  simp only [maxStep_eq_max]
  norm_num

@[eemt_bridge] theorem curvatureDropApprox_real' (L : ℝ) :
    curvatureDropApprox L = L * L / (2.0 * 6371000.0) := rfl

@[eemt_bridge] theorem curvatureDropApprox_real (L : ℝ) :
    curvatureDropApprox L = L * L / (2 * 6371000) := by
  rw [curvatureDropApprox_real']; norm_num

@[eemt_bridge] theorem curvatureDropExact_real' (L : ℝ) :
    curvatureDropExact L = 6371000.0 * (1.0 - Real.cos (L / 6371000.0)) := rfl

@[eemt_bridge] theorem curvatureDropExact_real (L : ℝ) :
    curvatureDropExact L = 6371000 * (1 - Real.cos (L / 6371000)) := by
  rw [curvatureDropExact_real']; norm_num

@[eemt_bridge] theorem horizonTan_real' (z0 : ℝ) (xs : List (ℝ × ℝ)) :
    horizonTan z0 xs = horizonTanWith curvatureDropApprox z0 xs := rfl

@[eemt_bridge] theorem horizonTan_real (z0 : ℝ) (xs : List (ℝ × ℝ)) :
    horizonTan z0 xs =
      xs.foldl (fun m s => max m ((s.2 - z0 - s.1 * s.1 / (2 * 6371000)) / s.1)) 0 := by
  rw [horizonTan_real', horizonTanWith_real]
  simp only [sampleTan_real, curvatureDropApprox_real]

@[eemt_bridge] theorem horizonAngle_real (z0 : ℝ) (xs : List (ℝ × ℝ)) :
    horizonAngle z0 xs = Real.arctan (horizonTan z0 xs) := rfl

/-! ## `horizon.height` -/

/-- W: with every `L_k > 0` each sample tangent is a true division,
`sampleTan · L_k = z_k - z₀ - κ(L_k)`, and the kernel's value is either 0 (the floor; in
particular for an empty ray) or one of these exact sample tangents. -/
theorem horizon_wellDefined (κ : ℝ → ℝ) (z0 : ℝ) (xs : List (ℝ × ℝ))
    (hL : ∀ s ∈ xs, 0 < s.1) :
    (∀ s ∈ xs, sampleTan κ z0 s.1 s.2 * s.1 = s.2 - z0 - κ s.1) ∧
      (horizonTanWith κ z0 xs = 0 ∨
        ∃ s ∈ xs, horizonTanWith κ z0 xs * s.1 = s.2 - z0 - κ s.1) := by
  have hmul : ∀ s ∈ xs, sampleTan κ z0 s.1 s.2 * s.1 = s.2 - z0 - κ s.1 := by
    intro s hs
    have := (hL s hs).ne'
    rw [sampleTan_real]; field_simp
  refine ⟨hmul, ?_⟩
  rw [horizonTanWith_real]
  rcases foldl_max_cases (fun s : ℝ × ℝ => sampleTan κ z0 s.1 s.2) xs 0 with he | ⟨s, hs, he⟩
  · exact Or.inl he
  · exact Or.inr ⟨s, hs, by rw [he]; exact hmul s hs⟩

theorem horizonTanWith_nonneg (κ : ℝ → ℝ) (z0 : ℝ) (xs : List (ℝ × ℝ)) :
    0 ≤ horizonTanWith κ z0 xs := by
  rw [horizonTanWith_real]; exact foldl_max_ge_init _ _ _

/-- B: `tan H ≥ 0` and `0 ≤ H < π/2`. -/
theorem horizonAngle_bounds (z0 : ℝ) (xs : List (ℝ × ℝ)) :
    0 ≤ horizonTan z0 xs ∧ 0 ≤ horizonAngle z0 xs ∧ horizonAngle z0 xs < π / 2 := by
  have h0 := horizonTanWith_nonneg curvatureDropApprox z0 xs
  exact ⟨h0, Real.arctan_nonneg.mpr h0, Real.arctan_lt_pi_div_two _⟩

/-- M: `tan H` is non-decreasing in each `z_k` (same distances, all positive) ... -/
theorem horizonTanWith_mono_z (κ : ℝ → ℝ) (z0 : ℝ) {xs ys : List (ℝ × ℝ)}
    (h : List.Forall₂ (fun a b : ℝ × ℝ => a.1 = b.1 ∧ 0 < a.1 ∧ a.2 ≤ b.2) xs ys) :
    horizonTanWith κ z0 xs ≤ horizonTanWith κ z0 ys := by
  rw [horizonTanWith_real, horizonTanWith_real]
  suffices H : ∀ t t' : ℝ, t ≤ t' →
      xs.foldl (fun m s => max m (sampleTan κ z0 s.1 s.2)) t ≤
        ys.foldl (fun m s => max m (sampleTan κ z0 s.1 s.2)) t' from H 0 0 le_rfl
  induction h with
  | nil => intro t t' htt; exact htt
  | cons hab _ ih =>
    intro t t' htt
    simp only [List.foldl_cons]
    apply ih
    apply max_le_max htt
    obtain ⟨h1, h2, h3⟩ := hab
    rw [sampleTan_real, sampleTan_real, ← h1]
    exact div_le_div_of_nonneg_right (by linarith) h2.le

/-- M: ... and non-increasing in `z₀`. -/
theorem horizonTanWith_anti_z0 (κ : ℝ → ℝ) {z0 z0' : ℝ} (hz : z0 ≤ z0') (xs : List (ℝ × ℝ))
    (hL : ∀ s ∈ xs, 0 < s.1) :
    horizonTanWith κ z0' xs ≤ horizonTanWith κ z0 xs := by
  rw [horizonTanWith_real, horizonTanWith_real]
  exact foldl_max_mono le_rfl (fun s hs => by
    rw [sampleTan_real, sampleTan_real]
    exact div_le_div_of_nonneg_right (by linarith) (hL s hs).le)

/-- M: for the canonical `H`: raising samples or lowering the pixel cannot lower `H`. -/
theorem horizonAngle_mono {z0 z0' : ℝ} (hz : z0' ≤ z0) {xs ys : List (ℝ × ℝ)}
    (h : List.Forall₂ (fun a b : ℝ × ℝ => a.1 = b.1 ∧ 0 < a.1 ∧ a.2 ≤ b.2) xs ys)
    (hL : ∀ s ∈ ys, 0 < s.1) :
    horizonAngle z0 xs ≤ horizonAngle z0' ys := by
  apply Real.arctan_strictMono.monotone
  exact (horizonTanWith_mono_z _ z0 h).trans (horizonTanWith_anti_z0 _ hz ys hL)

/-- M: appending samples to the ray cannot lower `H`. -/
theorem horizonTanWith_append (κ : ℝ → ℝ) (z0 : ℝ) (xs ys : List (ℝ × ℝ)) :
    horizonTanWith κ z0 xs ≤ horizonTanWith κ z0 (xs ++ ys) ∧
      horizonAngle z0 xs ≤ horizonAngle z0 (xs ++ ys) := by
  have h (κ' : ℝ → ℝ) : horizonTanWith κ' z0 xs ≤ horizonTanWith κ' z0 (xs ++ ys) := by
    rw [horizonTanWith_real, horizonTanWith_real, List.foldl_append]
    exact foldl_max_ge_init _ _ _
  exact ⟨h κ, Real.arctan_strictMono.monotone (h curvatureDropApprox)⟩

/-- L: if every sample is at or below `z₀ + κ(L_k)` then `H = 0`. -/
theorem horizonTanWith_eq_zero (κ : ℝ → ℝ) (z0 : ℝ) (xs : List (ℝ × ℝ))
    (hL : ∀ s ∈ xs, 0 < s.1) (hz : ∀ s ∈ xs, s.2 ≤ z0 + κ s.1) :
    horizonTanWith κ z0 xs = 0 ∧ Real.arctan (horizonTanWith κ z0 xs) = 0 := by
  have h0 : horizonTanWith κ z0 xs = 0 := by
    apply le_antisymm _ (horizonTanWith_nonneg κ z0 xs)
    rw [horizonTanWith_real]
    exact foldl_max_le _ le_rfl (fun s hs => by
      rw [sampleTan_real]
      exact div_nonpos_iff.mpr (Or.inr ⟨by linarith [hz s hs], (hL s hs).le⟩))
  exact ⟨h0, by rw [h0, Real.arctan_zero]⟩

/-- L: invariant under adding a constant to `z₀` and every `z_k`. -/
theorem horizonTanWith_add_const (κ : ℝ → ℝ) (z0 c : ℝ) (xs : List (ℝ × ℝ)) :
    horizonTanWith κ (z0 + c) (xs.map (fun s => (s.1, s.2 + c))) = horizonTanWith κ z0 xs := by
  rw [horizonTanWith_real, horizonTanWith_real, List.foldl_map]
  have e : ∀ s : ℝ × ℝ,
      sampleTan κ (z0 + c) (s.1, s.2 + c).1 (s.1, s.2 + c).2 = sampleTan κ z0 s.1 s.2 := by
    intro s; simp only [sampleTan_real]; ring
  simp only [e]

/-- L (SDR-037 A): a sample at or below `z₀ + κ(L)` (with `L > 0`) never raises the horizon:
inserting it anywhere in the ray leaves `tan H` unchanged. -/
theorem horizonTanWith_low_sample (κ : ℝ → ℝ) (z0 : ℝ) (xs ys : List (ℝ × ℝ)) {u : ℝ × ℝ}
    (hu : 0 < u.1) (hz : u.2 ≤ z0 + κ u.1) :
    horizonTanWith κ z0 (xs ++ u :: ys) = horizonTanWith κ z0 (xs ++ ys) := by
  rw [horizonTanWith_real, horizonTanWith_real, List.foldl_append, List.foldl_append,
    List.foldl_cons]
  congr 1
  apply max_eq_left
  have h1 : sampleTan κ z0 u.1 u.2 ≤ 0 := by
    rw [sampleTan_real]; exact div_nonpos_iff.mpr (Or.inr ⟨by linarith, hu.le⟩)
  exact h1.trans (foldl_max_ge_init _ _ _)

/-- L (SDR-037 A, "undefined remote cells never obstruct"): a remote sample carrying r.horizon's
null value `UNDEFZ = -9999` (main.c:670-673) leaves the canonical `tan H` unchanged, wherever it
sits in the ray, for every pixel with `z₀ ≥ -9999` (the whole domain `z₀ ≥ -500`). -/
theorem horizonTan_undef_remote {z0 : ℝ} (hz0 : -9999 ≤ z0) (xs ys : List (ℝ × ℝ)) {L : ℝ}
    (hL : 0 < L) : horizonTan z0 (xs ++ (L, -9999) :: ys) = horizonTan z0 (xs ++ ys) := by
  rw [horizonTan_real', horizonTan_real']
  apply horizonTanWith_low_sample _ _ _ _ hL
  show (-9999 : ℝ) ≤ z0 + curvatureDropApprox L
  rw [curvatureDropApprox_real]
  have : 0 ≤ L * L / (2 * 6371000) := by positivity
  linarith

/-- `atan2(z - z₀, L) = atan(sampleTan 0 z₀ L z)` along a ray of positive distances. -/
@[eemt_helper] theorem foldl_atan2_eq (z0 : ℝ) {xs : List (ℝ × ℝ)} (hL : ∀ s ∈ xs, 0 < s.1)
    (t : ℝ) :
    xs.foldl (fun m s => max m (atan2R (s.2 - z0) s.1)) t =
      xs.foldl (fun m s => max m (Real.arctan (sampleTan (fun _ => 0) z0 s.1 s.2))) t := by
  induction xs generalizing t with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [atan2R_of_pos (hL x List.mem_cons_self), sampleTan_real, sub_zero]
    exact ih (fun s hs => hL s (List.mem_cons_of_mem _ hs)) _

/-- E: with no curvature term, the rsun form `max(0, max_k atan2(z_k - z₀, L_k))` equals the
documented / r.horizon tangent form `atan(max(0, max_k (z_k - z₀)/L_k))`. -/
theorem heightRsun_eq (z0 : ℝ) (xs : List (ℝ × ℝ)) (hL : ∀ s ∈ xs, 0 < s.1) :
    Legacy.Horizon.heightRsun z0 xs = Real.arctan (horizonTanWith (fun _ => 0) z0 xs) := by
  rw [horizonTanWith_real]
  show xs.foldl (fun m s => maxStep m (atan2R (s.2 - z0) s.1)) (0.0 : ℝ) = _
  simp only [maxStep_eq_max]
  rw [show (0.0 : ℝ) = Real.arctan 0 by rw [Real.arctan_zero]; norm_num, foldl_atan2_eq z0 hL,
    foldl_max_comp_mono Real.arctan_strictMono.monotone]

/-- E: r.horizon's sequential update (`if z₀ + κ_k + L_k T < z_k then T := (z_k - z₀ - κ_k)/L_k`,
from `T = 0`) computes the running maximum: it equals the kernel's fold. -/
theorem horizonTanSeq_eq (κ : ℝ → ℝ) (z0 : ℝ) (xs : List (ℝ × ℝ)) (hL : ∀ s ∈ xs, 0 < s.1) :
    Grass.horizonTanSeq κ z0 xs = horizonTanWith κ z0 xs := by
  rw [horizonTanWith_real]
  show xs.foldl (Grass.horizonStep κ z0) (0.0 : ℝ) = _
  rw [show (0.0 : ℝ) = 0 by norm_num]
  generalize (0 : ℝ) = t
  induction xs generalizing t with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    have hx := hL x List.mem_cons_self
    have hstep : Grass.horizonStep κ z0 t x = max t (sampleTan κ z0 x.1 x.2) := by
      show (if z0 + κ x.1 + x.1 * t < x.2 then (x.2 - z0 - κ x.1) / x.1 else t) = _
      have hiff : z0 + κ x.1 + x.1 * t < x.2 ↔ t < (x.2 - z0 - κ x.1) / x.1 := by
        rw [lt_div_iff₀ hx]; constructor <;> intro h <;> linarith
      rw [sampleTan_real]
      split_ifs with h
      · exact (max_eq_right (hiff.mp h).le).symm
      · exact (max_eq_left (not_lt.mp (fun h' => h (hiff.mpr h')))).symm
    rw [hstep]
    exact ih (fun s hs => hL s (List.mem_cons_of_mem _ hs)) _

/-- Dropping samples whose tangent is `≤ 0` does not change a running maximum started at `t ≥ 0`. -/
@[eemt_helper] theorem foldl_max_filter_low (κ : ℝ → ℝ) (z0 : ℝ) (p : ℝ × ℝ → Bool)
    (xs : List (ℝ × ℝ)) (hlow : ∀ s ∈ xs, p s = false → sampleTan κ z0 s.1 s.2 ≤ 0) {t : ℝ}
    (ht : 0 ≤ t) :
    xs.foldl (fun m s => max m (sampleTan κ z0 s.1 s.2)) t =
      (xs.filter p).foldl (fun m s => max m (sampleTan κ z0 s.1 s.2)) t := by
  induction xs generalizing t with
  | nil => rfl
  | cons x xs ih =>
    have hrest : ∀ s ∈ xs, p s = false → sampleTan κ z0 s.1 s.2 ≤ 0 :=
      fun s hs => hlow s (List.mem_cons_of_mem _ hs)
    by_cases hp : p x = true
    · rw [List.filter_cons_of_pos hp, List.foldl_cons, List.foldl_cons]
      exact ih hrest (le_trans ht (le_max_left _ _))
    · have hpf : p x = false := by simpa using hp
      rw [List.filter_cons_of_neg hp, List.foldl_cons,
        max_eq_left ((hlow x List.mem_cons_self hpf).trans ht)]
      exact ih hrest ht

/-- E (SDR-037 A, both nodata clauses): r.horizon raster mode on elevations with nulls stored as
`UNDEFZ = -9999` (`Grass.horizonTanRaster`) is the canonical rule. An undefined origin gives `0`;
for a defined origin (`z₀ > -9999`) it is the kernel `horizonTan` over the defined samples only,
i.e. undefined remote cells are skipped. The kernel itself sees only defined cells: writing `0` at
an undefined origin and dropping undefined samples is the caller's contract. -/
theorem horizonTanRaster_eq (z0 : ℝ) (xs : List (ℝ × ℝ)) (hL : ∀ s ∈ xs, 0 < s.1) :
    (z0 = -9999 → Grass.horizonTanRaster curvatureDropApprox z0 xs = 0) ∧
      (-9999 < z0 → Grass.horizonTanRaster curvatureDropApprox z0 xs =
        horizonTan z0 (xs.filter (fun s => decide (s.2 ≠ -9999)))) := by
  have hseq : Grass.horizonTanSeq curvatureDropApprox z0 xs = horizonTan z0 xs := by
    rw [horizonTanSeq_eq _ _ _ hL]; rfl
  have hm : (-9999.0 : ℝ) = -9999 := by norm_num
  constructor
  · intro h
    show (if z0 ≤ (-9999.0 : ℝ) then (if (-9999.0 : ℝ) ≤ z0 then (0.0 : ℝ) else _) else _) = 0
    rw [hm, ite_eq_left h.le, ite_eq_left h.ge]; norm_num
  · intro h
    show (if z0 ≤ (-9999.0 : ℝ) then (if (-9999.0 : ℝ) ≤ z0 then (0.0 : ℝ) else _) else _) = _
    rw [hm, ite_eq_right (not_le.mpr h), hseq]
    simp only [horizonTan_real', horizonTanWith_real]
    apply foldl_max_filter_low _ _ _ _ _ le_rfl
    intro s hs hp
    have hs2 : s.2 = -9999 := by simpa using hp
    rw [sampleTan_real, curvatureDropApprox_real, hs2]
    apply div_nonpos_iff.mpr (Or.inr ⟨?_, (hL s hs).le⟩)
    have : 0 ≤ s.1 * s.1 / (2 * 6371000) := div_nonneg (mul_self_nonneg _) (by norm_num)
    linarith

/-- E: r.horizon's early exit is sound: once `z₀ + κ(L_k) + L_k T ≥ z_max` with `T ≥ 0`, no later
sample (farther, with no smaller curvature drop, below `z_max`) changes the running maximum. -/
theorem horizon_early_exit (κ : ℝ → ℝ) {z0 zmax T Lk : ℝ} (rest : List (ℝ × ℝ)) (hT : 0 ≤ T)
    (hLk : 0 < Lk) (hstop : zmax ≤ z0 + κ Lk + Lk * T)
    (hrest : ∀ s ∈ rest, Lk ≤ s.1 ∧ κ Lk ≤ κ s.1 ∧ s.2 ≤ zmax) :
    rest.foldl (fun m s => max m (sampleTan κ z0 s.1 s.2)) T = T := by
  apply le_antisymm _ (foldl_max_ge_init _ _ _)
  apply foldl_max_le _ le_rfl
  intro s hs
  obtain ⟨h1, h2, h3⟩ := hrest s hs
  have hL : 0 < s.1 := by linarith
  rw [sampleTan_real, div_le_iff₀ hL]
  nlinarith

/-- X (SDR-037, divergence of the flat-Earth rsun form): with all `0 < L_k ≤ L_K`,
`0 ≤ tan H[κ = 0] - tan H[κ = L²/(2R)] ≤ L_K / (2R)`. -/
@[eemt_divergence] theorem horizonTan_curvature_effect (z0 : ℝ) {LK : ℝ} (hLK : 0 ≤ LK)
    (xs : List (ℝ × ℝ)) (hL : ∀ s ∈ xs, 0 < s.1 ∧ s.1 ≤ LK) :
    0 ≤ horizonTanWith (fun _ => 0) z0 xs - horizonTan z0 xs ∧
      horizonTanWith (fun _ => 0) z0 xs - horizonTan z0 xs ≤ LK / (2 * 6371000) := by
  have hdiff : ∀ s ∈ xs, sampleTan (fun _ => 0) z0 s.1 s.2 =
      sampleTan curvatureDropApprox z0 s.1 s.2 + s.1 / (2 * 6371000) := by
    intro s hs
    have := (hL s hs).1.ne'
    rw [sampleTan_real, sampleTan_real, curvatureDropApprox_real]
    field_simp; ring
  rw [horizonTan_real']
  constructor
  · rw [sub_nonneg, horizonTanWith_real, horizonTanWith_real]
    exact foldl_max_mono le_rfl (fun s hs => by
      rw [hdiff s hs]; have := (hL s hs).1; linarith [div_pos this (by norm_num : (0 : ℝ) < 2 * 6371000)])
  · rw [sub_le_iff_le_add, add_comm]
    have hA := horizonTanWith_nonneg curvatureDropApprox z0 xs
    rw [horizonTanWith_real] at hA ⊢
    rw [horizonTanWith_real]
    apply foldl_max_le _ (by positivity)
    intro s hs
    rw [hdiff s hs]
    have h1 := foldl_max_ge_mem (fun s : ℝ × ℝ => sampleTan curvatureDropApprox z0 s.1 s.2) 0 hs
    have h2 : s.1 / (2 * 6371000) ≤ LK / (2 * 6371000) :=
      div_le_div_of_nonneg_right (hL s hs).2 (by norm_num)
    linarith

/-- X (SDR-036, docs errors and horizon wording): the docs form `max_k atan((z_k - z₀)/L_k)`
(docs/algorithms/solar-radiation.md:107; no floor, no curvature) equals the
implemented `atan(max(0, max_k (z_k - z₀)/L_k))` iff some sample is at or above the pixel; it
differs exactly when every sample is below (docs negative, implemented 0). -/
@[eemt_divergence] theorem horizonDocs_eq_iff (z0 : ℝ) (s0 : ℝ × ℝ) (rest : List (ℝ × ℝ))
    (hL : ∀ s ∈ s0 :: rest, 0 < s.1) :
    Legacy.Horizon.horizonAngleDocs z0 (s0 :: rest) =
        Real.arctan (horizonTanWith (fun _ => 0) z0 (s0 :: rest)) ↔
      ∃ s ∈ s0 :: rest, z0 ≤ s.2 := by
  set f : ℝ × ℝ → ℝ := fun s => sampleTan (fun _ => 0) z0 s.1 s.2 with hf
  have hdocs : Legacy.Horizon.horizonAngleDocs z0 (s0 :: rest) =
      Real.arctan (rest.foldl (fun m s => max m (f s)) (f s0)) := by
    show rest.foldl (fun m x => maxStep m (Real.arctan ((x.2 - z0) / x.1)))
      (Real.arctan ((s0.2 - z0) / s0.1)) = _
    simp only [maxStep_eq_max]
    have e : ∀ s : ℝ × ℝ, Real.arctan ((s.2 - z0) / s.1) = Real.arctan (f s) := by
      intro s; simp only [hf, sampleTan_real, sub_zero]
    simp only [e]
    exact foldl_max_comp_mono Real.arctan_strictMono.monotone f rest (f s0)
  have hcan : horizonTanWith (fun _ => 0) z0 (s0 :: rest) =
      max 0 (rest.foldl (fun m s => max m (f s)) (f s0)) := by
    rw [horizonTanWith_real, List.foldl_cons, foldl_max_max_init]
  rw [hdocs, hcan]
  set D := rest.foldl (fun m s => max m (f s)) (f s0) with hD
  have hpos : ∀ s ∈ s0 :: rest, (0 ≤ f s ↔ z0 ≤ s.2) := by
    intro s hs
    simp only [hf, sampleTan_real, sub_zero]
    rw [div_nonneg_iff]
    constructor
    · rintro (⟨h, -⟩ | ⟨-, h⟩)
      · linarith
      · linarith [hL s hs]
    · intro h; left; exact ⟨by linarith, (hL s hs).le⟩
  constructor
  · intro h
    have hD0 : 0 ≤ D := by
      have := Real.arctan_injective h
      rw [this]; exact le_max_left _ _
    rcases foldl_max_cases f rest (f s0) with he | ⟨s, hs, he⟩
    · rw [hD, he] at hD0
      exact ⟨s0, List.mem_cons_self, (hpos s0 List.mem_cons_self).mp hD0⟩
    · rw [hD, he] at hD0
      exact ⟨s, List.mem_cons_of_mem _ hs, (hpos s (List.mem_cons_of_mem _ hs)).mp hD0⟩
  · rintro ⟨s, hs, hz⟩
    have h0 : 0 ≤ f s := (hpos s hs).mpr hz
    have hle : f s ≤ D := by
      rcases List.mem_cons.mp hs with rfl | hs'
      · exact foldl_max_ge_init f rest _
      · exact foldl_max_ge_mem f _ hs'
    rw [max_eq_right (h0.trans hle)]

/-! ## `horizon.curvature_drop` -/

/-- `cos x ≤ 1 - x²/2 + x⁴/24` for every real `x` (from `sin y ≥ y - y³/6`, Mathlib
`Real.sin_ge_sub_cube`, and `cos x = 1 - 2 sin²(x/2)`). -/
@[eemt_helper] theorem cos_le_quartic (x : ℝ) : Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  wlog hx : 0 ≤ x generalizing x
  · have := this (-x) (by linarith)
    rw [Real.cos_neg] at this
    nlinarith [this]
  rcases le_or_gt x 4 with h4 | h4
  · have hy : 0 ≤ x / 2 := by linarith
    have hs := Real.sin_ge_sub_cube hy
    have hu : 0 ≤ x / 2 - (x / 2) ^ 3 / 6 := by
      have h6 : 0 ≤ 6 - (x / 2) ^ 2 := by nlinarith
      rw [show x / 2 - (x / 2) ^ 3 / 6 = x / 2 * (6 - (x / 2) ^ 2) / 6 by ring]
      exact div_nonneg (mul_nonneg hy h6) (by norm_num)
    have hss : (x / 2 - (x / 2) ^ 3 / 6) ^ 2 ≤ Real.sin (x / 2) ^ 2 := by
      exact pow_le_pow_left₀ hu hs 2
    have hc : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
      have := Real.cos_sq_add_sin_sq (x / 2)
      have h2 : Real.cos x = Real.cos (x / 2) ^ 2 - Real.sin (x / 2) ^ 2 := by
        rw [← Real.cos_two_mul', show 2 * (x / 2) = x by ring]
      linarith
    rw [hc]
    nlinarith [sq_nonneg (x ^ 3), sq_nonneg x]
  · have h12 : 12 ≤ x ^ 2 := by nlinarith
    have : 1 ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by nlinarith
    linarith [Real.cos_le_one x]

/-- W: `R > 0` is a literal, so the approximate form is a true division for every real `L`,
`κ_approx(L) · 2R = L²`. (The exact form `R (1 - cos(L/R))` divides only by the literal `R`.) -/
theorem curvatureDrop_total (L : ℝ) :
    curvatureDropApprox L * (2 * 6371000) = L * L := by
  rw [curvatureDropApprox_real]; field_simp

/-- B: `0 ≤ κ_exact(L) ≤ κ_approx(L)` for every real `L`. -/
theorem curvatureDrop_bounds (L : ℝ) :
    0 ≤ curvatureDropExact L ∧ curvatureDropExact L ≤ curvatureDropApprox L := by
  rw [curvatureDropExact_real, curvatureDropApprox_real]
  constructor
  · have := Real.cos_le_one (L / 6371000); nlinarith
  · have := Real.one_sub_sq_div_two_le_cos (x := L / 6371000)
    have e : L * L / (2 * 6371000) = 6371000 * ((L / 6371000) ^ 2 / 2) := by ring
    rw [e]; nlinarith

/-- X (SDR-037, r.horizon approximation vs r.sun exact form): `κ_approx - κ_exact ≤ L⁴/(24 R³)`;
at `L = 50 km` this is below 1.1 mm. -/
@[eemt_divergence] theorem curvatureDrop_approx_sub_exact (L : ℝ) :
    curvatureDropApprox L - curvatureDropExact L ≤ L ^ 4 / (24 * 6371000 ^ 3) ∧
      (50000 : ℝ) ^ 4 / (24 * 6371000 ^ 3) < 0.0011 := by
  refine ⟨?_, by norm_num⟩
  rw [curvatureDropExact_real, curvatureDropApprox_real]
  have := cos_le_quartic (L / 6371000)
  have e : L ^ 4 / (24 * 6371000 ^ 3) = 6371000 * ((L / 6371000) ^ 4 / 24) := by ring
  have e2 : L * L / (2 * 6371000) = 6371000 * ((L / 6371000) ^ 2 / 2) := by ring
  rw [e, e2]; nlinarith

/-- M: `κ_approx` is strictly increasing on `L ≥ 0`; `κ_exact` is non-decreasing on `[0, πR]`. -/
theorem curvatureDrop_mono :
    StrictMonoOn (curvatureDropApprox : ℝ → ℝ) (Set.Ici 0) ∧
      MonotoneOn (curvatureDropExact : ℝ → ℝ) (Set.Icc 0 (π * 6371000)) := by
  constructor
  · intro a ha b hb hab
    rw [curvatureDropApprox_real, curvatureDropApprox_real]
    have ha' : (0 : ℝ) ≤ a := ha
    apply div_lt_div_of_pos_right _ (by norm_num)
    nlinarith
  · intro a ha b hb hab
    rw [curvatureDropExact_real, curvatureDropExact_real]
    have hpi := Real.pi_pos
    have hca : Real.cos (b / 6371000) ≤ Real.cos (a / 6371000) := by
      apply Real.strictAntiOn_cos.antitoneOn
      · exact ⟨by have := ha.1; positivity, by
          rw [div_le_iff₀ (by norm_num)]; linarith [ha.2]⟩
      · exact ⟨by have := hb.1; positivity, by
          rw [div_le_iff₀ (by norm_num)]; linarith [hb.2]⟩
      · exact div_le_div_of_nonneg_right hab (by norm_num)
    nlinarith

/-- L: `κ(0) = 0` for both forms. -/
theorem curvatureDrop_zero : curvatureDropApprox (0 : ℝ) = 0 ∧ curvatureDropExact (0 : ℝ) = 0 := by
  rw [curvatureDropApprox_real, curvatureDropExact_real]; simp

/-- The approximate curvature drop as a quantity: `L² / (2R)` with `R = 6 371 000 m`. -/
noncomputable def curvatureDropQ (L : Units.Qty Units.Dim.length) : Units.Qty Units.Dim.length :=
  Units.Qty.cast ((L * L) / ((2 : ℝ) • Units.Qty.of 6371000 Units.meter))

/-- U: `L² / L = L`: the drop is a length; the kernel takes and returns metres, so a distance read
in unit `u` gives `curvatureDropApprox (L · u)` metres. -/
@[eemt_unit_bridge] theorem curvatureDrop_units (u : Units.Unit Units.Dim.length) (L : ℝ) :
    (curvatureDropQ (.of L u)).si = curvatureDropApprox (L * u.factor) ∧
      (curvatureDropQ (.of L Units.meter)).valIn Units.meter = curvatureDropApprox L := by
  constructor
  · simp only [curvatureDropQ, Units.Qty.cast, Units.Qty.div_si, Units.Qty.mul_si,
      Units.Qty.smul_si, Units.Qty.of_si, Units.meter, curvatureDropApprox_real]
    ring
  · simp only [curvatureDropQ, Units.Qty.cast, Units.Qty.valIn, Units.Qty.div_si,
      Units.Qty.mul_si, Units.Qty.smul_si, Units.Qty.of_si, Units.meter, curvatureDropApprox_real]
    ring

/-! ## `horizon.shadow_line_of_sight` -/

@[eemt_bridge] theorem shadowLOSWith_real' (κ : ℝ → ℝ) (z0 h : ℝ) (xs : List (ℝ × ℝ)) :
    shadowLOSWith κ z0 h xs = xs.foldl (losStep κ z0 (Real.tan h)) 0.0 := rfl

@[eemt_bridge] theorem shadowLOS_real' (z0 h : ℝ) (xs : List (ℝ × ℝ)) :
    shadowLOS z0 h xs = xs.foldl (losStep curvatureDropExact z0 (Real.tan h)) 0.0 := rfl

@[eemt_bridge] theorem shadowLOS_real (z0 h : ℝ) (xs : List (ℝ × ℝ)) :
    shadowLOS z0 h xs =
      xs.foldl (fun s x => if z0 + 6371000 * (1 - Real.cos (x.1 / 6371000)) + x.1 * Real.tan h < x.2
        then 1 else s) 0 := by
  show xs.foldl (fun s x => losStep curvatureDropExact z0 (Real.tan h) s x) (0.0 : ℝ) = _
  simp only [losStep, curvatureDropExact_real]
  norm_num

/-- The fold stays where it is when no sample blocks the sun. -/
@[eemt_helper] theorem foldl_losStep_of_none (κ : ℝ → ℝ) (z0 t : ℝ) {xs : List (ℝ × ℝ)}
    (h : ∀ x ∈ xs, ¬ z0 + κ x.1 + x.1 * t < x.2) (s : ℝ) :
    xs.foldl (losStep κ z0 t) s = s := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons]
    have hx := h x List.mem_cons_self
    have hstep : losStep κ z0 t s x = s := by
      show (if z0 + κ x.1 + x.1 * t < x.2 then (1.0 : ℝ) else s) = s
      rw [ite_eq_right hx]
    rw [hstep]
    exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) s

/-- The fold is 1 once some sample blocks the sun. -/
@[eemt_helper] theorem foldl_losStep_of_some (κ : ℝ → ℝ) (z0 t : ℝ) {xs : List (ℝ × ℝ)}
    (h : ∃ x ∈ xs, z0 + κ x.1 + x.1 * t < x.2) (s : ℝ) :
    xs.foldl (losStep κ z0 t) s = 1 := by
  induction xs generalizing s with
  | nil => obtain ⟨x, hx, -⟩ := h; cases hx
  | cons x xs ih =>
    rw [List.foldl_cons]
    by_cases hr : ∃ y ∈ xs, z0 + κ y.1 + y.1 * t < y.2
    · exact ih hr _
    · push Not at hr
      obtain ⟨y, hy, hc⟩ := h
      rcases List.mem_cons.mp hy with rfl | hy'
      · have hstep : losStep κ z0 t s y = 1 := by
          show (if z0 + κ y.1 + y.1 * t < y.2 then (1.0 : ℝ) else s) = 1
          rw [ite_eq_left hc]; norm_num
        rw [hstep]
        exact foldl_losStep_of_none κ z0 t (fun x hx => not_lt.mpr (hr x hx)) 1
      · exact absurd hc (not_lt.mpr (hr y hy'))

/-- A sample blocks the sun iff `tan h` is below its elevation tangent. -/
@[eemt_helper] theorem los_cond_iff (κ : ℝ → ℝ) (z0 t : ℝ) {x : ℝ × ℝ} (hx : 0 < x.1) :
    z0 + κ x.1 + x.1 * t < x.2 ↔ t < sampleTan κ z0 x.1 x.2 := by
  rw [sampleTan_real, lt_div_iff₀ hx]; constructor <;> intro h <;> linarith

/-- X: the line-of-sight test and the horizon formulation agree (same curvature drop `κ` on both
sides): for `0 < h < π/2` and positive distances, shadow ⟺ `tan h < tan H` ⟺ `h < H`. -/
theorem shadowLOSWith_iff (κ : ℝ → ℝ) (z0 : ℝ) {h : ℝ} (h0 : 0 < h) (h1 : h < π / 2)
    (xs : List (ℝ × ℝ)) (hL : ∀ s ∈ xs, 0 < s.1) :
    (shadowLOSWith κ z0 h xs = 1 ↔ Real.tan h < horizonTanWith κ z0 xs) ∧
      (Real.tan h < horizonTanWith κ z0 xs ↔ h < Real.arctan (horizonTanWith κ z0 xs)) := by
  have ht : 0 < Real.tan h := Real.tan_pos_of_pos_of_lt_pi_div_two h0 h1
  refine ⟨?_, ?_⟩
  · rw [shadowLOSWith_real', horizonTanWith_real]
    constructor
    · intro hs
      by_contra hcon
      have hnone : ∀ x ∈ xs, ¬ z0 + κ x.1 + x.1 * Real.tan h < x.2 := by
        intro x hx hc
        apply hcon
        exact ((los_cond_iff κ z0 _ (hL x hx)).mp hc).trans_le
          (foldl_max_ge_mem (fun s : ℝ × ℝ => sampleTan κ z0 s.1 s.2) 0 hx)
      rw [foldl_losStep_of_none κ z0 _ hnone] at hs
      norm_num at hs
    · intro hlt
      apply foldl_losStep_of_some
      rcases foldl_max_cases (fun s : ℝ × ℝ => sampleTan κ z0 s.1 s.2) xs 0 with he | ⟨x, hx, he⟩
      · rw [he] at hlt; linarith
      · rw [he] at hlt
        exact ⟨x, hx, (los_cond_iff κ z0 _ (hL x hx)).mpr hlt⟩
  · rw [← Real.arctan_lt_arctan_iff, Real.arctan_tan (by linarith) h1]

/-- M: if the pixel is shadowed at altitude `h`, it is shadowed at every lower altitude
`0 < h' ≤ h`. -/
theorem shadowLOSWith_mono (κ : ℝ → ℝ) (z0 : ℝ) {h h' : ℝ} (h0 : 0 < h') (hh : h' ≤ h)
    (h1 : h < π / 2) (xs : List (ℝ × ℝ)) (hL : ∀ s ∈ xs, 0 < s.1)
    (hs : shadowLOSWith κ z0 h xs = 1) : shadowLOSWith κ z0 h' xs = 1 := by
  have hA := (shadowLOSWith_iff κ z0 (by linarith) h1 xs hL).1
  have hB := (shadowLOSWith_iff κ z0 h0 (by linarith) xs hL).1
  apply hB.mpr
  have := hA.mp hs
  have htan : Real.tan h' ≤ Real.tan h :=
    Real.strictMonoOn_tan.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, h1⟩ hh
  linarith

/-- E: the `z_max` early exit is sound: once `z₀ + κ(L_k) + L_k tan h > z_max` with `tan h ≥ 0`,
no later sample (farther, no smaller drop, below `z_max`) can satisfy the shadow inequality, so
the rest of the march leaves the result unchanged. -/
theorem shadowLOS_early_exit (κ : ℝ → ℝ) {z0 zmax t Lk : ℝ} (rest : List (ℝ × ℝ)) (ht : 0 ≤ t)
    (hstop : zmax < z0 + κ Lk + Lk * t)
    (hrest : ∀ s ∈ rest, Lk ≤ s.1 ∧ κ Lk ≤ κ s.1 ∧ s.2 ≤ zmax) (s : ℝ) :
    rest.foldl (losStep κ z0 t) s = s := by
  apply foldl_losStep_of_none
  intro x hx hc
  obtain ⟨h1, h2, h3⟩ := hrest x hx
  nlinarith

/-- L: on terrain with `z_k ≤ z₀` the pixel is never shadowed for `0 < h < π/2`. -/
theorem shadowLOS_below (z0 : ℝ) {h : ℝ} (h0 : 0 < h) (h1 : h < π / 2) (xs : List (ℝ × ℝ))
    (hL : ∀ s ∈ xs, 0 < s.1) (hz : ∀ s ∈ xs, s.2 ≤ z0) : shadowLOS z0 h xs = 0 := by
  have ht : 0 < Real.tan h := Real.tan_pos_of_pos_of_lt_pi_div_two h0 h1
  rw [shadowLOS_real', foldl_losStep_of_none]
  · norm_num
  · intro x hx hc
    have := (curvatureDrop_bounds x.1).1
    have := mul_pos (hL x hx) ht
    linarith [hz x hx]

/-! ### r.sun's march on rasters with undefined cells (`UNDEFZ = -9999`) -/

/-- The line-of-sight fold started at 1 stays at 1. -/
@[eemt_helper] theorem foldl_losStep_one (κ : ℝ → ℝ) (z0 t : ℝ) (xs : List (ℝ × ℝ)) :
    xs.foldl (losStep κ z0 t) 1 = 1 := by
  by_cases h : ∃ x ∈ xs, z0 + κ x.1 + x.1 * t < x.2
  · exact foldl_losStep_of_some κ z0 t h 1
  · push Not at h
    exact foldl_losStep_of_none κ z0 t (fun x hx => not_lt.mpr (h x hx)) 1

/-- Over a prefix of defined samples r.sun's march is the kernel's fold, started from the march
over the rest. -/
@[eemt_helper] theorem rSunShadowMarch_append (κ : ℝ → ℝ) (z0 t : ℝ) (xs rest : List (ℝ × ℝ))
    (hdef : ∀ s ∈ xs, s.2 ≠ -9999) :
    Grass.rSunShadowMarch κ z0 t (xs ++ rest) =
      xs.foldl (losStep κ z0 t) (Grass.rSunShadowMarch κ z0 t rest) := by
  have hm : (-9999.0 : ℝ) = -9999 := by norm_num
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx : x.2 ≠ -9999 := hdef x List.mem_cons_self
    rw [List.cons_append, List.foldl_cons]
    by_cases hb : z0 + κ x.1 + x.1 * t < x.2
    · have h1 : Grass.rSunShadowMarch κ z0 t (x :: (xs ++ rest)) = 1 := by
        rw [Grass.rSunShadowMarch, ite_eq_left hb]; norm_num
      have h2 : losStep κ z0 t (Grass.rSunShadowMarch κ z0 t rest) x = 1 := by
        show (if z0 + κ x.1 + x.1 * t < x.2 then (1.0 : ℝ) else _) = 1
        rw [ite_eq_left hb]; norm_num
      rw [h1, h2, foldl_losStep_one]
    · have h1 : Grass.rSunShadowMarch κ z0 t (x :: (xs ++ rest)) =
          Grass.rSunShadowMarch κ z0 t (xs ++ rest) := by
        rw [Grass.rSunShadowMarch, ite_eq_right hb, hm]
        split_ifs with h3 h4
        · exact absurd (le_antisymm h3 h4) hx
        · rfl
        · rfl
      have h2 : losStep κ z0 t (Grass.rSunShadowMarch κ z0 t rest) x =
          Grass.rSunShadowMarch κ z0 t rest := by
        show (if z0 + κ x.1 + x.1 * t < x.2 then (1.0 : ℝ) else _) = _
        rw [ite_eq_right hb]
      rw [h1, h2]
      exact ih (fun s hs => hdef s (List.mem_cons_of_mem _ hs))

/-- X (r.sun vs kernel, defined cells): on a ray with no undefined sample r.sun's march
(`Grass.rSunShadowLOS`, rsunlib.c:269-311 with the loop at :379-387) is the kernel `shadowLOS`. -/
theorem rSunShadowLOS_eq (z0 h : ℝ) (xs : List (ℝ × ℝ)) (hdef : ∀ s ∈ xs, s.2 ≠ -9999) :
    Grass.rSunShadowLOS curvatureDropExact z0 h xs = shadowLOS z0 h xs := by
  rw [shadowLOS_real']
  show Grass.rSunShadowMarch curvatureDropExact z0 (Real.tan h) xs = _
  have := rSunShadowMarch_append curvatureDropExact z0 (Real.tan h) xs [] hdef
  rw [List.append_nil] at this
  rw [this]; rfl

/-- X (r.sun stops at the first undefined cell, rsunlib.c:276-277): with the sun at or above the
horizontal (`tan h ≥ 0`) and a defined pixel (`z₀ ≥ -9999`), r.sun's result on
`xs ++ (L, -9999) :: ys` is the kernel's result on `xs` alone: every sample after the first
undefined one is ignored and the march ends lit unless `xs` already blocks the sun. -/
theorem rSunShadowLOS_stop {z0 h : ℝ} (hz0 : -9999 ≤ z0) (ht : 0 ≤ Real.tan h)
    (xs ys : List (ℝ × ℝ)) (hdef : ∀ s ∈ xs, s.2 ≠ -9999) {L : ℝ} (hL : 0 ≤ L) :
    Grass.rSunShadowLOS curvatureDropExact z0 h (xs ++ (L, -9999) :: ys) = shadowLOS z0 h xs := by
  rw [shadowLOS_real']
  show Grass.rSunShadowMarch curvatureDropExact z0 (Real.tan h) _ = _
  rw [rSunShadowMarch_append _ _ _ _ _ hdef]
  congr 1
  have hk := (curvatureDrop_bounds L).1
  have hLt : 0 ≤ L * Real.tan h := mul_nonneg hL ht
  have hm : (-9999.0 : ℝ) = -9999 := by norm_num
  have hnb : ¬ z0 + curvatureDropExact L + L * Real.tan h < (L, (-9999 : ℝ)).2 := by
    show ¬ _ < (-9999 : ℝ); linarith
  rw [Grass.rSunShadowMarch, ite_eq_right hnb, hm, ite_eq_left le_rfl, ite_eq_left le_rfl]

/-- X (witness): an undefined cell at 10 m in front of a 100 m wall at 20 m, sun at
`0 < h ≤ π/4`: r.sun reports lit, the kernel (for which the undefined cell never obstructs)
reports shadow. -/
theorem rSunShadowLOS_undef_witness {h : ℝ} (h0 : 0 < h) (h1 : h ≤ π / 4) :
    Grass.rSunShadowLOS curvatureDropExact 0 h [((10 : ℝ), (-9999 : ℝ)), (20, 100)] = 0 ∧
      shadowLOS 0 h [((10 : ℝ), (-9999 : ℝ)), (20, 100)] = 1 := by
  have hpi := Real.pi_pos
  have ht0 : 0 ≤ Real.tan h := (Real.tan_pos_of_pos_of_lt_pi_div_two h0 (by linarith)).le
  have ht1 : Real.tan h ≤ 1 := by
    rw [← Real.tan_pi_div_four]
    exact Real.strictMonoOn_tan.monotoneOn ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ h1
  constructor
  · have := rSunShadowLOS_stop (z0 := 0) (h := h) (by norm_num) ht0 [] [(20, 100)]
      (by simp) (L := 10) (by norm_num)
    rw [List.nil_append] at this
    rw [this, shadowLOS_real']; norm_num
  · rw [shadowLOS_real']
    apply foldl_losStep_of_some
    refine ⟨(20, 100), by simp, ?_⟩
    have hk := (curvatureDrop_bounds 20).2
    rw [curvatureDropApprox_real] at hk
    show 0 + curvatureDropExact 20 + 20 * Real.tan h < 100
    nlinarith

/-! ## `horizon.shadow_test` -/

@[eemt_bridge] theorem isShadowed_real' (H h : ℝ) :
    isShadowed H h = if h < H then 1.0 else 0.0 := rfl

@[eemt_bridge] theorem isShadowed_real (H h : ℝ) : isShadowed H h = if h < H then 1 else 0 := by
  rw [isShadowed_real']; norm_num

/-- M: antitone in `h_sun`, monotone in `H`. -/
theorem isShadowed_mono (H h : ℝ) :
    Antitone (fun h' : ℝ => isShadowed H h') ∧ Monotone (fun H' : ℝ => isShadowed H' h) := by
  constructor
  · intro a b hab
    simp only [isShadowed_real]
    by_cases hb : b < H
    · simp [hb, lt_of_le_of_lt hab hb]
    · simp only [hb, ↓reduceIte]; split_ifs <;> norm_num
  · intro a b hab
    simp only [isShadowed_real]
    by_cases ha : h < a
    · simp [ha, lt_of_lt_of_le ha hab]
    · simp only [ha, ↓reduceIte]; split_ifs <;> norm_num

/-- L: `H = 0` and `h > 0` is never shadow. -/
theorem isShadowed_flat {h : ℝ} (hh : 0 < h) : isShadowed 0 h = 0 := by
  rw [isShadowed_real, ite_eq_right (by linarith)]

/-- X (SDR-021, divergence): rsun's predicate `h ≤ H` and GRASS's `H > h` agree iff `H ≠ h`. -/
@[eemt_divergence] theorem isShadowedRsun_eq_iff (H h : ℝ) :
    Legacy.Horizon.isShadowedRsun H h = isShadowed H h ↔ H ≠ h := by
  rw [isShadowed_real]
  show (if h ≤ H then (1.0 : ℝ) else 0.0) = _ ↔ _
  constructor
  · intro he hHh
    subst hHh
    rw [ite_eq_left le_rfl, ite_eq_right (lt_irrefl _)] at he
    norm_num at he
  · intro hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [ite_eq_right (not_le.mpr hlt), ite_eq_right (not_lt.mpr hlt.le)]; norm_num
    · rw [ite_eq_left hgt.le, ite_eq_left hgt]; norm_num

/-! ## `horizon.max_search_length` (tier 2) -/

@[eemt_bridge] theorem maxSearchLength_real' (z0 zmax maxdist : ℝ) :
    maxSearchLength z0 zmax maxdist =
      if (zmax - z0) / 0.008727 < maxdist then (zmax - z0) / 0.008727 else maxdist := rfl

@[eemt_bridge] theorem maxSearchLength_real (z0 zmax maxdist : ℝ) :
    maxSearchLength z0 zmax maxdist = min ((zmax - z0) / 0.008727) maxdist := by
  rw [maxSearchLength_real']
  split_ifs with h
  · exact (min_eq_left h.le).symm
  · exact (min_eq_right (not_lt.mp h)).symm

/-- W: `tan 0.5° = 0.008727 > 0`; `z_max ≥ z₀` and `maxdistance ≥ 0` give `L_max ≥ 0`. -/
theorem maxSearchLength_nonneg {z0 zmax maxdist : ℝ} (hz : z0 ≤ zmax) (hm : 0 ≤ maxdist) :
    0 ≤ maxSearchLength z0 zmax maxdist := by
  rw [maxSearchLength_real]
  exact le_min (div_nonneg (by linarith) (by norm_num)) hm

/-- Helper for `maxSearchLength_sound`: a sample with `L > (z_max - z₀)/t` and `z ≤ z_max` has
`(z - z₀)/L < t`, `t = tan 0.5° = 0.008727`. -/
@[eemt_helper] theorem maxSearchLength_sound_aux {z0 zmax L z : ℝ} (hz : z0 ≤ zmax)
    (hL : (zmax - z0) / 0.008727 < L)
    (hzz : z ≤ zmax) : (z - z0) / L < 0.008727 := by
  have ht : (0 : ℝ) < 0.008727 := by norm_num
  have hL0 : 0 < L := lt_of_le_of_lt (div_nonneg (by linarith) ht.le) hL
  rw [div_lt_iff₀ hL0]
  rw [div_lt_iff₀ ht] at hL
  linarith

/-- B: soundness of the cut-off through the kernel. When the slope limit binds
(`(z_max - z₀)/t ≤ maxdistance`, so `maxSearchLength = (z_max - z₀)/t`), a sample beyond
`maxSearchLength` with `z ≤ z_max` has `(z - z₀)/L < t`, `t = tan 0.5° = 0.008727`. -/
theorem maxSearchLength_sound {z0 zmax maxdist L z : ℝ} (hz : z0 ≤ zmax)
    (hbind : (zmax - z0) / 0.008727 ≤ maxdist) (hL : maxSearchLength z0 zmax maxdist < L)
    (hzz : z ≤ zmax) : (z - z0) / L < 0.008727 := by
  rw [maxSearchLength_real, min_eq_left hbind] at hL
  exact maxSearchLength_sound_aux hz hL hzz

/-- B: consequence of the cut-off for `tan H`. When the search length is the slope limit
(`(z_max - z₀)/t ≤ maxdistance`) and every dropped sample `ys` lies beyond `maxSearchLength`, below
`z_max` and has `κ ≥ 0`, then truncating the ray to `xs` lowers `tan H` by less than
`t = 0.008727` (never raises it), `tan H(xs ++ ys) ≤ max(tan H(xs), t)`, and nothing changes
when `tan H(xs) ≥ t`. -/
theorem maxSearchLength_truncation (κ : ℝ → ℝ) {z0 zmax maxdist : ℝ} (hz : z0 ≤ zmax)
    (hbind : (zmax - z0) / 0.008727 ≤ maxdist) (xs ys : List (ℝ × ℝ))
    (hys : ∀ s ∈ ys, maxSearchLength z0 zmax maxdist < s.1 ∧ s.2 ≤ zmax ∧ 0 ≤ κ s.1) :
    horizonTanWith κ z0 xs ≤ horizonTanWith κ z0 (xs ++ ys) ∧
      horizonTanWith κ z0 (xs ++ ys) ≤ max (horizonTanWith κ z0 xs) 0.008727 ∧
      horizonTanWith κ z0 (xs ++ ys) - horizonTanWith κ z0 xs < 0.008727 ∧
      (0.008727 ≤ horizonTanWith κ z0 xs →
        horizonTanWith κ z0 (xs ++ ys) = horizonTanWith κ z0 xs) := by
  set f : ℝ × ℝ → ℝ := fun s => sampleTan κ z0 s.1 s.2 with hf
  have hlt : ∀ s ∈ ys, f s < 0.008727 := by
    intro s hs
    obtain ⟨h1, h2, h3⟩ := hys s hs
    have hsound := maxSearchLength_sound hz hbind h1 h2
    rw [maxSearchLength_real, min_eq_left hbind] at h1
    have hL : 0 < s.1 := lt_of_le_of_lt (div_nonneg (by linarith) (by norm_num)) h1
    simp only [hf, sampleTan_real]
    have : (s.2 - z0 - κ s.1) / s.1 ≤ (s.2 - z0) / s.1 :=
      div_le_div_of_nonneg_right (by linarith) hL.le
    linarith
  have hT := horizonTanWith_nonneg κ z0 xs
  have hfull : horizonTanWith κ z0 (xs ++ ys) =
      ys.foldl (fun m s => max m (f s)) (horizonTanWith κ z0 xs) := by
    rw [horizonTanWith_real, horizonTanWith_real, List.foldl_append]
  refine ⟨(horizonTanWith_append κ z0 xs ys).1, ?_, ?_, ?_⟩
  · rw [hfull]
    exact foldl_max_le f (le_max_left _ _) (fun s hs => (hlt s hs).le.trans (le_max_right _ _))
  · rw [hfull]
    rcases foldl_max_cases f ys (horizonTanWith κ z0 xs) with he | ⟨s, hs, he⟩
    · rw [he]; norm_num
    · rw [he]; linarith [hlt s hs]
  · intro hge
    rw [hfull]
    exact le_antisymm (foldl_max_le f le_rfl (fun s hs => ((hlt s hs).trans_le hge).le))
      (foldl_max_ge_init _ _ _)

end EEMT.Horizon
