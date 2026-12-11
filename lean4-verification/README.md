<!-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam -->
<!-- SPDX-License-Identifier: BSD-3-Clause -->

# EEMT equations in Lean 4

Lean v4.35.0 and Mathlib v4.35.0 (pinned in `lean-toolchain` and the committed
`lake-manifest.json`). One Lake package, two libraries and one executable:

| Target | Imports Mathlib | Contents |
|---|---|---|
| `EEMTKernel` | no | the `Elem` carrier class, the `Float` instance, every equation kernel (defined once, generic over `Elem`), the two solar sign conventions, the reference-vector case tables |
| `EEMTVerify` | yes | the noncomputable `ℝ` instance, `atan2` over ℝ, bridges, theorems, the units layer (`Units/`) |
| `refvec` (exe) | no | writes `../equations/refvec/<family>.json` and `index.json` from the Float instance |

The registry `../equations/registry.toml` lists every equation; a row whose `lean.status` is
`ported` names its kernel, bridges, theorems and unit bridges, and gives the reference-vector
tolerance and input domain. `python3 -m tools.eqreg check` (repository root) verifies that each
of those names is in the audit with the right kind.

## What a proof here means

A theorem states a property of a formula over the real numbers (bounds, monotonicity, limits,
unit consistency, agreement or disagreement between two forms). It does not show that an empirical
regression describes nature, that input data are right, that a formula was transcribed correctly
from its source (the registry's `source.verification` covers that), or that floating-point code
stays within any bound of the real formula. Implementations are tested against reference
vectors computed from the same Lean kernels.

Bridges (`@[eemt_bridge]`) only show that a generic kernel at ℝ unfolds to a Mathlib expression;
helpers (`@[eemt_helper]`) are infrastructure lemmas. Neither is counted as a theorem. Counts are
read from `../equations/audit/lean-audit.json`, which is generated from the compiled environment;
no count is written by hand anywhere.

## Build, audit, vectors

The vectors and the audit in `../equations/` were produced in a container: Ubuntu 24.04 pinned by
digest (glibc 2.39), elan v4.2.4 and the toolchain named in `lean-toolchain`, run as an
unprivileged user. From this directory:

```bash
lake exe cache get                     # Mathlib oleans; never build Mathlib from source
lake build --wfail                     # any warning, including `sorry`, fails the build
lake env lean --run scripts/Audit.lean ../equations/audit/lean-audit.json EEMTKernel EEMTVerify \
  --registry ../equations/generated/registry.json
lake exe refvec ../equations/generated/registry.json ../equations/refvec
```

The audit exits non-zero on `sorryAx`, on any axiom other than `propext`, `Classical.choice` and
`Quot.sound` (so also `Lean.ofReduceBool` and project axioms), on a theorem whose statement is
`True` or whose conclusion is one of its hypotheses, on a counted theorem whose statement mentions
no definition of a non-foundation project module, and (with `--registry`) on a non-helper theorem
that no registry row cites. Foundation modules (the `Elem` class and instances, units, `atan2`
over ℝ, attributes, case tables) are exempt from the last two checks; their uncited theorems are
listed under `foundation_unreferenced`. `refvec` reads tolerances and domains from
`../equations/generated/registry.json` (`python3 -m tools.eqreg build-index`), refuses points
outside the domain and non-finite outputs, and writes sorted output without timestamps.

## Conventions

- Kernels use decimal literals only, no `^`, `if a < b` branches, and left folds for sums.
- Every kernel `foo` has `foo_real'` (by `rfl`, decimal literals kept) and `foo_real`
  (by `rw [foo_real']; norm_num`, Mathlib numerals). Property proofs start from `foo_real`.
- Solar kernels state their convention: `AstroAngles` (latitude and declination positive north /
  in June) or `GrassAngles` (both negated, as GRASS r.sun holds them internally).
- `atan2` over ℝ is `Complex.arg (x + y i)`; its differences from IEEE `atan2` are documented in
  `EEMTVerify/Atan2.lean` and such points are kept out of vectors.
- Files are not Lean `module`s (`allowNonModules = true` in `lakefile.toml`).

## History

The previous project (Lean v4.16.0, `EEMTVerify/` with 28 modules) was removed from the build in
this layout and stays in git history. Its measured axiom audit is
`../equations/audit/baseline-v4.16.0.json`; the comparison below is generated from it. The old
report text claimed "204 of 212" theorems as a fixed number and called the code "formally
verified"; `generate_report.py` now renders the status section below and
`EEMT_Lean4_Verification_Report.pdf` from the generated files only
(`python3 generate_report.py --readme [--check]`, `--pdf <path>`).

<!-- BEGIN GENERATED: generate_report.py --readme; do not edit by hand -->
## Status (generated)

Read from `equations/audit/lean-audit.json` (Lean 4.35.0, roots EEMTKernel, EEMTVerify) and `equations/generated/registry.json`.

| Declarations | Count |
|---|---|
| theorem | 985 |
| unit-bridge | 109 |
| divergence | 154 |
| bridge | 775 |
| helper | 250 |
| def | 1209 |
| axiom | 0 |
| **counted (theorem + unit-bridge + divergence)** | **1248** |

`sorryAx`: 0 declarations. Axioms allowed: propext, Classical.choice, Quot.sound. Policy violations: 0. Checks: no_project_definition run, orphan run.

| Lean module family | theorem | unit-bridge | divergence | counted | bridge | helper |
|---|---|---|---|---|---|---|
| Atan2 | 4 | 0 | 0 | 4 | 0 | 0 |
| Attr | 0 | 0 | 0 | 0 | 0 | 0 |
| BiomassSupport | 66 | 10 | 9 | 85 | 59 | 36 |
| Climate | 124 | 20 | 28 | 172 | 118 | 21 |
| NppEemt | 75 | 16 | 25 | 116 | 76 | 24 |
| Pet | 109 | 12 | 14 | 135 | 74 | 12 |
| Radiation | 147 | 11 | 7 | 165 | 114 | 29 |
| RealInst | 0 | 0 | 0 | 0 | 0 | 0 |
| Solar | 112 | 6 | 7 | 125 | 98 | 20 |
| TerrainHorizon | 131 | 5 | 31 | 167 | 73 | 47 |
| Time | 102 | 23 | 19 | 144 | 68 | 18 |
| Units | 4 | 0 | 0 | 4 | 0 | 14 |
| Water | 111 | 6 | 14 | 131 | 95 | 29 |

Registry: 301 equation rows; Lean status planned 60, ported 241.

| Registry family | rows | ported | proved | restated | planned | unproved | not-applicable |
|---|---|---|---|---|---|---|---|
| biomass | 23 | 13 | 42 | 3 | 0 | 0 | 16 |
| climate | 29 | 26 | 143 | 23 | 7 | 0 | 2 |
| horizon | 12 | 9 | 50 | 0 | 0 | 0 | 0 |
| npp_eemt | 27 | 22 | 79 | 16 | 6 | 0 | 10 |
| pet | 26 | 23 | 96 | 13 | 0 | 0 | 2 |
| radiation | 52 | 49 | 130 | 13 | 18 | 1 | 3 |
| solar | 27 | 23 | 84 | 11 | 0 | 0 | 16 |
| support | 36 | 12 | 17 | 2 | 0 | 0 | 12 |
| terrain | 16 | 12 | 65 | 4 | 0 | 0 | 0 |
| time | 30 | 29 | 127 | 5 | 3 | 3 | 19 |
| water | 23 | 23 | 99 | 7 | 0 | 0 | 9 |
| **all** | 301 | 241 | **932** | **97** | **34** | **4** | **89** |

Property statuses are the registry's own (`restated`: the proved statement is weaker or different, with the reason recorded; `planned`: not attempted yet; `unproved`: attempted and not closed). Merged-row records are not included here.

### The eight `sorry` statements of the v4.16.0 project

| v4.16.0 theorem | same short name in the audit | registry row | property status | Lean name(s) the property cites |
|---|---|---|---|---|
| `EEMTVerify.Climate.budykoRatio_le_one` | `EEMT.budykoRatio_le_one` (theorem, ok) | water.budyko_fu_ratio | proved | `EEMT.budykoRatio_bounds`, `EEMT.budykoRatio_nonneg`, `EEMT.budykoRatio_le_one`, `EEMT.budykoRatio_le_self`, `EEMT.budykoRatio_lt_one_and_lt_self`, `EEMT.budykoRatio_pos` |
| `EEMTVerify.Climate.budykoRatio_nonneg` | `EEMT.budykoRatio_nonneg` (theorem, ok) | water.budyko_fu_ratio | proved | `EEMT.budykoRatio_bounds`, `EEMT.budykoRatio_nonneg`, `EEMT.budykoRatio_le_one`, `EEMT.budykoRatio_le_self`, `EEMT.budykoRatio_lt_one_and_lt_self`, `EEMT.budykoRatio_pos` |
| `EEMTVerify.Solar.cosIncidence_bounded` | none | radiation.cos_incidence | proved | `EEMT.Radiation.cosIncidence_abs_le` |
| `EEMTVerify.Solar.dayLength_le_24` | `EEMT.Solar.Legacy.LeanV416.dayLength_le_24` (theorem, ok) | solar.day_length | proved | `EEMT.Solar.dayLength_mem_Icc`, `EEMT.Solar.Legacy.LeanV416.dayLength_le_24`, `EEMT.Solar.Legacy.LeanV416.dayLength_eq` |
| `EEMTVerify.Solar.declination_january_negative` | none | solar.declination | proved | `EEMT.Solar.declination_day1_neg`, `EEMT.Solar.declination_day172_pos`, `EEMT.Solar.declination_zero_neg`, `EEMT.Solar.comDeclin_day1_pos` |
| `EEMTVerify.Solar.flat_surface_eq_altitude` | none | radiation.cos_incidence | proved | `EEMT.Radiation.cosIncidence_flat` |
| `EEMTVerify.Solar.noon_altitude_max` | `EEMT.Solar.noon_altitude_max` (theorem, ok) | solar.sin_altitude | proved | `EEMT.Solar.noon_altitude_max`, `EEMT.Solar.noon_altitude_max_unrestricted_false` |
| `EEMTVerify.Trig.arcsin_mul_sin_bounded` | `EEMT.Solar.arcsin_mul_sin_bounded` (helper, ok) | solar.declination | not-applicable |  |

### Before and after

| | v4.16.0 (baseline audit) | now |
|---|---|---|
| Lean | 4.16.0 | 4.35.0 |
| theorems (baseline: with a source range) | 212 | 1248 counted, 775 bridges and 250 helpers not counted |
| depending on `sorryAx` | 8 | 0 |
| statement `True` | 2 | rejected by the audit |
| build gate | none (project never built in CI) | `lake build --wfail` + audit |

**What is proved.** Each counted theorem is a machine-checked
statement about a formula over the real numbers: that it is well defined on its stated
domain, bounded, monotone, has the stated limits, is dimensionally consistent (unit
bridges), equals another written form, or differs from a legacy form (divergence
theorems, which pin each registered defect).

**What is not proved.** Lean can prove a formula is well defined on its stated domain,
bounded, monotone, dimensionally consistent, and equal to the form the code implements.
It cannot prove an empirical regression (Lieth NPP, Hamon PET, Whittaker–Niering NPP) is
true of nature. For those, "validated" means transcribed correctly from the cited
primary source, internally consistent, and implemented identically everywhere. Nothing
here shows that input data (Daymet, DEMs) are right, that a formula was transcribed
correctly from its source (the registry's `source.verification` says how each source was
read), or that floating-point code stays within any bound of the real formula.
Implementations are tested against reference vectors computed from the same Lean kernels
(`../tests/refvec`, `rsun-core/tests/refvec_tests.rs`); that is testing, not proof.

**What is not counted.** Bridges (a kernel at ℝ unfolded to a Mathlib expression) and
helpers (infrastructure lemmas) are listed by the audit but excluded from every count in
this section. Counts of the previous project and of this one measure different things:
the earlier 212 theorems included restatements by `rfl`, two statements of type `True`
and eight `sorry`. The audit now rejects `sorry` and `True` statements; `rfl`
restatements are bridges and are not counted.
<!-- END GENERATED -->
