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
`../equations/audit/baseline-v4.16.0.json`. `generate_report.py` and
`EEMT_Lean4_Verification_Report.pdf` describe that previous project; they are kept until the owner
decides whether to delete them or regenerate them from the audit.
