-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import Lean
import EEMTVerify.Attr
/-!
# Axiom audit of the compiled project

Usage (from `lean4-verification/`, after `lake build` and `python3 -I tools/eqreg build-index`):

    lake env lean --run scripts/Audit.lean ../equations/audit/lean-audit.json EEMTKernel EEMTVerify \
      --registry ../equations/generated/registry.json

Imports the given compiled root modules (`importModules (loadExts := true)`), walks every
theorem, definition, opaque and axiom declared with a source range in a module under those roots,
and runs `Lean.collectAxioms` on each. Kinds: `theorem`, `bridge` (`@[eemt_bridge]`),
`unit-bridge` (`@[eemt_unit_bridge]`), `divergence` (`@[eemt_divergence]`), `helper`
(`@[eemt_helper]`), `def`, `axiom`. Bridges and helpers are counted separately, never as theorems.
Compiler-generated declarations (recursors, `noConfusion`, structure projections, `ext`/`ext_iff`,
`injEq`, equation lemmas, derived-instance helpers) are skipped.

Exits 1, after writing the JSON, if any declaration depends on `sorryAx` or on an axiom outside
{`propext`, `Classical.choice`, `Quot.sound`} (so also `Lean.ofReduceBool`, `Lean.trustCompiler`
and project axioms), if the project declares an axiom, if a theorem's statement is `True`, if a
theorem's conclusion is literally one of its hypotheses, or, for theorems outside the foundation
modules (`foundationModules`):

* `no-project-definition`: a counted theorem (kind `theorem`, `unit-bridge` or `divergence`) whose
  statement mentions no definition, structure or constructor of a non-foundation project module
  (for example a bound on a numeric literal, or a general real-analysis lemma). Such a lemma is
  either restated in terms of a kernel or tagged `@[eemt_helper]`.
* `orphan` (only with `--registry`): a non-helper theorem (kind `theorem`, `bridge`,
  `unit-bridge` or `divergence`) whose full name is not a string value anywhere in the
  `equations` array of the generated registry (`lean.kernel`, `lean.bridges`, `lean.theorems`,
  `lean.unit_bridges`, `property[].lean`, `property[].lean_also`, ...). Without `--registry` the
  orphan check is reported as not run.

Theorems in foundation modules (the `Elem` class and its instances, units layer, `atan2` over ℝ,
attributes, case tables) are infrastructure shared by all families; they are exempt from both
checks and listed under `foundation_unreferenced` when no row cites them. Output is sorted and
has no timestamps.
-/
open Lean Meta

def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Module prefixes holding shared infrastructure rather than equation kernels or their
properties. -/
def foundationModules : List Name :=
  [`EEMTKernel.Elem, `EEMTKernel.FloatInst, `EEMTKernel.RefVec, `EEMTKernel.Cases,
   `EEMTVerify.Attr, `EEMTVerify.RealInst, `EEMTVerify.Atan2, `EEMTVerify.Units]

def isFoundation (m : Name) : Bool := foundationModules.any (·.isPrefixOf m)

/-- Kinds counted as properties (bridges and helpers are not). -/
def countedKinds : List String := ["theorem", "unit-bridge", "divergence"]

/-- Kinds that must be cited by a registry row. -/
def citedKinds : List String := ["theorem", "bridge", "unit-bridge", "divergence"]

structure Row where
  name : Name
  mod : Name
  kind : String
  axioms : Array Name
  vacuous : Option String
  noProjectDef : Bool
  orphan : Bool

def thmKind (env : Environment) (n : Name) : String :=
  if eemtBridgeAttr.hasTag env n then "bridge"
  else if eemtUnitBridgeAttr.hasTag env n then "unit-bridge"
  else if eemtDivergenceAttr.hasTag env n then "divergence"
  else if eemtHelperAttr.hasTag env n then "helper"
  else "theorem"

def generatedNames : List String :=
  ["casesOn", "recOn", "rec", "brecOn", "binductionOn", "below", "noConfusion", "noConfusionType",
   "ext", "ext_iff", "injEq", "inj", "sizeOf_spec", "eq_def", "ctorIdx"]

/-- Declarations the compiler or a `deriving`/`@[ext]` handler generated. -/
def isGenerated (env : Environment) (n : Name) : Bool :=
  isAuxRecursor env n || isNoConfusion env n || env.isProjectionFn n ||
  match n with
  | .str p s =>
    generatedNames.contains s || (s.startsWith "eq_" && (s.drop 3).all Char.isDigit) ||
    match p with
    | .str _ ps => ps.startsWith "inst" && (s == "decEq" || s == "repr")
    | _ => false
  | _ => false

/-- `some reason` when a theorem statement is vacuous. -/
def vacuity (ty : Expr) : MetaM (Option String) := do
  if ty.consumeMData.isConstOf ``True then return some "statement is True"
  forallTelescope ty fun hs concl => do
    if concl.consumeMData.isConstOf ``True then return some "conclusion is True"
    for h in hs do
      let hty ← inferType h
      if hty.consumeMData == concl.consumeMData then return some "conclusion is a hypothesis"
    return none

def statusOf (r : Row) : String :=
  if r.axioms.contains ``sorryAx then "sorry"
  else if r.kind == "axiom" || r.axioms.any (fun a => !allowedAxioms.contains a) then
    "nonstandard-axiom"
  else if r.vacuous.isSome then "vacuous"
  else if r.noProjectDef then "no-project-definition"
  else if r.orphan then "orphan"
  else "ok"

/-- Every string value in a JSON document. -/
partial def jsonStrings (acc : Std.HashSet String) : Json → Std.HashSet String
  | .str s => acc.insert s
  | .arr a => a.foldl jsonStrings acc
  | .obj kvs => kvs.foldl (fun acc _ v => jsonStrings acc v) acc
  | _ => acc

/-- Split `<RootModule>... [--registry PATH]`. -/
def parseRest : List String → List String × Option String
  | [] => ([], none)
  | "--registry" :: p :: rest => let (rs, _) := parseRest rest; (rs, some p)
  | r :: rest => let (rs, reg) := parseRest rest; (r :: rs, reg)

unsafe def main (args : List String) : IO UInt32 := do
  let (out, roots, regPath?) ← match args with
    | out :: rest =>
      match parseRest rest with
      | (r :: rs, reg) => pure (out, (r :: rs).map String.toName, reg)
      | _ => IO.eprintln "usage: Audit <out.json> <RootModule>... [--registry PATH]"; return 2
    | _ => IO.eprintln "usage: Audit <out.json> <RootModule>... [--registry PATH]"; return 2
  let cited? : Option (Std.HashSet String) ← match regPath? with
    | none => pure none
    | some p => do
      let j ← IO.ofExcept (Json.parse (← IO.FS.readFile p))
      pure (some (jsonStrings {} (j.getObjValD "equations")))
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules (roots.toArray.map fun m => { module := m }) {} (trustLevel := 1024)
    (loadExts := true)
  let rootNames := roots.map Name.getRoot
  let act : MetaM (Array Row) := do
    let env ← getEnv
    let modNames := env.header.moduleNames
    let isProjectDef (c : Name) : Bool :=
      match env.getModuleIdxFor? c with
      | none => false
      | some idx =>
        let m := modNames[idx.toNat]!
        rootNames.contains m.getRoot && !isFoundation m &&
          match env.find? c with
          | some (.defnInfo _) | some (.opaqueInfo _) | some (.inductInfo _)
          | some (.ctorInfo _) => true
          | _ => false
    let cands := env.constants.fold (init := (#[] : Array (Name × Name × ConstantInfo)))
      fun acc n ci =>
        if n.isInternalDetail || isGenerated env n then acc else
        match env.getModuleIdxFor? n with
        | none => acc
        | some idx =>
          let m := modNames[idx.toNat]!
          if !rootNames.contains m.getRoot then acc else
          match ci with
          | .thmInfo _ | .defnInfo _ | .opaqueInfo _ | .axiomInfo _ => acc.push (n, m, ci)
          | _ => acc
    let mut rows := #[]
    for (n, m, ci) in cands do
      if (← findDeclarationRanges? n).isNone then continue
      let kind := match ci with
        | .thmInfo _ => thmKind env n
        | .axiomInfo _ => "axiom"
        | _ => "def"
      let axs := (← collectAxioms n).qsort Name.lt
      let vac ← if ci matches .thmInfo _ then vacuity ci.type else pure none
      let lintable := (ci matches .thmInfo _) && !isFoundation m
      let noProj := lintable && countedKinds.contains kind &&
        !(ci.type.getUsedConstants.any isProjectDef)
      let orphan := lintable && citedKinds.contains kind &&
        match cited? with
        | some s => !s.contains n.toString
        | none => false
      rows := rows.push { name := n, mod := m, kind, axioms := axs, vacuous := vac,
                          noProjectDef := noProj, orphan }
    return rows
  let (rows, _) ← (act.run' {} {}).toIO { fileName := "<audit>", fileMap := default } { env }
  let rows := rows.qsort fun a b => a.name.toString < b.name.toString
  let count (k : String) := (rows.filter (·.kind == k)).size
  let bad := rows.filter fun r => statusOf r != "ok"
  let foundationUnref : Array String := match cited? with
    | none => #[]
    | some s => (rows.filter fun r => isFoundation r.mod && citedKinds.contains r.kind &&
        !s.contains r.name.toString).map (·.name.toString)
  let rowJson (r : Row) : Json := Json.mkObj <| [
      ("name", toJson r.name.toString), ("module", toJson r.mod.toString),
      ("kind", toJson r.kind), ("axioms", toJson (r.axioms.map toString)),
      ("status", toJson (statusOf r))] ++
    (match r.vacuous with | some v => [("vacuity", toJson v)] | none => [])
  let json := Json.mkObj [
    ("schema", toJson "eemt-lean-audit/1"),
    ("lean", toJson Lean.versionString),
    ("roots", toJson (roots.map toString)),
    ("allowed_axioms", toJson (allowedAxioms.map toString)),
    ("counts", Json.mkObj [
      ("theorem", toJson (count "theorem")), ("bridge", toJson (count "bridge")),
      ("unit-bridge", toJson (count "unit-bridge")), ("divergence", toJson (count "divergence")),
      ("helper", toJson (count "helper")),
      ("def", toJson (count "def")), ("axiom", toJson (count "axiom")),
      ("proved_excluding_bridges",
        toJson ((rows.filter fun r => (r.kind == "theorem" || r.kind == "unit-bridge" ||
          r.kind == "divergence") && statusOf r == "ok").size))]),
    ("sorry_count", toJson (rows.filter (·.axioms.contains ``sorryAx)).size),
    ("checks", Json.mkObj [
      ("no_project_definition", toJson "run"),
      ("orphan", toJson (if cited?.isSome then "run" else "not run (no --registry)"))]),
    ("foundation_unreferenced", toJson foundationUnref),
    ("violations", toJson (bad.map fun r => r.name.toString)),
    ("declarations", Json.arr (rows.map rowJson))]
  IO.FS.writeFile out (json.pretty ++ "\n")
  IO.println s!"audit: {rows.size} declarations: {count "theorem"} theorem, {count "bridge"} bridge, {count "unit-bridge"} unit-bridge, {count "divergence"} divergence, {count "helper"} helper, {count "def"} def"
  for r in bad do
    IO.eprintln s!"VIOLATION {r.kind} {r.name}: {statusOf r} {r.axioms} {r.vacuous}"
  if cited?.isNone then
    IO.println "audit: orphan check NOT RUN (no --registry)"
  if bad.isEmpty then
    let orphanNote := if cited?.isSome then ", no orphan" else " (orphan check not run)"
    IO.println s!"audit: OK - no sorryAx, no non-standard axioms, no vacuous theorems, no theorem without a project definition{orphanNote}"
    return 0
  else
    IO.eprintln s!"audit: FAILED - {bad.size} declaration(s) violate the policy"
    return 1
