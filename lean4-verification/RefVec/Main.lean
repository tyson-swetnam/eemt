-- SPDX-FileCopyrightText: 2026 Tyson Lee Swetnam
-- SPDX-License-Identifier: BSD-3-Clause
import Lean.Data.Json
import EEMTKernel
/-!
# `lake exe refvec`

Usage: `lake exe refvec [REGISTRY_JSON [OUT_DIR]]`, defaults
`../equations/generated/registry.json` and `../equations/refvec`.

Writes `OUT_DIR/<family>.json` (schema `eemt-refvec/1`) and `OUT_DIR/index.json`
(schema `eemt-refvec-index/1`). For every `Spec` in the case tables it requires a registry row with
`lean.status = "ported"`, the same kernel name, the same input and output names, and takes the
row's tolerance and input domain from the registry. It fails (exit 1, nothing written) when a case
lies outside the domain or an output is not finite. Numbers are IEEE-754 binary64 bit patterns;
`repr` is informational. Output is sorted and has no timestamps.

A family whose name ends in `_legacy` holds test oracles for legacy code (`EEMT.Legacy.*`). Its
specs keep the canonical row id; the row's `lean.legacy_refvec` list must have an entry whose
`kernel` is the spec's `leanDecl`, and that entry (not `lean.refvec`) supplies inputs, outputs,
domain and tolerance. Legacy specs are written to `<family>.json` but not to `index.json`, which
lists canonical kernels only.
domain and tolerance, and its optional `code_mapping` text is copied into the vector entry. Legacy
specs are written to `<family>.json` but not to `index.json`, which lists canonical kernels only.
-/
open Lean EEMT.RefVec

def hex64 (x : Float) : String :=
  let s := Nat.toDigits 16 x.toBits.toNat
  "0x" ++ String.ofList (List.replicate (16 - s.length) '0') ++ String.ofList s

def numJson (x : Float) : Json :=
  Json.mkObj [("bits", Json.str (hex64 x)), ("repr", Json.str (toString x))]

def families : Array Family := #[nppEemtFamily, solarFamily, solarLegacyFamily, radiationFamily, radiationLegacyFamily, terrainHorizonFamily, terrainHorizonLegacyFamily, timeFamily, timeLegacyFamily, climateFamily, climateLegacyFamily, petFamily, petLegacyFamily, waterFamily, waterLegacyFamily, nppEemtLegacyFamily, biomassSupportFamily, biomassSupportLegacyFamily]

def getObjVal (j : Json) (k : String) : Except String Json := j.getObjVal? k

def strArray (j : Json) : Except String (Array String) := do
  let arr ← j.getArr?
  arr.mapM fun x => x.getStr?

def floatOf (j : Json) : Except String Float := do
  let n ← j.getNum?
  pure n.toFloat

/-- The `lean.legacy_refvec` entry of a row for a legacy kernel. -/
def legacyEntry (lean : Json) (s : Spec) : Except String Json := do
  let arr ← (getObjVal lean "legacy_refvec" >>= Json.getArr?)
  let some e := arr.find? (fun e => (e.getObjValAs? String "kernel").toOption == some s.leanDecl)
    | throw s!"{s.id}: no lean.legacy_refvec entry with kernel {s.leanDecl}"
  pure e

/-- The registry row's `lean` table, checked against the spec. -/
def rowLean (rows : Std.HashMap String Json) (s : Spec) (legacy : Bool := false) :
    Except String Json := do
  let some row := rows.get? s.id | throw s!"{s.id}: no registry row"
  let lean ← getObjVal row "lean"
  let st ← (getObjVal lean "status" >>= Json.getStr?)
  unless st == "ported" do throw s!"{s.id}: registry lean.status is {st}, not ported"
  let rv ← if legacy then legacyEntry lean s else do
    let k ← (getObjVal lean "kernel" >>= Json.getStr?)
    unless k == s.leanDecl do throw s!"{s.id}: registry kernel {k} != {s.leanDecl}"
    getObjVal lean "refvec"
  let ins ← (getObjVal rv "inputs" >>= strArray)
  unless ins == s.inputs do throw s!"{s.id}: registry inputs {ins} != {s.inputs}"
  let outs ← (getObjVal rv "outputs" >>= strArray)
  unless outs == s.outputs do throw s!"{s.id}: registry outputs {outs} != {s.outputs}"
  pure rv

def caseJson (s : Spec) (dom : Array (Float × Float)) (c : Case) : Except String Json := do
  unless c.inputs.size == s.inputs.size do throw s!"{s.id}/{c.name}: wrong number of inputs"
  for i in [0:s.inputs.size] do
    let x := c.inputs[i]!
    let (lo, hi) := dom[i]!
    unless lo ≤ x && x ≤ hi do
      throw s!"{s.id}/{c.name}: input {s.inputs[i]!} = {x} outside the registry domain [{lo}, {hi}]"
  let ys := s.eval c.inputs
  unless ys.size == s.outputs.size do throw s!"{s.id}/{c.name}: wrong number of outputs"
  for y in ys do
    unless y.isFinite do throw s!"{s.id}/{c.name}: non-finite output {y}"
  let inObj := Json.mkObj ((s.inputs.zip c.inputs).toList.map fun (n, x) => (n, numJson x))
  let outObj := Json.mkObj ((s.outputs.zip ys).toList.map fun (n, y) => (n, numJson y))
  pure <| Json.mkObj [("name", Json.str c.name), ("class", Json.str c.cls), ("in", inObj),
    ("out", outObj)]

def specJson (rows : Std.HashMap String Json) (s : Spec) (legacy : Bool := false) :
    Except String (Json × Json) := do
  let rv ← rowLean rows s legacy
  let tol ← getObjVal rv "tolerance"
  let domJ ← getObjVal rv "domain"
  let dom ← s.inputs.mapM fun n => do
    let iv ← (getObjVal domJ n >>= Json.getArr?)
    unless iv.size == 2 do throw s!"{s.id}: domain of {n} must be [lo, hi]"
    pure ((← floatOf iv[0]!), (← floatOf iv[1]!))
  let names := s.cases.map (·.name)
  unless names.toList.eraseDups.length == names.size do throw s!"{s.id}: duplicate case names"
  let cases ← s.cases.mapM (caseJson s dom)
  -- A legacy entry may say how its inputs feed the real legacy code (`code_mapping`, read by the
  -- characterisation tests); it is copied as is. Canonical entries have none.
  let mapping : List (String × Json) :=
    if legacy then
      match rv.getObjVal? "code_mapping" with
      | .ok m => [("code_mapping", m)]
      | .error _ => []
    else []
  let entry := Json.mkObj ([
    ("id", Json.str s.id), ("lean_decl", Json.str s.leanDecl),
    ("inputs", toJson s.inputs), ("outputs", toJson s.outputs),
    ("domain", domJ), ("exact", Json.bool s.exact), ("tolerance", tol),
    ("cases", Json.arr cases)] ++ mapping)
  let idx := Json.mkObj [
    ("id", Json.str s.id), ("lean_decl", Json.str s.leanDecl),
    ("inputs", toJson s.inputs), ("outputs", toJson s.outputs), ("exact", Json.bool s.exact),
    ("tolerance", tol), ("n_cases", toJson s.cases.size)]
  pure (entry, idx)

def generatedBy : Json :=
  Json.mkObj [("exe", Json.str "refvec"), ("lean", Json.str Lean.versionString)]

def build (rows : Std.HashMap String Json) :
    Except String (Array (String × Json) × Json) := do
  let mut files := #[]
  let mut index := #[]
  for fam in families do
    let specs := fam.specs.qsort (fun a b => a.id < b.id || (a.id == b.id && a.leanDecl < b.leanDecl))
    let mut eqs := #[]
    let legacy := fam.name.endsWith "_legacy"
    for s in specs do
      let (e, i) ← specJson rows s legacy
      eqs := eqs.push e
      unless legacy do
        index := index.push (i.setObjVal! "file" (Json.str s!"{fam.name}.json"))
    files := files.push (s!"{fam.name}.json", Json.mkObj [
      ("schema", Json.str "eemt-refvec/1"), ("family", Json.str fam.name),
      ("generated_by", generatedBy), ("equations", Json.arr eqs)])
  let sorted := index.qsort fun a b =>
    (a.getObjValAs? String "id").toOption.getD "" < (b.getObjValAs? String "id").toOption.getD ""
  pure (files, Json.mkObj [("schema", Json.str "eemt-refvec-index/1"),
    ("generated_by", generatedBy), ("equations", Json.arr sorted)])

def main (args : List String) : IO UInt32 := do
  let regPath := args.getD 0 "../equations/generated/registry.json"
  let outDir : System.FilePath := args.getD 1 "../equations/refvec"
  let reg ← match Json.parse (← IO.FS.readFile regPath) with
    | .ok j => pure j
    | .error e => IO.eprintln s!"refvec: cannot parse {regPath}: {e}"; return 1
  let rowsJ ← match reg.getObjVal? "equations" >>= Json.getArr? with
    | .ok a => pure a
    | .error e => IO.eprintln s!"refvec: {regPath}: {e}"; return 1
  let mut rows : Std.HashMap String Json := {}
  for r in rowsJ do
    if let .ok id := r.getObjValAs? String "id" then rows := rows.insert id r
  match build rows with
  | .error e => IO.eprintln s!"refvec: FAILED: {e}"; return 1
  | .ok (files, index) =>
    IO.FS.createDirAll outDir
    let mut n := 0
    for (name, j) in files do
      IO.FS.writeFile (outDir / name) (j.pretty ++ "\n")
      n := n + 1
    IO.FS.writeFile (outDir / "index.json") (index.pretty ++ "\n")
    let total := (index.getObjValD "equations").getArr?.toOption.getD #[] |>.size
    IO.println s!"refvec: wrote {n} family file(s) and index.json ({total} equation(s)) to {outDir}"
    return 0
