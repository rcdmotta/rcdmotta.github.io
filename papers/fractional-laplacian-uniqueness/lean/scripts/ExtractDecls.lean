import FractionalLaplacianUP
import Lean

/-!
Usage: `lake env lean scripts/ExtractDecls.lean` (after `lake build`).

Writes `verification/decls.json`: for every declaration in the `FLUP` namespace (auxiliary
compiler-generated names excluded) its kind, pretty-printed type, docstring, module, source range,
transitive axioms (as `#print axioms` reports them), and the project declarations it references in
its type and in its value (proof term or definition body).
-/

open Lean Meta Elab Command

namespace FLUPExtract

/-- `s` is `pre` followed by digits only (compiler-generated names such as `eq_1`, `match_2`). -/
def isNumbered (pre s : String) : Bool :=
  s.startsWith pre && !(s.drop pre.length).isEmpty && (s.drop pre.length).all Char.isDigit

def keep (env : Environment) (n : Name) : Bool :=
  (`FLUP).isPrefixOf n && !n.isInternal && !isAuxRecursor env n && !isNoConfusion env n &&
    (env.find? n).isSome &&
    match n with
    | .str _ s => !(isNumbered "eq_" s || isNumbered "match_" s || isNumbered "proof_" s ||
        s.startsWith "_" || s == "eq_def")
    | _ => false

def kindOf : ConstantInfo → String
  | .thmInfo _ => "theorem"
  | .defnInfo _ => "def"
  | .axiomInfo _ => "axiom"
  | .opaqueInfo _ => "opaque"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .quotInfo _ => "quot"

/-- Auxiliary project constants (compiler-generated `_proof_*`, `match_*`, equation lemmas, and
private helpers): dependency edges are traced *through* them to the named project declarations. -/
def isAuxProject (env : Environment) (n : Name) : Bool :=
  !keep env n && (env.find? n).isSome &&
    ((`FLUP).isPrefixOf n || (n.toString.startsWith "_private." && (n.toString.splitOn ".FLUP.").length > 1))

def bodyOf (ci : ConstantInfo) : Option Expr := ci.value? (allowOpaque := true)

/-- Named project declarations used by `e`, looking through auxiliary project constants. -/
def projectConsts (env : Environment) (e : Expr) : Array Name := Id.run do
  let mut out : Array Name := #[]
  let mut seen : NameSet := {}
  let mut stack : List Name := e.getUsedConstants.toList
  for _ in [0:200000] do
    match stack with
    | [] => break
    | n :: rest =>
      stack := rest
      if seen.contains n then continue
      seen := seen.insert n
      if keep env n then
        out := out.push n
      else if isAuxProject env n then
        if let some ci := env.find? n then
          stack := ci.type.getUsedConstants.toList ++ stack
          if let some v := bodyOf ci then
            stack := v.getUsedConstants.toList ++ stack
  return out

end FLUPExtract

open FLUPExtract in
elab "#extract_flup_decls" path:str : command => do
  let env ← getEnv
  let mut names : Array Name := #[]
  for (n, _) in env.constants.toList do
    if keep env n then names := names.push n
  names := names.qsort (fun a b => a.toString < b.toString)
  let mut out : Array Json := #[]
  for n in names do
    let some ci := env.find? n | continue
    let typeStr ← liftTermElabM do
      let fmt ← ppExpr ci.type
      pure (toString fmt)
    let axs ← liftTermElabM (Lean.collectAxioms n)
    let doc ← findDocString? env n
    let modName : String :=
      match env.getModuleIdxFor? n with
      | some idx => toString (env.header.moduleNames[idx.toNat]!)
      | none => "(current)"
    let range ← findDeclarationRanges? n
    let (l0, l1) := match range with
      | some r => (r.range.pos.line, r.range.endPos.line)
      | none => (0, 0)
    let typeDeps := projectConsts env ci.type
    let valueDeps := match bodyOf ci with
      | some v => (projectConsts env v).filter (· != n)
      | none => #[]
    out := out.push <| Json.mkObj [
      ("name", Json.str n.toString),
      ("kind", Json.str (kindOf ci)),
      ("type", Json.str typeStr),
      ("doc", match doc with | some d => Json.str d | none => Json.null),
      ("module", Json.str modName),
      ("line_start", Json.num l0),
      ("line_end", Json.num l1),
      ("axioms", Json.arr (axs.map (fun a => Json.str a.toString))),
      ("type_deps", Json.arr (typeDeps.map (fun a => Json.str a.toString))),
      ("value_deps", Json.arr (valueDeps.map (fun a => Json.str a.toString)))]
  IO.FS.writeFile path.getString (Json.arr out).pretty
  logInfo m!"wrote {out.size} declarations to {path.getString}"

#extract_flup_decls "verification/decls.json"
