import Lean

/-!
# x3d-export: the proofs as graph data for loom

One JSON record per theorem in `X3DSpec`: its name, module, the clause numbers
its docstring cites, the statement, the declarations it uses, the axioms it
rests on, and whether it is finished (no `sorryAx`).

Usage: `lake env .lake/build/bin/x3d-export > theorems.json`
-/

open Lean Meta

/-- Clause numbers cited as "19775-1 4.4.8.3" in a docstring. -/
def clauses (doc : String) : List String :=
  ((doc.splitOn "19775-1 ").drop 1).filterMap (fun part =>
    let t := String.ofList (part.toList.takeWhile fun c => c.isDigit || c == '.')
    let t := if t.endsWith "." then String.ofList t.toList.dropLast else t
    if t.isEmpty then none else some t) |>.eraseDups

unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := `X3DSpec }] {} (loadExts := true)
  let ctx : Core.Context := { fileName := "<export>", fileMap := default }
  let st : Core.State := { env }
  let act : CoreM (Array Json) := do
    let mut rows : Array Json := #[]
    for (n, ci) in env.constants.toList do
      let some mod := env.getModuleIdxFor? n | continue
      let modName := env.header.moduleNames[mod.toNat]!
      unless (`X3DSpec).isPrefixOf modName do continue
      unless ci matches .thmInfo _ do continue
      if n.isInternal then continue
      if (← findDeclarationRanges? n).isNone then continue
      let doc := (← findDocString? env n).getD ""
      let axs ← collectAxioms n
      let stmt ← MetaM.run' (do return toString (← ppExpr ci.type))
      let uses := ((ci.value?.map Expr.getUsedConstants).getD #[]).filter fun c =>
        match env.getModuleIdxFor? c with
        | some m => (`X3DSpec).isPrefixOf env.header.moduleNames[m.toNat]!
        | none => false
      rows := rows.push <| Json.mkObj [
        ("name", toString n), ("module", toString modName), ("doc", doc),
        ("clauses", Json.arr ((clauses doc).map Json.str).toArray),
        ("statement", stmt),
        ("uses", Json.arr (uses.map (Json.str ∘ toString))),
        ("axioms", Json.arr (axs.map (Json.str ∘ toString))),
        ("status", if axs.contains ``sorryAx then "sorry" else "proved")]
    return rows
  let (out, _) ← act.toIO ctx st
  IO.println (Json.arr out).pretty
