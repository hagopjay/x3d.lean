import Lean.Data.Json
import X3DSpec.Events.Cascade
import X3DSpec.Events.Bindable

/-!
# x3d-oracle

Reads cases written by `tools/rust/oracle_cases.rs` (what x3d-scene did) and
checks each against the proved Lean model:

* `cascade`: the number of `translation_changed` events each Transform sends in
  one timestamp. By `X3D.terminal_fired_iff` this number does not depend on the
  order ROUTEs fire in, so any correct implementation must produce it.
* `bind`: the bound Viewpoint and the `isBound` events after each `set_bind`
  (`X3D.setBind`, whose properties `X3D.setBind_events` proves).

Usage: `lake exe x3d-oracle cases.json`
-/

open Lean (Json)

def getNat (j : Json) (k : String) : Except String Nat := do
  let v ← j.getObjVal? k; let n ← v.getInt?; pure n.toNat

def getArr (j : Json) (k : String) : Except String (Array Json) := do
  (← j.getObjVal? k).getArr?

def pair (j : Json) : Except String (Nat × Json) := do
  let a ← j.getArr?
  pure ((← a[0]!.getInt?).toNat, a[1]!)

/-- Transform i's translation_changed is field i; a ROUTE i → j forwards it. The
injected event counts as one event at `start`. -/
def leanCascade (n : Nat) (routes : List X3D.Route) (start : Nat) : List Nat :=
  let s := X3D.cascade (X3D.init routes [start])
  (List.range n).map fun i => s.events.count i

def checkCascade (j : Json) : Except String (Option String) := do
  let n ← getNat j "n"; let start ← getNat j "start"
  let rs ← (← getArr j "routes").toList.mapM fun r => do
    let a ← r.getArr?; pure (X3D.Route.mk (← a[0]!.getInt?).toNat (← a[1]!.getInt?).toNat)
  let rust ← (← getArr j "rust").toList.mapM fun v => do pure (← v.getInt?).toNat
  let lean := leanCascade n rs start
  pure (if lean == rust then none else some s!"cascade {j.compress}: lean {lean}")

def checkBind (j : Json) : Except String (Option String) := do
  let ops ← (← getArr j "ops").toList.mapM fun o => do
    let (v, b) ← pair o; pure (v, (← b.getBool?))
  let rust ← (← getArr j "rust").toList.mapM fun st => do
    let top ← getNat st "top"
    let ev ← (← getArr st "isBound").toList.mapM fun e => do
      let (v, b) ← pair e; pure (v, (← b.getBool?))
    pure (top, ev)
  let mut stack : List Nat := [0]
  let mut bad : Option String := none
  for ((v, b), (top, ev)) in ops.zip rust do
    let (s', evs) := X3D.setBind stack v b
    stack := s'
    let sorted := fun (l : List (Nat × Bool)) => (l.map fun (a, c) => (a, if c then 1 else 0)).mergeSort
      fun x y => x.1 < y.1 || (x.1 == y.1 && x.2 ≤ y.2)
    -- x3d-scene's `bound_viewpoint()` answers 0 when nothing is bound, so an empty
    -- Lean stack matches any reported top; the events must still agree.
    if (s'.head?.isSome && s'.head? != some top) || sorted evs != sorted ev then
      if bad.isNone then bad := some s!"bind {j.compress}: after {(v, b)} lean stack {s'} events {evs}"
  pure bad

def main (args : List String) : IO UInt32 := do
  let path := args.headD "/tmp/oracle_cases.json"
  let txt ← IO.FS.readFile path
  let cases ← IO.ofExcept (Json.parse txt >>= Json.getArr?)
  let mut nc := 0; let mut nb := 0; let mut fails : Array String := #[]
  for c in cases do
    let kind ← IO.ofExcept (c.getObjValAs? String "kind")
    let r ← IO.ofExcept (if kind == "cascade" then checkCascade c else checkBind c)
    if kind == "cascade" then nc := nc + 1 else nb := nb + 1
    if let some m := r then fails := fails.push m
  IO.println s!"x3d-oracle: {nc} cascade cases, {nb} bind cases, {fails.size} disagreements"
  for f in fails.toList.take 10 do IO.println s!"  {f}"
  return (if fails.isEmpty then 0 else 1)
