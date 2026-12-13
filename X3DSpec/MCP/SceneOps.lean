/-!
# x3d_mcp's scene editor (`x3d_utils/scene.py`, `SceneManager`)

An MCP client builds a scene one call at a time: `create_node`, `def_node`, `use_node`,
`add_child`, `add_route`, `remove_node`. Each call is a step on a small state. The
property every step should keep is **closure**: every name a ROUTE or a USE mentions is
DEF'd in the scene (ISO/IEC 19776-1 4.3.3 and 19775-1 4.4.8.2). A second is that the
parent relation has no cycle.

`removeNodeNow` and `defNodeNow` are the editor as it is at x3d_mcp 2537b00. The
counterexamples below are concrete scenes the kernel evaluates; `tools/mcp_probe.py` runs
the same steps through the real `SceneManager`. `removeNode` and `defNode` are the fix,
and closure is proved for every scene, not sampled.
-/
namespace X3DSpec.MCP

/-- Names and node ids are numbers; the proofs do not depend on what they spell. -/
structure Scene where
  nodes  : List Nat
  defs   : List (Nat × Nat)   -- (DEF name, node)
  routes : List (Nat × Nat)   -- (fromNode name, toNode name)
  uses   : List (Nat × Nat)   -- (USE node, DEF name)
  parent : List (Nat × Nat)   -- (child, parent)
  deriving DecidableEq, Repr

def Scene.names (s : Scene) : List Nat := s.defs.map (·.1)

/-- The node a DEF name stands for. -/
def Scene.resolve (s : Scene) (name : Nat) : Option Nat := (s.defs.find? (·.1 == name)).map (·.2)

/-- Every name a ROUTE or a USE mentions is DEF'd. -/
def Closed (s : Scene) : Prop :=
  (∀ r ∈ s.routes, r.1 ∈ s.names ∧ r.2 ∈ s.names) ∧ (∀ u ∈ s.uses, u.2 ∈ s.names)

instance (s : Scene) : Decidable (Closed s) := by unfold Closed; infer_instance

/-! ## The editor as it is -/

/-- `remove_node`: drops the node, its DEF and its parent links. ROUTEs and USEs stay. -/
def removeNodeNow (s : Scene) (n : Nat) : Scene :=
  { s with nodes := s.nodes.filter (· != n), defs := s.defs.filter (·.2 != n),
           parent := s.parent.filter (fun p => p.1 != n && p.2 != n) }

/-- `def_node`: refuses a name in use; otherwise replaces the node's old name. ROUTEs and
USEs that spell the old name are left as they were. -/
def defNodeNow (s : Scene) (n name : Nat) : Option Scene :=
  if name ∈ s.names then none
  else some { s with defs := (name, n) :: s.defs.filter (·.2 != n) }

/-- `add_child`: moves the child under the parent, with no check on cycles. -/
def addChildNow (s : Scene) (p c : Nat) : Scene :=
  { s with parent := (c, p) :: s.parent.filter (·.1 != c) }

/-- The ancestors of `n`, following parent links at most `fuel` times. -/
def ancestors (s : Scene) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel + 1, n => match s.parent.find? (·.1 == n) with
    | none => []
    | some (_, p) => p :: ancestors s fuel p

def Acyclic (s : Scene) : Prop := ∀ n ∈ s.nodes, n ∉ ancestors s (s.nodes.length + 1) n
instance (s : Scene) : Decidable (Acyclic s) := by unfold Acyclic; infer_instance

/-! ## Counterexamples, evaluated by the kernel -/

/-- Clock(0) → Mover(1) → Box1(2): two ROUTEs. Names: Clock=10, Mover=11, Box1=12. -/
def animated : Scene :=
  { nodes := [0, 1, 2], defs := [(10, 0), (11, 1), (12, 2)],
    routes := [(10, 11), (11, 12)], uses := [], parent := [] }

theorem animated_closed : Closed animated := by decide

/-- Removing a node a ROUTE points at leaves the ROUTE behind. -/
theorem remove_breaks_closure : ¬ Closed (removeNodeNow animated 2) := by decide

/-- Worse: the freed name can be given to a new node (3), and the stale ROUTE now drives
it. The scene is closed again, so no validator can see that the ROUTE changed target. -/
theorem remove_then_reuse_retargets :
    (defNodeNow (removeNodeNow animated 2) 3 12).map (fun s => decide (Closed s)) = some true ∧
    animated.resolve 12 = some 2 ∧
    ((defNodeNow (removeNodeNow animated 2) 3 12).bind (·.resolve 12)) = some 3 := by
  decide

/-- Renaming a DEF that a ROUTE uses leaves the ROUTE on the old name. -/
theorem rename_breaks_closure :
    (defNodeNow animated 0 20).map (fun s => decide (Closed s)) = some false := by decide

/-- A Shape (0) DEF'd as S (10) with a USE copy (1) of it. -/
def shared : Scene :=
  { nodes := [0, 1], defs := [(10, 0)], routes := [], uses := [(1, 10)], parent := [] }

theorem remove_leaves_dangling_use : Closed shared ∧ ¬ Closed (removeNodeNow shared 0) := by decide

/-- Two Groups (0, 1); 1 is inside 0. Putting 0 inside 1 is accepted, and so is putting a
node inside itself. Neither has a root any more, so the serialiser writes neither. -/
def nested : Scene := { nodes := [0, 1], defs := [], routes := [], uses := [], parent := [(1, 0)] }

theorem add_child_makes_cycle : Acyclic nested ∧ ¬ Acyclic (addChildNow nested 1 0) := by decide
theorem add_child_self : ¬ Acyclic (addChildNow nested 0 0) := by decide

/-! ## The fix, proved for every scene -/

/-- The names DEF'd on node `n`. -/
def Scene.namesOf (s : Scene) (n : Nat) : List Nat := (s.defs.filter (·.2 == n)).map (·.1)

/-- `remove_node`, fixed: refused while a USE copies the node; otherwise its ROUTEs go with
it. The caller is told which ROUTEs were dropped (`droppedRoutes`). -/
def removeNode (s : Scene) (n : Nat) : Option Scene :=
  if s.uses.any (fun u => u.2 ∈ s.namesOf n) then none
  else some { removeNodeNow s n with
              routes := s.routes.filter (fun r => r.1 ∉ s.namesOf n && r.2 ∉ s.namesOf n) }

def droppedRoutes (s : Scene) (n : Nat) : List (Nat × Nat) :=
  s.routes.filter (fun r => r.1 ∈ s.namesOf n || r.2 ∈ s.namesOf n)

/-- Old names of node `n` become `name`; other names are kept. -/
def rename (s : Scene) (n name x : Nat) : Nat := if x ∈ s.namesOf n then name else x

/-- `def_node`, fixed: a rename rewrites the ROUTEs and USEs that spelled the old name. -/
def defNode (s : Scene) (n name : Nat) : Option Scene :=
  if name ∈ s.names then none
  else
    some { s with defs := (name, n) :: s.defs.filter (·.2 != n),
                  routes := s.routes.map (fun r => (rename s n name r.1, rename s n name r.2)),
                  uses := s.uses.map (fun u => (u.1, rename s n name u.2)) }

/-- `add_route` (already refuses an endpoint with no DEF). -/
def addRoute (s : Scene) (a b : Nat) : Option Scene :=
  if a ∈ s.names ∧ b ∈ s.names then some { s with routes := (a, b) :: s.routes } else none

/-- `use_node` (already refuses an unknown name). -/
def useNode (s : Scene) (u name : Nat) : Option Scene :=
  if name ∈ s.names then some { s with nodes := u :: s.nodes, uses := (u, name) :: s.uses }
  else none

/-- A name survives removing node `n` unless it was one of `n`'s. -/
theorem mem_names_remove {s : Scene} {n x : Nat} (hx : x ∈ s.names) (hg : x ∉ s.namesOf n) :
    x ∈ (removeNodeNow s n).names := by
  simp only [Scene.names, Scene.namesOf, removeNodeNow, List.mem_map, List.mem_filter] at *
  obtain ⟨p, hp, rfl⟩ := hx
  refine ⟨p, ⟨hp, ?_⟩, rfl⟩
  by_cases h : p.2 = n
  · exact absurd ⟨p, ⟨hp, by simp [h]⟩, rfl⟩ hg
  · simp [h]

theorem removeNode_closed {s s' : Scene} {n : Nat} (hc : Closed s)
    (h : removeNode s n = some s') : Closed s' := by
  unfold removeNode at h
  split at h
  · contradiction
  · rename_i hu
    cases h
    refine ⟨fun r hr => ?_, fun u hu' => ?_⟩
    · simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hr
      exact ⟨mem_names_remove (hc.1 r hr.1).1 hr.2.1, mem_names_remove (hc.1 r hr.1).2 hr.2.2⟩
    · have hg : u.2 ∉ s.namesOf n := fun hm => hu (List.any_eq_true.2 ⟨u, hu', by simpa using hm⟩)
      exact mem_names_remove (hc.2 u hu') hg

/-- What `removeNode` dropped is exactly the ROUTEs that touched the node. -/
theorem removeNode_receipt {s s' : Scene} {n : Nat} (h : removeNode s n = some s') :
    ∀ r ∈ s.routes, r ∈ s'.routes ∨ r ∈ droppedRoutes s n := by
  intro r hr
  unfold removeNode at h; split at h
  · contradiction
  · cases h
    by_cases h1 : r.1 ∈ s.namesOf n
    · exact Or.inr (by simp [droppedRoutes, hr, h1])
    by_cases h2 : r.2 ∈ s.namesOf n
    · exact Or.inr (by simp [droppedRoutes, hr, h2])
    · exact Or.inl (by simp [hr, h1, h2])

theorem defNode_closed {s s' : Scene} {n name : Nat} (hc : Closed s)
    (h : defNode s n name = some s') : Closed s' := by
  unfold defNode at h
  split at h
  · contradiction
  · cases h
    have key : ∀ x ∈ s.names, rename s n name x ∈
        ((name, n) :: s.defs.filter (·.2 != n)).map (·.1) := by
      intro x hx
      unfold rename; split
      · simp
      · rename_i hg
        simp only [Scene.names, List.mem_map] at hx
        obtain ⟨p, hp, rfl⟩ := hx
        refine List.mem_cons_of_mem _ (List.mem_map.2 ⟨p, List.mem_filter.2 ⟨hp, ?_⟩, rfl⟩)
        by_cases hpn : p.2 = n
        · exact absurd (List.mem_map.2 ⟨p, List.mem_filter.2 ⟨hp, by simp [hpn]⟩, rfl⟩) hg
        · simp [hpn]
    refine ⟨fun r hr => ?_, fun u hu => ?_⟩
    · simp only [List.mem_map] at hr
      obtain ⟨q, hq, rfl⟩ := hr
      exact ⟨key _ (hc.1 q hq).1, key _ (hc.1 q hq).2⟩
    · simp only [List.mem_map] at hu
      obtain ⟨q, hq, rfl⟩ := hu
      exact key _ (hc.2 q hq)

theorem addRoute_closed {s s' : Scene} {a b : Nat} (hc : Closed s)
    (h : addRoute s a b = some s') : Closed s' := by
  unfold addRoute at h; split at h
  · rename_i hab; cases h
    refine ⟨fun r hr => ?_, hc.2⟩
    rcases List.mem_cons.1 hr with rfl | hr
    · exact hab
    · exact hc.1 r hr
  · contradiction

theorem useNode_closed {s s' : Scene} {u name : Nat} (hc : Closed s)
    (h : useNode s u name = some s') : Closed s' := by
  unfold useNode at h; split at h
  · rename_i hn; cases h
    refine ⟨hc.1, fun v hv => ?_⟩
    rcases List.mem_cons.1 hv with rfl | hv
    · exact hn
    · exact hc.2 v hv
  · contradiction

/-- The fixed `remove_node` on the scene that broke the old one: Box1's ROUTE goes with it,
and the scene stays closed. -/
theorem fixed_remove_on_animated :
    (removeNode animated 2).map (fun s => (decide (Closed s), s.routes)) = some (true, [(10, 11)]) := by
  decide

/-- The fixed `remove_node` refuses to strand a USE. -/
theorem fixed_remove_refuses_shared : removeNode shared 0 = none := by decide

end X3DSpec.MCP
