/-!
# x3d.wgpu — first Lean proof of concept
Two rules from ISO/IEC 19775-1 that the 12 Dec audit found broken in code
(silently dropped ROUTE events; `set_bind` doing nothing), stated and proved
over a small executable model. Lean core only (no Mathlib).
-/

namespace X3D

/-- A ROUTE from one field to another. Field ids are plain numbers here. -/
structure Route where
  src : Nat
  dst : Nat
deriving DecidableEq, Repr

/-- The result of one timestamp's event cascade (19775-1 4.4.8.3). -/
structure Cascade where
  fired     : List Route   -- in firing order
  remaining : List Route   -- ROUTEs that did not fire this timestamp
  events    : List Nat     -- every field that holds an event this timestamp
deriving Repr

/-- One timestamp of the cascade. A ROUTE fires when its source field holds an
event, and fires at most once per timestamp: it leaves `remaining` when it fires.
That rule is what makes loops end. -/
def cascade (remaining : List Route) (events : List Nat) (fired : List Route) : Cascade :=
  match h : remaining.find? (fun r => events.contains r.src) with
  | none => ⟨fired.reverse, remaining, events⟩
  | some r =>
    have : (remaining.erase r).length < remaining.length := by
      have hm := List.mem_of_find?_eq_some h
      rw [List.length_erase_of_mem hm]
      have := List.length_pos_of_mem hm
      omega
    cascade (remaining.erase r) (r.dst :: events) (r :: fired)
termination_by remaining.length

/-- **Termination with a budget.** Every cascade ends (Lean accepted the
definition), and fired + not-fired accounts for every ROUTE exactly once. -/
theorem cascade_accounts (rem : List Route) (ev : List Nat) (f : List Route) :
    (cascade rem ev f).fired.length + (cascade rem ev f).remaining.length
      = rem.length + f.length := by
  fun_induction cascade rem ev f with
  | case1 rem ev f h => simp; omega
  | case2 rem ev f r h _ ih =>
    rw [ih, List.length_erase_of_mem (List.mem_of_find?_eq_some h)]
    have := List.length_pos_of_mem (List.mem_of_find?_eq_some h)
    simp; omega

/-- Corollary: one timestamp fires at most as many events as there are ROUTEs,
even when the ROUTE graph has cycles. -/
theorem fired_le_routes (routes : List Route) (ev : List Nat) :
    (cascade routes ev []).fired.length ≤ routes.length := by
  have := cascade_accounts routes ev []
  simp at this; omega

/-- **No silent drops.** When the cascade stops, no ROUTE that did not fire has
an event waiting at its source. (The audit's bug class: ROUTEs accepted, counted,
and their events dropped.) -/
theorem quiescent (rem : List Route) (ev : List Nat) (f : List Route) :
    ∀ r ∈ (cascade rem ev f).remaining,
      (cascade rem ev f).events.contains r.src = false := by
  fun_induction cascade rem ev f with
  | case1 rem ev f h =>
    intro r hr
    have := List.find?_eq_none.mp h r hr
    simpa using this
  | case2 rem ev f r h _ ih => exact ih

/-- **Events are never retracted** within a timestamp. -/
theorem events_grow (rem : List Route) (ev : List Nat) (f : List Route) :
    ∀ x ∈ ev, x ∈ (cascade rem ev f).events := by
  fun_induction cascade rem ev f with
  | case1 => intro x hx; exact hx
  | case2 rem ev f r h _ ih => intro x hx; exact ih x (List.mem_cons_of_mem _ hx)

/-! ## Viewpoint binding stack (19775-1 7.2.2) -/

/-- `set_bind TRUE`: the node moves to the top of the stack. -/
def bindTrue (s : List Nat) (n : Nat) : List Nat := n :: s.erase n
/-- `set_bind FALSE`: the node leaves the stack; the next one becomes bound. -/
def bindFalse (s : List Nat) (n : Nat) : List Nat := s.erase n
/-- The bound node is the top of the stack. -/
def bound (s : List Nat) : Option Nat := s.head?

/-- A node is never on the stack twice, whatever sequence of binds arrives. -/
theorem bindTrue_nodup {s : List Nat} (h : s.Nodup) (n : Nat) : (bindTrue s n).Nodup := by
  unfold bindTrue
  exact List.nodup_cons.mpr ⟨h.not_mem_erase, h.erase n⟩

theorem bindFalse_nodup {s : List Nat} (h : s.Nodup) (n : Nat) : (bindFalse s n).Nodup :=
  h.erase n

/-- After `set_bind TRUE` the node is the bound one. -/
theorem bindTrue_bound (s : List Nat) (n : Nat) : bound (bindTrue s n) = some n := rfl

/-- Binding the node that is already bound changes nothing, so no spurious
`isBound` / `bindTime` events. -/
theorem bindTrue_idem {s : List Nat} {n : Nat} (hb : bound s = some n) :
    bindTrue s n = s := by
  cases s with
  | nil => simp [bound] at hb
  | cons a t =>
    simp [bound] at hb; subst hb
    simp [bindTrue]

/-- Unbinding a node that is not bound leaves the bound node in place. -/
theorem bindFalse_keeps_top {s : List Nat} {n m : Nat}
    (hb : bound s = some m) (hne : n ≠ m) : bound (bindFalse s n) = some m := by
  cases s with
  | nil => simp [bound] at hb
  | cons a t =>
    simp [bound] at hb; subst hb
    simp [bindFalse, bound, Ne.symm hne]

/-! ## Field constraints as types (from X3DUOM `minInclusive` / `maxInclusive`) -/

/-- `Material.transparency`: SFFloat, inputOutput, [0,1]. A generator would
emit one of these per constrained field in X3DUOM. The value carries its proof. -/
structure Unit01 where
  val : Float
  ok  : (0 : Float) ≤ val ∧ val ≤ 1

/-- The only way in from a parsed number. NaN fails both comparisons, so a NaN
transparency can never become a `Unit01` (the second pass's NaN bug class). -/
def Unit01.parse? (x : Float) : Option Unit01 :=
  if h : (0 : Float) ≤ x ∧ x ≤ 1 then some ⟨x, h⟩ else none

theorem Unit01.parse?_sound {x : Float} {u : Unit01} (h : Unit01.parse? x = some u) :
    u.val = x := by
  unfold Unit01.parse? at h
  split at h <;> simp_all
  cases h; rfl

/-! ## Executable: the same model runs as a test oracle -/

/-- A cycle: A.out → B.in → B.out → A.in → A.out (fields 0..3). -/
def loopScene : List Route :=
  [⟨0, 1⟩, ⟨1, 2⟩, ⟨2, 3⟩, ⟨3, 0⟩]

#eval (cascade loopScene [0] []).fired.length   -- 4: every ROUTE once, then stop
#eval (cascade loopScene [0] []).fired

#eval ((Unit01.parse? (0.0/0.0)).map (·.val))   -- none: NaN refused
#eval ((Unit01.parse? 0.25).map (·.val))        -- some 0.25

#print axioms quiescent
#print axioms cascade_accounts
#print axioms bindTrue_nodup

end X3D
