/-!
# The event cascade (ISO/IEC 19775-1 4.4.8.3)

Within one timestamp, an event at a field travels along every ROUTE from it,
and each ROUTE fires at most once (that rule ends loops). The spec leaves the
order of firing open. This file proves what does and does not depend on it.
-/

namespace X3D

structure Route where
  src : Nat
  dst : Nat
deriving DecidableEq, Repr

/-- A cascade in progress: ROUTEs that may still fire, fields that hold an event,
and ROUTEs already fired (latest first). -/
structure State where
  remaining : List Route
  events    : List Nat
  fired     : List Route
deriving Repr

/-- One step, in **any** order the implementation likes: fire some ROUTE whose
source holds an event. -/
inductive Step : State → State → Prop
  | fire {s : State} (r : Route) (hr : r ∈ s.remaining) (hs : r.src ∈ s.events) :
      Step s ⟨s.remaining.erase r, r.dst :: s.events, r :: s.fired⟩

/-- Zero or more steps. -/
inductive Run : State → State → Prop
  | refl (s : State) : Run s s
  | step {s t u : State} : Step s t → Run t u → Run s u

def Terminal (s : State) : Prop := ∀ r ∈ s.remaining, r.src ∉ s.events

/-- The fields an event can reach: the order-free meaning of a cascade. -/
inductive Reach (routes : List Route) (ev : List Nat) : Nat → Prop
  | start {x} : x ∈ ev → Reach routes ev x
  | along {r : Route} : r ∈ routes → Reach routes ev r.src → Reach routes ev r.dst

def init (routes : List Route) (ev : List Nat) : State := ⟨routes, ev, []⟩

/-! ## Every order terminates -/

theorem Step.shrinks {s t : State} (h : Step s t) : t.remaining.length < s.remaining.length := by
  cases h with
  | fire r hr _ =>
    simp only [List.length_erase_of_mem hr]
    have := List.length_pos_of_mem hr
    omega

/-- However the ROUTEs are scheduled, a run takes at most one step per ROUTE. [19775-1 4.4.8.3] -/
theorem Run.steps_le : ∀ {s u : State}, Run s u → u.remaining.length ≤ s.remaining.length
  | _, _, .refl _ => Nat.le_refl _
  | _, _, .step h r => Nat.le_trans (Run.steps_le r) (Nat.le_of_lt h.shrinks)

/-! ## Invariants of any run -/

structure Inv (routes : List Route) (ev : List Nat) (s : State) : Prop where
  sound    : ∀ x ∈ s.events, Reach routes ev x
  sub      : ∀ r ∈ s.remaining, r ∈ routes
  grow     : ∀ x ∈ ev, x ∈ s.events
  delivers : ∀ r ∈ routes, r ∈ s.remaining ∨ r.dst ∈ s.events
  srcs     : ∀ r ∈ routes, r ∈ s.remaining ∨ r.src ∈ s.events

theorem Inv.init (routes : List Route) (ev : List Nat) : Inv routes ev (init routes ev) where
  sound _ h := .start h
  sub _ h := h
  grow _ h := h
  delivers _ h := .inl h
  srcs _ h := .inl h

theorem Inv.step {routes ev} {s t : State} (i : Inv routes ev s) (h : Step s t) : Inv routes ev t := by
  cases h with
  | fire r hr hs =>
    constructor
    · intro x hx
      cases List.mem_cons.mp hx with
      | inl e => subst e; exact .along (i.sub r hr) (i.sound _ hs)
      | inr hx => exact i.sound x hx
    · intro q hq; exact i.sub q (List.mem_of_mem_erase hq)
    · intro x hx; exact List.mem_cons_of_mem _ (i.grow x hx)
    · intro q hq
      by_cases e : q = r
      · subst e; exact .inr (List.mem_cons_self ..)
      · cases i.delivers q hq with
        | inl m => exact .inl ((List.mem_erase_of_ne e).mpr m)
        | inr m => exact .inr (List.mem_cons_of_mem _ m)
    · intro q hq
      by_cases e : q = r
      · subst e; exact .inr (List.mem_cons_of_mem _ hs)
      · cases i.srcs q hq with
        | inl m => exact .inl ((List.mem_erase_of_ne e).mpr m)
        | inr m => exact .inr (List.mem_cons_of_mem _ m)

theorem Inv.run {routes ev} : ∀ {s u : State}, Inv routes ev s → Run s u → Inv routes ev u
  | _, _, i, .refl _ => i
  | _, _, i, .step h r => Inv.run (i.step h) r

/-! ## H3: order independence of *which* fields get an event -/

/-- **Order independence.** Every run that stops, whatever order it fired the
ROUTEs in, ends with exactly the reachable fields holding an event. [19775-1 4.4.8.3] -/
theorem terminal_events_eq_reach {routes ev} {s : State}
    (r : Run (init routes ev) s) (t : Terminal s) :
    ∀ x, x ∈ s.events ↔ Reach routes ev x := by
  have i := (Inv.init routes ev).run r
  intro x
  constructor
  · exact i.sound x
  · intro h
    induction h with
    | start hx => exact i.grow _ hx
    | @along q hq _ ih =>
      cases i.delivers q hq with
      | inl m => exact absurd ih (t q m)
      | inr m => exact m

/-- And which ROUTEs fired: exactly those whose source is reachable. [19775-1 4.4.8.3] -/
theorem terminal_fired_iff {routes ev} {s : State}
    (r : Run (init routes ev) s) (t : Terminal s) :
    ∀ q ∈ routes, q ∈ s.remaining ↔ ¬ Reach routes ev q.src := by
  have i := (Inv.init routes ev).run r
  intro q hq
  constructor
  · intro m hr; exact t q m ((terminal_events_eq_reach r t _).mpr hr)
  · intro hn
    cases i.srcs q hq with
    | inl m => exact m
    | inr m => exact absurd (i.sound _ m) hn

/-! ## The deterministic cascade the oracle runs is one of those runs -/

/-- Fire the first ROUTE (in scene order) whose source holds an event; repeat. -/
def cascade (s : State) : State :=
  match h : s.remaining.find? (fun r => s.events.contains r.src) with
  | none => s
  | some r =>
    have : (s.remaining.erase r).length < s.remaining.length := by
      have hm := List.mem_of_find?_eq_some h
      rw [List.length_erase_of_mem hm]; have := List.length_pos_of_mem hm; omega
    cascade ⟨s.remaining.erase r, r.dst :: s.events, r :: s.fired⟩
termination_by s.remaining.length

theorem cascade_run (s : State) : Run s (cascade s) := by
  fun_induction cascade s with
  | case1 => exact .refl _
  | case2 s r h _ ih =>
    have hm := List.mem_of_find?_eq_some h
    have hs : r.src ∈ s.events := by simpa using List.find?_some h
    exact .step (.fire r hm hs) ih

theorem cascade_terminal (s : State) : Terminal (cascade s) := by
  fun_induction cascade s with
  | case1 s h => intro r hr hs; have := List.find?_eq_none.mp h r hr; simp_all
  | case2 => assumption

/-- The oracle's answer is the order-free one. [19775-1 4.4.8.3] -/
theorem cascade_events (routes : List Route) (ev : List Nat) (x : Nat) :
    x ∈ (cascade (init routes ev)).events ↔ Reach routes ev x :=
  terminal_events_eq_reach (cascade_run _) (cascade_terminal _) x

/-- H1 again, now for any scheduler: at most one firing per ROUTE. [19775-1 4.4.8.3] -/
theorem fired_le_routes (routes : List Route) (ev : List Nat) :
    (cascade (init routes ev)).fired.length ≤ routes.length := by
  have key : ∀ s, (cascade s).fired.length + (cascade s).remaining.length
      = s.fired.length + s.remaining.length := by
    intro s
    fun_induction cascade s with
    | case1 => rfl
    | case2 s r h _ ih =>
      rw [ih]; simp [List.length_erase_of_mem (List.mem_of_find?_eq_some h)]
      have := List.length_pos_of_mem (List.mem_of_find?_eq_some h); omega
  have := key (init routes ev); simp only [init, List.length_nil] at this ⊢; omega

/-! ## …but not *what value* a fan-in field ends with -/

/-- The same cascade with values: a ROUTE carries its source's latest value. -/
structure VState where
  remaining : List Route
  events    : List (Nat × Int)   -- (field, value), latest first
deriving Repr, DecidableEq

def VState.val (s : VState) (f : Nat) : Option Int := (s.events.find? (·.1 == f)).map (·.2)

inductive VStep : VState → VState → Prop
  | fire {s : VState} (r : Route) (v : Int) (hr : r ∈ s.remaining) (hv : s.val r.src = some v) :
      VStep s ⟨s.remaining.erase r, (r.dst, v) :: s.events⟩

def VTerminal (s : VState) : Prop := ∀ r ∈ s.remaining, s.val r.src = none

/-- Two ROUTEs into one field (`A.out → C.in`, `B.out → C.in`), with A and B both
sending in the same timestamp. -/
def fanIn : VState := ⟨[⟨0, 2⟩, ⟨1, 2⟩], [(0, 10), (1, 20)]⟩

/-- **Fan-in is order-dependent.** Two legal schedules of the same timestamp
leave field C with different values. 19775-1 leaves the order open, so two
conforming browsers can disagree here, and a test that expects one value is
testing the browser, not the standard. [19775-1 4.4.8.3] -/
theorem fan_in_order_dependent :
    ∃ s₁ s₂ : VState,
      VStep fanIn s₁ ∧ VStep s₁ ⟨[], (2, 20) :: s₁.events⟩ ∧
      VStep fanIn s₂ ∧ VStep s₂ ⟨[], (2, 10) :: s₂.events⟩ ∧
      (VState.mk [] ((2, 20) :: s₁.events)).val 2 ≠ (VState.mk [] ((2, 10) :: s₂.events)).val 2 := by
  refine ⟨⟨[⟨1, 2⟩], [(2, 10), (0, 10), (1, 20)]⟩, ⟨[⟨0, 2⟩], [(2, 20), (0, 10), (1, 20)]⟩,
    ?_, ?_, ?_, ?_, by decide⟩
  · exact VStep.fire ⟨0, 2⟩ 10 (by decide) (by decide)
  · exact VStep.fire ⟨1, 2⟩ 20 (by decide) (by decide)
  · exact VStep.fire ⟨1, 2⟩ 20 (by decide) (by decide)
  · exact VStep.fire ⟨0, 2⟩ 10 (by decide) (by decide)

end X3D
