/-!
# Binding stacks (ISO/IEC 19775-1 7.2.2), once for all seven bindable nodes

Viewpoint, OrthoViewpoint, GeoViewpoint, NavigationInfo, Background,
TextureBackground and Fog share one rule. `X3D.Schema.bindables_are` checks that
those are the nodes with `set_bind`; this file proves the rule once, generically.
-/

namespace X3D

variable {α : Type} [DecidableEq α]

/-- The `isBound` events for a change of top from `old` to `new`. -/
def boundEvents (old new : Option α) : List (α × Bool) :=
  if old = new then [] else old.toList.map (·, false) ++ new.toList.map (·, true)

/-- What a `set_bind` event does to a stack (top first), and the `isBound`
events it sends: (node, value). -/
def setBind (s : List α) (n : α) (b : Bool) : List α × List (α × Bool) :=
  let s' := if b then n :: s.erase n else s.erase n
  (s', boundEvents s.head? s'.head?)

/-- [19775-1 7.2.2] -/
theorem setBind_nodup {s : List α} (h : s.Nodup) (n : α) (b : Bool) : (setBind s n b).1.Nodup := by
  unfold setBind; cases b
  · exact h.erase n
  · exact List.nodup_cons.mpr ⟨h.not_mem_erase, h.erase n⟩

/-- After `set_bind TRUE` the node is bound. [19775-1 7.2.2] -/
theorem setBind_true_top (s : List α) (n : α) : (setBind s n true).1.head? = some n := rfl

/-- No change of bound node, no events. A change: at most one `isBound FALSE`,
to the old top, and at most one `isBound TRUE`, to the new top. [19775-1 7.2.2] -/
theorem boundEvents_spec (old new : Option α) :
    (boundEvents old new = [] ↔ old = new) ∧ (boundEvents old new).length ≤ 2 ∧
    (∀ m, (m, true) ∈ boundEvents old new → new = some m) ∧
    (∀ m, (m, false) ∈ boundEvents old new → old = some m) := by
  unfold boundEvents
  cases old <;> cases new <;> simp_all <;> (try split) <;> simp_all <;> (try intro h; simp_all)

/-- [19775-1 7.2.2] -/
theorem setBind_events (s : List α) (n : α) (b : Bool) :
    let r := setBind s n b
    (r.2 = [] ↔ s.head? = r.1.head?) ∧ r.2.length ≤ 2 ∧
    (∀ m, (m, true) ∈ r.2 → r.1.head? = some m) ∧
    (∀ m, (m, false) ∈ r.2 → s.head? = some m) :=
  boundEvents_spec _ _

/-- Binding the bound node again sends nothing (the audit's "binding it again changes nothing"). [19775-1 7.2.2] -/
theorem setBind_rebind {s : List α} {n : α} (hb : s.head? = some n) :
    setBind s n true = (s, []) := by
  cases s with
  | nil => simp at hb
  | cons a t => simp at hb; subst hb; simp [setBind, boundEvents]

/-- Unbinding a node that is not on top changes nothing anyone can see. [19775-1 7.2.2] -/
theorem setBind_false_below {s : List α} {n m : α} (hb : s.head? = some m) (hne : n ≠ m) :
    (setBind s n false).1.head? = some m ∧ (setBind s n false).2 = [] := by
  cases s with
  | nil => simp at hb
  | cons a t =>
    simp at hb; subst hb
    simp [setBind, boundEvents, Ne.symm hne]

/-! ## Executable: replay a list of `set_bind` events -/

def replay (s : List α) : List (α × Bool) → List α × List (α × Bool)
  | [] => (s, [])
  | (n, b) :: rest =>
    let (s', ev) := setBind s n b
    let (s'', ev') := replay s' rest
    (s'', ev ++ ev')

/-- [19775-1 7.2.2] -/
theorem replay_nodup {s : List α} (h : s.Nodup) : ∀ evs, (replay s evs).1.Nodup := by
  intro evs
  induction evs generalizing s with
  | nil => exact h
  | cons e rest ih => obtain ⟨n, b⟩ := e; exact ih (setBind_nodup h n b)

end X3D
