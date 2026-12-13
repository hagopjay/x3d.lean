/-!
# TimeSensor timing (ISO/IEC 19775-1 8.2.4, 8.4.1)

Time is counted in integer ticks here, so every statement is exact; the Rust
code uses f64 seconds, which the property tests compare against this model.
-/

namespace X3D.Time

/-- Paused time before `now` for one pause from `p` to `r` (`p ≤ r`). -/
def pausedBy (p r now : Nat) : Nat := min r now - min p now

/-- `elapsedTime`: time since `start`, minus paused time (8.4.1 as the audit fixed it). -/
def elapsed (start p r now : Nat) : Nat := (now - start) - pausedBy p r now

/-- `elapsedTime` never goes backwards. [19775-1 8.4.1] -/
theorem elapsed_mono {start p r a b : Nat} (hpr : p ≤ r) (hsp : start ≤ p) (hab : a ≤ b) :
    elapsed start p r a ≤ elapsed start p r b := by
  unfold elapsed pausedBy; omega

/-- While paused, `elapsedTime` stands still. [19775-1 8.4.1] -/
theorem elapsed_frozen {start p r a b : Nat} (hsp : start ≤ p) (ha : p ≤ a) (hab : a ≤ b) (hb : b ≤ r) :
    elapsed start p r a = elapsed start p r b := by
  unfold elapsed pausedBy; omega

/-- After resuming it runs at full speed again, offset by the whole pause. [19775-1 8.4.1] -/
theorem elapsed_after {start p r now : Nat} (hsp : start ≤ p) (hpr : p ≤ r) (h : r ≤ now) :
    elapsed start p r now = now - start - (r - p) := by
  unfold elapsed pausedBy; omega

/-- `fraction_changed` as an exact ratio `num / cycle`: 0 at the start, then in
each cycle through (0, 1] (8.4.1). -/
def fracNum (cycle e : Nat) : Nat := if e = 0 then 0 else (e - 1) % cycle + 1

/-- The fraction stays in [0, 1]. [19775-1 8.4.1] -/
theorem frac_le_one {cycle e : Nat} (hc : 0 < cycle) : fracNum cycle e ≤ cycle := by
  unfold fracNum; split
  · omega
  · have := Nat.mod_lt (e - 1) hc; omega

/-- After the start it is never 0. [19775-1 8.4.1] -/
theorem frac_pos {cycle e : Nat} (he : 0 < e) : 0 < fracNum cycle e := by
  unfold fracNum; split <;> omega

/-- It is exactly 1 at the end of each cycle, and only there. [19775-1 8.4.1] -/
theorem frac_eq_one_iff {cycle e : Nat} (hc : 0 < cycle) (he : 0 < e) :
    fracNum cycle e = cycle ↔ e % cycle = 0 := by
  unfold fracNum
  have he0 : e ≠ 0 := by omega
  simp only [he0, ite_false]
  have h1 := Nat.mod_lt (e - 1) hc
  constructor
  · intro h
    have : (e - 1) % cycle = cycle - 1 := by omega
    have := Nat.div_add_mod (e - 1) cycle
    have key : e = cycle * ((e - 1) / cycle + 1) := by
      rw [Nat.mul_add, Nat.mul_one]; omega
    rw [key]; exact Nat.mul_mod_right _ _
  · intro h
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h
    have hk1 : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · subst h0; simp at hk; omega
      · exact h0
    have : e - 1 = cycle * (k - 1) + (cycle - 1) := by
      rw [hk]; cases k with
      | zero => omega
      | succ k => rw [Nat.mul_succ]; simp; omega
    rw [this, Nat.mul_add_mod]
    rw [Nat.mod_eq_of_lt (by omega)]; omega

/-- A looping sensor repeats: one cycle later, the same fraction. [19775-1 8.4.1] -/
theorem frac_periodic {cycle e : Nat} (hc : 0 < cycle) (he : 0 < e) :
    fracNum cycle (e + cycle) = fracNum cycle e := by
  unfold fracNum
  have he0 : e ≠ 0 := by omega
  have he1 : e + cycle ≠ 0 := by omega
  simp only [he0, he1, ite_false]
  have : e + cycle - 1 = (e - 1) + cycle := by omega
  rw [this, Nat.add_mod_right]

end X3D.Time
