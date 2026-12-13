/-!
# Quaternions and rotation matrices, exactly

Over any commutative ring, so the identities hold for ℚ, for ℤ and for the
reals, and they are the identities glam's `Quat` relies on. `grind`'s ring
normaliser does every proof.
-/

namespace X3D.Math

variable {α : Type} [Lean.Grind.CommRing α]

structure Quat (α : Type) where
  w : α
  x : α
  y : α
  z : α

def Quat.mul (p q : Quat α) : Quat α :=
  ⟨p.w*q.w - p.x*q.x - p.y*q.y - p.z*q.z,
   p.w*q.x + p.x*q.w + p.y*q.z - p.z*q.y,
   p.w*q.y - p.x*q.z + p.y*q.w + p.z*q.x,
   p.w*q.z + p.x*q.y - p.y*q.x + p.z*q.w⟩

def Quat.conj (q : Quat α) : Quat α := ⟨q.w, -q.x, -q.y, -q.z⟩
def Quat.neg (q : Quat α) : Quat α := ⟨-q.w, -q.x, -q.y, -q.z⟩
def Quat.norm2 (q : Quat α) : α := q.w*q.w + q.x*q.x + q.y*q.y + q.z*q.z
def Quat.dot (p q : Quat α) : α := p.w*q.w + p.x*q.x + p.y*q.y + p.z*q.z

/-- |pq|² = |p|²|q|² (Euler's four-square identity): products of unit quaternions stay unit. -/
theorem norm2_mul (p q : Quat α) : (p.mul q).norm2 = p.norm2 * q.norm2 := by
  simp only [Quat.mul, Quat.norm2]; grind

theorem mul_assoc (p q r : Quat α) : (p.mul q).mul r = p.mul (q.mul r) := by
  simp only [Quat.mul, Quat.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- The rotation matrix of q (homogeneous form, exact for any q; for a unit q it
is glam's `Mat3::from_quat`). Rows are indexed 0..2. -/
def rot (q : Quat α) : Fin 3 → Fin 3 → α
  | 0, 0 => q.w*q.w + q.x*q.x - q.y*q.y - q.z*q.z
  | 0, 1 => 2*(q.x*q.y - q.w*q.z)
  | 0, 2 => 2*(q.x*q.z + q.w*q.y)
  | 1, 0 => 2*(q.x*q.y + q.w*q.z)
  | 1, 1 => q.w*q.w - q.x*q.x + q.y*q.y - q.z*q.z
  | 1, 2 => 2*(q.y*q.z - q.w*q.x)
  | 2, 0 => 2*(q.x*q.z - q.w*q.y)
  | 2, 1 => 2*(q.y*q.z + q.w*q.x)
  | 2, 2 => q.w*q.w - q.x*q.x - q.y*q.y + q.z*q.z

theorem fin3_all {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i, P i
  | 0 => h0 | 1 => h1 | 2 => h2

/-- Split a statement about every entry of a 3×3 matrix into its nine entries. -/
macro "entries" : tactic => `(tactic| (
  refine fin3_all ?_ ?_ ?_ <;> refine fin3_all ?_ ?_ ?_))

def mmul (a b : Fin 3 → Fin 3 → α) : Fin 3 → Fin 3 → α :=
  fun i j => a i 0 * b 0 j + a i 1 * b 1 j + a i 2 * b 2 j

def transpose (a : Fin 3 → Fin 3 → α) : Fin 3 → Fin 3 → α := fun i j => a j i

/-- Composing rotations is multiplying quaternions: R(pq) = R(p)·R(q).
This is why the Transform stack may multiply quaternions instead of matrices. -/
theorem rot_mul (p q : Quat α) : ∀ i j : Fin 3, rot (p.mul q) i j = mmul (rot p) (rot q) i j := by
  entries <;> simp only [mmul, rot, Quat.mul] <;> grind

/-- R(q)·R(q)ᵀ = |q|⁴·I: a unit quaternion gives an orthogonal matrix. -/
theorem rot_orthogonal (q : Quat α) : ∀ i j : Fin 3, mmul (rot q) (transpose (rot q)) i j = if i = j then q.norm2 * q.norm2 else 0 := by
  entries <;> simp only [mmul, transpose, rot, Quat.norm2] <;> simp <;> grind

/-- R(q*) = R(q)ᵀ, so `scaleOrientation.inverse()` in `Trs::matrix` is the
transpose the spec's −SR stands for (for a unit q, q* = q⁻¹). -/
theorem rot_conj (q : Quat α) : ∀ i j : Fin 3, rot q.conj i j = transpose (rot q) i j := by
  entries <;> simp only [transpose, rot, Quat.conj] <;> grind

/-- q and −q are the same rotation, so slerp's "flip to the shorter arc" never
changes the end orientation, only the path. -/
theorem rot_neg (q : Quat α) : ∀ i j : Fin 3, rot q.neg i j = rot q i j := by
  entries <;> simp only [rot, Quat.neg] <;> grind

/-- After the flip, the two keys are on the same side: dot(p, −q) = −dot(p, q). -/
theorem dot_neg (p q : Quat α) : p.dot q.neg = -(p.dot q) := by
  simp only [Quat.dot, Quat.neg]; grind

end X3D.Math
