import X3DSpec.Math.Quaternion
/-!
# The Transform node's matrix (19775-1 10.4.4)

`P' = T · C · R · SR · S · −SR · −C · P`. x3d-scene's `Trs::matrix` fuses T·C into
one translation by `t + c`. Affine maps are modelled as a 3×3 linear part and a
translation, over any commutative ring.
-/

namespace X3D.Math

variable {α : Type} [Lean.Grind.CommRing α]

abbrev M3 (α : Type) := Fin 3 → Fin 3 → α
abbrev V3 (α : Type) := Fin 3 → α

/-- An affine map x ↦ A x + b. -/
structure Aff (α : Type) where
  A : M3 α
  b : V3 α

def mv (a : M3 α) (v : V3 α) : V3 α := fun i => a i 0 * v 0 + a i 1 * v 1 + a i 2 * v 2

def Aff.apply (f : Aff α) (v : V3 α) : V3 α := fun i => mv f.A v i + f.b i
def Aff.comp (f g : Aff α) : Aff α := ⟨mmul f.A g.A, fun i => mv f.A g.b i + f.b i⟩
def id3 : M3 α := fun i j => if i = j then 1 else 0
def trans (t : V3 α) : Aff α := ⟨id3, t⟩
def lin (a : M3 α) : Aff α := ⟨a, fun _ => 0⟩

theorem comp_apply (f g : Aff α) (v : V3 α) : (f.comp g).apply v = f.apply (g.apply v) := by
  funext i; simp only [Aff.apply, Aff.comp, mv, mmul]; grind

/-- The spec's seven-factor product, applied to a point. -/
def specTransform (t c : V3 α) (R SR S SRi : M3 α) (p : V3 α) : V3 α :=
  (trans t).apply ((trans c).apply ((lin R).apply ((lin SR).apply ((lin S).apply
    ((lin SRi).apply ((trans (fun i => -c i)).apply p))))))

/-- What `Trs::matrix` builds: one translation by t + c, then the same linear factors. -/
def codeTransform (t c : V3 α) (R SR S SRi : M3 α) (p : V3 α) : V3 α :=
  (trans (fun i => t i + c i)).apply ((lin R).apply ((lin SR).apply ((lin S).apply
    ((lin SRi).apply ((trans (fun i => -c i)).apply p)))))

/-- The fused translation in `Trs::matrix` is exactly the spec's T·C. [19775-1 10.4.4] -/
theorem code_eq_spec (t c : V3 α) (R SR S SRi : M3 α) (p : V3 α) :
    codeTransform t c R SR S SRi p = specTransform t c R SR S SRi p := by
  funext i; revert i
  refine fin3_all ?_ ?_ ?_ <;> simp [codeTransform, specTransform, Aff.apply, trans, lin, mv, id3] <;> grind

/-- The center is a fixed point of rotation and scale: it lands at t + c, whatever
R, SR and S are. ("rotation and scale about center") [19775-1 10.4.4] -/
theorem center_goes_to_t_plus_c (t c : V3 α) (R SR S SRi : M3 α) :
    specTransform t c R SR S SRi c = fun i => t i + c i := by
  funext i; revert i
  refine fin3_all ?_ ?_ ?_ <;> simp [specTransform, Aff.apply, trans, lin, mv, id3] <;> grind

/-- LOD under a uniform scale k (the second pass's fix): squared distances scale
by k², so comparing `k²·d²` with `(k·range)²` is the same test as before scaling. [19775-1 10.4.2] -/
theorem dist2_scale (k : α) (x y : V3 α) :
    (k*x 0 - k*y 0)^2 + (k*x 1 - k*y 1)^2 + (k*x 2 - k*y 2)^2
      = k^2 * ((x 0 - y 0)^2 + (x 1 - y 1)^2 + (x 2 - y 2)^2) := by
  grind

end X3D.Math
