/-!
# Reciprocity of x3d.wgpu's physical BRDF

A transcription of `brdf_physical` in `pathtrace.wgsl` (the ground-truth path
tracer; `scene.wgsl` shares `ggx_dv`). Scalars live in any field; `sqrt`, the
sheen albedo table `E` and `min` are left abstract, so nothing depends on how
they are computed. The dot products are inputs: `nl = n·l`, `nv = n·v`,
`nh = n·h`, `vh = v·h`.

Reciprocity, f(l, v) = f(v, l), is what lets a path tracer trace from the eye
and still converge to the same image as from the lights.
-/

namespace X3D.Math

variable {α : Type} [Lean.Grind.Field α]

/-- `ggx_dv`: GGX D × height-correlated Smith visibility. -/
def ggxDV (sqrt : α → α) (pi a2 nh nl nv : α) : α :=
  let dd := nh*nh*(a2 - 1) + 1
  let d := a2 / (pi*dd*dd)
  let vis := (1/2) / (nl*sqrt (nv*nv*(1 - a2) + a2) + nv*sqrt (nl*nl*(1 - a2) + a2))
  d*vis

/-- `sheen_dv`'s visibility denominator. -/
def sheenDen (nl nv : α) : α := 4*(nl + nv - nl*nv)

theorem ggxDV_symm (sqrt : α → α) (pi a2 nh nl nv : α) :
    ggxDV sqrt pi a2 nh nl nv = ggxDV sqrt pi a2 nh nv nl := by
  simp only [ggxDV]; grind

theorem sheenDen_symm (nl nv : α) : sheenDen nl nv = sheenDen nv nl := by
  simp only [sheenDen]; grind

/-- The Fresnel argument: for unit l and v, v·(l+v) = l·(l+v), so v·h = l·h and
Schlick's term is the same both ways round. -/
theorem vh_eq_lh (l v : Fin 3 → α) (hl : l 0*l 0 + l 1*l 1 + l 2*l 2 = 1)
    (hv : v 0*v 0 + v 1*v 1 + v 2*v 2 = 1) :
    v 0*(l 0 + v 0) + v 1*(l 1 + v 1) + v 2*(l 2 + v 2)
      = l 0*(l 0 + v 0) + l 1*(l 1 + v 1) + l 2*(l 2 + v 2) := by
  grind

/-- The base and coat layers of `brdf_physical`, without sheen. `f`, `fc` are the
(symmetric) Fresnel weights computed from `vh`. -/
def baseCoat (sqrt : α → α) (pi a2 ca2 nh nl nv f diff fc : α) : α :=
  ((1 - f)*diff/pi + ggxDV sqrt pi a2 nh nl nv*f)*(1 - fc) + fc*ggxDV sqrt pi ca2 nh nl nv

/-- **Without sheen, the BRDF is reciprocal.** -/
theorem baseCoat_reciprocal (sqrt : α → α) (pi a2 ca2 nh nl nv f diff fc : α) :
    baseCoat sqrt pi a2 ca2 nh nl nv f diff fc = baseCoat sqrt pi a2 ca2 nh nv nl f diff fc := by
  simp only [baseCoat, ggxDV_symm sqrt pi a2 nh nl nv, ggxDV_symm sqrt pi ca2 nh nl nv]

/-- With sheen, as the code does it: the base is scaled by `1 − m·E(n·v)`
(KHR_materials_sheen's "simplified" form), then `sheen·D/den` is added, then coat. -/
def withSheen (sqrt : α → α) (E : α → α) (pi a2 ca2 nh nl nv f diff fc m sh sd : α) : α :=
  let base := (1 - f)*diff/pi + ggxDV sqrt pi a2 nh nl nv*f
  (base*(1 - m*E nv) + sh*(sd/sheenDen nl nv))*(1 - fc) + fc*ggxDV sqrt pi ca2 nh nl nv

/-- **The reciprocity defect, exactly.** Swapping l and v changes the result by
(1 − fc)·base·m·(E(n·l) − E(n·v)). It is zero only when the albedo table gives
the same value for both angles, so the path tracer's sheen is not reciprocal. -/
theorem withSheen_defect (sqrt E : α → α) (pi a2 ca2 nh nl nv f diff fc m sh sd : α) :
    withSheen sqrt E pi a2 ca2 nh nl nv f diff fc m sh sd
      - withSheen sqrt E pi a2 ca2 nh nv nl f diff fc m sh sd
      = (1 - fc)*((1 - f)*diff/pi + ggxDV sqrt pi a2 nh nl nv*f)*m*(E nl - E nv) := by
  simp only [withSheen, ggxDV_symm sqrt pi a2 nh nv nl, ggxDV_symm sqrt pi ca2 nh nv nl,
    sheenDen_symm nv nl]
  grind

/-- KHR_materials_sheen's full form scales by `min(1 − m·E(n·v), 1 − m·E(n·l))`.
With any commutative `min`, that BRDF is reciprocal. -/
def withSheenKHR (sqrt E : α → α) (mn : α → α → α) (pi a2 ca2 nh nl nv f diff fc m sh sd : α) : α :=
  let base := (1 - f)*diff/pi + ggxDV sqrt pi a2 nh nl nv*f
  (base*mn (1 - m*E nv) (1 - m*E nl) + sh*(sd/sheenDen nl nv))*(1 - fc) + fc*ggxDV sqrt pi ca2 nh nl nv

theorem withSheenKHR_reciprocal (sqrt E : α → α) (mn : α → α → α) (hmn : ∀ a b, mn a b = mn b a)
    (pi a2 ca2 nh nl nv f diff fc m sh sd : α) :
    withSheenKHR sqrt E mn pi a2 ca2 nh nl nv f diff fc m sh sd
      = withSheenKHR sqrt E mn pi a2 ca2 nh nv nl f diff fc m sh sd := by
  simp only [withSheenKHR, ggxDV_symm sqrt pi a2 nh nv nl, ggxDV_symm sqrt pi ca2 nh nv nl,
    sheenDen_symm nv nl, hmn (1 - m*E nl)]

end X3D.Math
