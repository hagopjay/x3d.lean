/-!
# The shape of an X3D node interface

The generated modules (`XITE`, `Web3D`, `Rust`) are data in these types. Names are
interned as numbers (`Names.names`), so every check below runs on numbers and
the kernel can decide it over thousands of fields.
-/

namespace X3D.Schema

/-- X3D field types (ISO/IEC 19775-1 clause 5). -/
inductive FType | MFBool | MFColor | MFColorRGBA | MFDouble | MFFloat | MFInt32 | MFMatrix3f | MFMatrix4f | MFNode | MFQuaternion | MFRotation | MFString | MFVec2d | MFVec2f | MFVec3d | MFVec3f | MFVec4f | SFBool | SFColor | SFColorRGBA | SFDouble | SFFloat | SFImage | SFInt32 | SFMatrix3f | SFMatrix4f | SFNode | SFRotation | SFString | SFTime | SFVec2f | SFVec3d | SFVec3f | SFVec4f
deriving DecidableEq, Repr

/-- Field access types (4.4.2.2). -/
inductive Access | initializeOnly | inputOnly | outputOnly | inputOutput
deriving DecidableEq, Repr

def Access.canSend : Access → Bool
  | .outputOnly | .inputOutput => true | _ => false
def Access.canReceive : Access → Bool
  | .inputOnly | .inputOutput => true | _ => false

/-- An exact decimal `m / 10^e`, so a default like 0.8 is compared without rounding. -/
structure Dec where
  m : Int
  e : Nat
deriving DecidableEq, Repr

def Dec.le (a b : Dec) : Bool := a.m * (10 : Int) ^ b.e ≤ b.m * (10 : Int) ^ a.e
def Dec.lt (a b : Dec) : Bool := a.m * (10 : Int) ^ b.e < b.m * (10 : Int) ^ a.e

/-- A range constraint from X3DUOM (`minInclusive`, `maxExclusive`, ...). -/
inductive Cons | ge (d : Dec) | le (d : Dec) | gt (d : Dec) | lt (d : Dec)
deriving DecidableEq, Repr

def Cons.holds : Cons → Dec → Bool
  | .ge d, x => d.le x | .le d, x => x.le d
  | .gt d, x => d.lt x | .lt d, x => x.lt d

structure FieldDecl where
  name    : Nat         -- as declared (`set_bind`, `fraction_changed`, `translation`)
  norm    : Nat         -- without `set_` / `_changed`
  type    : FType
  access  : Access
  dflt    : List Dec    -- the numeric default, flattened (empty when none or not numeric)
  cons    : List Cons
deriving DecidableEq, Repr

structure NodeDecl where
  id        : Nat
  name      : String
  component : String
  fields    : List FieldDecl
deriving Repr

def NodeDecl.field? (n : NodeDecl) (norm : Nat) : List FieldDecl :=
  n.fields.filter (·.norm == norm)

end X3D.Schema
