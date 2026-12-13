import X3DSpec.Schema.Types
import X3DSpec.Schema.Names
import X3DSpec.Schema.XITE
import X3DSpec.Schema.Web3D
import X3DSpec.Schema.Rust

/-!
# Checks over the X3D object model and x3d.wgpu's own tables

Each check is a Boolean program over the generated data, and each theorem says
what that program returns. The kernel evaluates it (`decide +kernel`), so a
theorem here is a machine-checked fact about the spec data as published in two
independent encodings, X_ITE 16.9.1 and Web3D's x3d.py 4.0.65.8, and about the
Rust tables in x3d.wgpu `main` 27370ab.
-/

namespace X3D.Schema

def nm (i : Nat) : String := names.getD i "?"
def find (ns : List NodeDecl) (id : Nat) : Option NodeDecl := ns.find? (·.id == id)

/-! ## 1. Defaults inside their declared ranges -/

/-- (node, field) pairs whose numeric default breaks one of its own constraints. -/
def badDefaults (ns : List NodeDecl) : List (Nat × Nat) :=
  ns.flatMap fun n => (n.fields.filter fun f =>
    f.dflt.any fun x => f.cons.any fun c => !c.holds x).map fun f => (n.id, f.name)

/-! ## 2. Two encodings of the same standard, compared field by field -/

inductive Diff | type (node field : Nat) (xite web3d : FType)
               | access (node field : Nat) (xite web3d : Access)
deriving DecidableEq, Repr

/-- Where X_ITE and x3d.py disagree on a field both declare. x3d.py lists only
fields that carry a value, so its access types are only inputOutput or
initializeOnly; those are the only ones compared. -/
def diffs : List Diff :=
  web3d.flatMap fun w => match find xite w.id with
  | none => []
  | some x => w.fields.flatMap fun f => match x.fields.find? (·.name == f.name) with
    | none => []
    | some g =>
      (if g.type != f.type then [Diff.type w.id f.name g.type f.type] else []) ++
      (if g.access != f.access && (g.access == .inputOutput || g.access == .initializeOnly)
        then [Diff.access w.id f.name g.access f.access] else [])

/-! ## 3. Every bindable node has the binding interface (7.2.2) -/

def hasField (n : NodeDecl) (name : Nat) (t : FType) (a : Access) : Bool :=
  n.fields.any fun f => f.name == name && f.type == t && f.access == a

/-- Nodes that take `set_bind` but lack `isBound` or `bindTime` with the right type and access. -/
def badBindables : List Nat :=
  (xite.filter fun n => n.fields.any (·.name == N.set_bind)).filter (fun n =>
    !(hasField n N.set_bind .SFBool .inputOnly && hasField n N.isBound .SFBool .outputOnly
      && hasField n N.bindTime .SFTime .outputOnly)) |>.map (·.id)

def bindables : List String :=
  (xite.filter fun n => n.fields.any (·.name == N.set_bind)).map (·.name)

/-! ## 4. One name, one field (4.4.2.2: `set_x` and `x_changed` are `x`) -/

/-- Two fields of one node with the same normal name are allowed only as the
spec's split pattern: an initializeOnly or inputOnly `x` / `set_x` next to an
outputOnly `x_changed`. An inputOutput field never has a twin, and no access
type appears twice. These are the fields that break that. -/
def nameClashes : List (Nat × Nat) :=
  xite.flatMap fun n => (n.fields.filter fun f =>
      (n.fields.filter fun g => g.norm == f.norm && g.name != f.name &&
        (f.access == .inputOutput || g.access == .inputOutput || f.access == g.access)).length > 0)
    |>.map fun f => (n.id, f.name)

/-! ## 5. x3d.wgpu's ROUTE type table (`parse::field_type`) against the standard -/

/-- An entry is wrong when a node it covers sends that field with another type, or
(for a named node) does not send that field at all. -/
def routeEntryBad : Nat × Bool × Nat × FType → Bool
  | (n, wild, f, t) =>
    let senders := fun (d : NodeDecl) => d.fields.filter fun g => g.norm == f && g.access.canSend
    if wild then xite.any fun d => (senders d).any (·.type != t)
    else match find xite n with
      | none => true
      | some d => (senders d).isEmpty || (senders d).any (·.type != t)

def badRouteEntries : List (Nat × Bool × Nat × FType) := rustRouteOut.filter routeEntryBad

/-- Which X3D nodes each event-graph node kind in x3d-scene stands for. Written by
hand from `runtime::Target` and reviewed here, not generated. -/
def kindNodes : String → List Nat
  | "Transform" => [N.Transform]
  | "Material" => [N.Material, N.PhysicalMaterial, N.UnlitMaterial, N.TwoSidedMaterial]
  | "Light" => [N.DirectionalLight, N.PointLight, N.SpotLight]
  | "Switch" => [N.Switch]
  | "TextureTransform" => [N.TextureTransform]
  | "TextureTransform3D" => [N.TextureTransform3D]
  | "Coordinate" => [N.Coordinate]
  | "Text" => [N.Text]
  | "Displacer" => [N.HAnimDisplacer]
  | "GeoLocation" => [N.GeoLocation]
  | "Movie" => [N.MovieTexture]
  | "Motion" => [N.HAnimMotion]
  | "Pose" => [N.HAnimPose]
  | "Espdu" => [N.EspduTransform]
  | "TimeSensor" => [N.TimeSensor]
  | "Sound" => (xite.filter (·.component == "Sound")).map (·.id)
  | _ => []

/-- (kind, field, type the Rust table says, a type the standard says). Also flags
a field that no node of the kind declares (type shown as the Rust one). -/
def badFieldsOf : List (String × Nat × FType × FType) :=
  rustFieldsOf.flatMap fun (k, fs) => fs.flatMap fun (f, t) =>
    let decls := (kindNodes k).filterMap (find xite) |>.flatMap (·.field? f)
    if decls.isEmpty then [(k, f, t, t)]
    else (decls.filter (·.type != t)).map fun g => (k, f, t, g.type)

end X3D.Schema

namespace X3D.Schema
/-! ## 6. Node names in `support.rs` are real X3D nodes -/

/-- Statements and encoding keywords that the tables list on purpose. -/
def statementNames : List String :=
  ["ProtoDeclare", "ExternProtoDeclare", "IMPORT", "EXPORT", "IS", "connect", "field", "fieldValue"]

/-- Names in the support lists that neither encoding defines as a node. -/
def unknownSupportNames : List String :=
  rustSupport.flatMap fun (_, ids) => (ids.filter fun i =>
    (find xite i).isNone && (find web3d i).isNone && !statementNames.contains (nm i)).map nm
end X3D.Schema
