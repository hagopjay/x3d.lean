import X3DSpec.Schema.Checks

/-!
# What the checks return, as theorems

`decide +kernel` has Lean's kernel run each check on the full generated data.
Nothing here is assumed: if the data changes, the build fails and names the
theorem.
-/

namespace X3D.Schema

/-- 2,285 Web3D fields carry ranges; no default breaks its own range. [19775-1 5.1] -/
theorem web3d_defaults_in_range : badDefaults web3d = [] := by decide +kernel

/-- Seven nodes take `set_bind` (the four binding stacks of 7.2.2), and each has
`isBound : SFBool outputOnly` and `bindTime : SFTime outputOnly`. [19775-1 7.2.2] -/
theorem bindables_are : bindables =
    ["Background", "Fog", "GeoViewpoint", "NavigationInfo", "OrthoViewpoint",
     "TextureBackground", "Viewpoint"] := by decide +kernel
/-- [19775-1 7.2.2] -/
theorem bindables_have_interface : badBindables = [] := by decide +kernel

/-- No inputOutput field has a separately declared `set_` / `_changed` twin. [19775-1 4.4.2.2] -/
theorem no_name_clashes : nameClashes = [] := by decide +kernel

/-- **Interop finding.** X_ITE 16.9.1 and Web3D's x3d.py 4.0.65.8 disagree on
exactly these six fields (out of every field both declare). -/
theorem encodings_disagree_exactly : diffs = [
    .type N.BufferAudioSource N.loopEnd .SFTime .SFFloat,
    .type N.BufferAudioSource N.loopStart .SFTime .SFFloat,
    .access N.InlineGeometry N.smooth .inputOutput .initializeOnly,
    .type N.OrthoViewpoint N.fieldOfView .SFVec4f .MFFloat,
    .type N.ParticleSystem N.particleLifetime .SFTime .SFFloat,
    .access N.RenderedTexture N.height .inputOutput .initializeOnly] := by decide +kernel

/-- Every entry of x3d.wgpu's ROUTE type table (`parse::field_type`, 30 entries,
four of them wildcards over every node) matches the standard. [19775-1 4.4.8.2] -/
theorem rust_route_table_sound : badRouteEntries = [] := by decide +kernel

/-- Every field x3d.wgpu exposes to Scripts (`access::fields_of`,
`sound::LIVE_FIELDS`, 98 entries) exists on the nodes it stands for, with the
standard's type. [19775-1 4.4.2.2] -/
theorem rust_fields_of_sound : badFieldsOf = [] := by decide +kernel

/-- **Finding.** `support.rs` names exactly one node that neither encoding
defines: the project's own `InstancedShapes`. X_ITE ships the same idea as
`InstancedShape` (singular), so that X_ITE scene is skipped here. (ROUTE and
ProtoInstance are statements, listed on purpose.) -/
theorem unknown_support_names :
    unknownSupportNames = ["InstancedShapes", "ROUTE", "ProtoInstance"] := by decide +kernel

end X3D.Schema
