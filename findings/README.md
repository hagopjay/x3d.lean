# What the model found

Every finding here comes from comparing an implementation with `X3DSpec`, and each has a
reproduction you can run. None has been reported upstream yet.

| Implementation | Finding | Clause | Status |
|---|---|---|---|
| x3d.wgpu (`x3d-scene`) | Emptying the viewpoint stack, then unbinding again, makes Viewpoint 0 send isBound FALSE with no TRUE before it. 632 of 5,000 random bind sequences disagree on 27370ab, all after the stack is emptied; still present on 66e006e. | 7.2.2 | Fixed by `x3d-wgpu/fix-empty-bind-stack.patch`, not yet merged |
| X_ITE 16.9.1 | One field sends two events in one timestamp on a ROUTE loop with exits, and one ROUTE never fires | 4.4.8.3 | Reproduced live in the proof lab, Cascade tab |
| X_ITE 16.9.1 | set_bind FALSE on a node that is not on top of the stack is ignored; 489 of 37,448 sequences disagree, the shortest in three steps | 7.2.2 | Reproduced live, Binding tab; confirmed in X_ITE's `BindableStack.update` |
| X_ITE 16.9.1 | A looping TimeSensor can send fraction_changed 0 at a whole cycle, where the standard gives 1 | 8.4.1 | Reproduced live, Time tab |
| X_ITE 16.9.1 | Three fields have the wrong type: `BufferAudioSource.loopStart`, `loopEnd` and `ParticleSystem.particleLifetime` are SFTime in X_ITE, SFFloat in the standard. A ROUTE from `TimeSensor.cycleTime` is accepted and sets a particle lifetime of about 57 years. | X3DUOM | Kernel-checked (`encodings_disagree_exactly`), and live, Schema tab |
| X_ITE 16.9.1 | Three more fields differ from x3d.py's X3DUOM (`InlineGeometry.smooth`, `OrthoViewpoint.fieldOfView`, `RenderedTexture.height`); the spec text has yet to be read for these | X3DUOM | To confirm |
| x3d_mcp 2537b00 | Six scene edits break closure or drop content silently | 19776-1 4.3.3 | See `poc/x3d_mcp-scene-edits` |

`x_ite/README.md` has the reproduction steps for X_ITE, and `x3d-wgpu/README.md` for x3d.wgpu.
