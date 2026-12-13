# x3d.wgpu: an emptied viewpoint stack (7.2.2)

`Animation::bind` in `crates/x3d-scene/src/runtime.rs` pushed Viewpoint 0 back onto an empty
stack, unannounced, before handling a set_bind. A following FALSE then made Viewpoint 0 send
isBound FALSE with no TRUE before it. The Lean oracle (`lake exe x3d-oracle`) found it: on main
27370ab, 632 of 5,000 random bind sequences disagree, all after the stack is emptied. The
proof lab's exhaustive search (Binding tab, "x3d.wgpu bug") finds the shortest in two steps:
unbind V0, unbind V0.

`fix-empty-bind-stack.patch` removes the push and adds `crates/x3d-scene/tests/oracle_cases.rs`,
which writes the cases. With it all 10,000 cases agree and every x3d-scene test passes.

Re-checked on main 66e006e (12 December 2026): the bug is still there (80 of 500 bind cases
disagree). The patch applies cleanly; with it 0 of 1,000 cases disagree and all 391 x3d-scene
tests pass.

```
git apply fix-empty-bind-stack.patch                 # in x3d.wgpu
ORACLE_OUT=/tmp/cases.json cargo test -p x3d-scene --release --test oracle_cases
lake exe x3d-oracle /tmp/cases.json                  # in x3d.lean
```
