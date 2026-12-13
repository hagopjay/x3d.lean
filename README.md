# x3d.lean

**Site: https://hagopjay.github.io/x3d.lean/** (the proof lab, the x3d_mcp demo, the theorem explorer, the research).

Machine-checked X3D. This repository holds the Lean 4 model of ISO/IEC 19775-1 (X3D 4.x) that
the x3d.ai framework checks itself against, the tools that compare real implementations with it,
and the proofs of concept that found real divergences in them.

The method is the one AWS used for Cedar: a small executable model in Lean, properties proved
about it, and differential testing of production code against that model. It is applied here to
a 3D standard with several independent browsers, and to every layer of the framework, from the
MCP authoring server to the renderers.

```
lake build                                    # checks every proof, builds both tools (about 35 s cold)
lake exe x3d-oracle tools/rust/oracle-cases-main-27370ab.json
lake env .lake/build/bin/x3d-export > theorems.json
python3 -I tools/loom_graph.py theorems.json loom-graph.json
```

Lean 4.34.0, core only (no Mathlib). CI re-checks every proof on each push, refuses `sorry`
and any axiom beyond `propext`, `Classical.choice` and `Quot.sound`, and fails if
`theorems.json` is stale.

## What is proved (72 theorems, 0 sorry, standard axioms only)

| Module | What it says |
|---|---|
| `Schema/Facts` | Over 299 X_ITE and 266 Web3D node interfaces (the kernel runs each check): every default is in range; the seven bindable nodes have the 7.2.2 interface; no inputOutput field has a `set_`/`_changed` twin; x3d.wgpu's ROUTE type table and Script field tables match the standard; X_ITE and x3d.py disagree on **exactly six fields**; `support.rs` names one non-standard node. |
| `Events/Cascade` | Every ROUTE schedule terminates within one firing per ROUTE; every schedule that stops has exactly the reachable fields holding events and exactly the ROUTEs with reachable sources fired (**order independence**); the oracle's cascade is one such schedule; fan-in **values** do depend on the order (counterexample). |
| `Events/Bindable` | One binding stack for all seven bindables: no duplicates, set_bind TRUE binds, rebinding is silent, isBound FALSE goes only to the old top and TRUE only to the new top. |
| `Events/Time` | TimeSensor: elapsedTime is monotone, frozen while paused, offset by the pause after; fraction is in [0,1], positive after start, 1 exactly at cycle ends, periodic. |
| `Math/Quaternion` | Over any commutative ring: \|pq\|²=\|p\|²\|q\|², associativity, R(pq)=R(p)R(q), R(q)R(q)ᵀ=\|q\|⁴I, R(q*)=R(q)ᵀ, R(−q)=R(q). |
| `Math/Transform` | `Trs::matrix`'s fused T·C equals the spec's seven-factor product; the center is fixed by rotation and scale; distances scale by k² (LOD). |
| `Math/BRDF` | `brdf_physical` from pathtrace.wgsl: GGX·Smith and the coat are reciprocal; the sheen layer's reciprocity defect is exactly (1−fc)·base·m·(E(n·l)−E(n·v)); the KHR min-form is reciprocal. |
| `MCP/SceneOps` | x3d_mcp's scene editor as a state machine. **Closure** (every ROUTE and USE names a live DEF) is proved preserved by the fixed `remove_node`, `def_node`, `add_route` and `use_node` for every scene; six kernel-evaluated counterexamples show the editor at x3d_mcp 2537b00 breaking it, including a removed node's ROUTE silently driving a new node that reuses its name. See `poc/x3d_mcp-scene-edits`. |

## Layout

| Path | What it is |
|---|---|
| `X3DSpec/` | The model and its proofs |
| `Oracle.lean`, `tools/rust/oracle_cases.rs` | The differential oracle for x3d.wgpu's event model (`oracle_cases.rs` goes in `crates/x3d-scene/tests/`) |
| `Export.lean`, `tools/loom_graph.py` | Every theorem as JSON with its clauses, axioms and dependencies, and as a loom graph |
| `tools/uom_extract.py`, `xite_extract.py`, `rust_tables.py`, `gen_lean.py` | Regenerate `Schema/` from X3DUOM (via x3d.py, read with `ast`, never run), X_ITE's node definitions and x3d.wgpu's tables |
| `tools/PoC-X3DEvents.lean` | The first single-file proof of concept, kept for history |
| `poc/` | Proofs of concept against real implementations (added by their own PRs) |
| `findings/` | What the model found in X_ITE, x3d.wgpu and x3d_mcp, each with its reproduction |
| `docs/` | The GitHub Pages site, built by `site/build.py` (`pip install markdown`), plus the evaluation, the prior-art survey and the paper outline it is made from |
| `site/` | The site's sources: template, pages, scripts. CI fails if `docs/` is stale |

## The oracle

On x3d.wgpu main 27370ab, 5,000 random cascades agree with the model and 632 of 5,000 bind
sequences disagree, all after the stack is emptied. `findings/x3d-wgpu/fix-empty-bind-stack.patch`
removes the cause; then all 10,000 agree and all 435 x3d-scene tests pass.

## Regenerating the schema

`tools/uom_extract.py`, `tools/xite_extract.py`, `tools/rust_tables.py`, then
`tools/gen_lean.py X3DSpec/Schema`. The generator is trusted the way a compiler is; the facts it
feeds are then checked by the kernel.
