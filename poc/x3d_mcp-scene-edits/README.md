# x3d_mcp: scene edits that break the scene

The first layer of the framework an agent touches is x3d_mcp, the MCP server that builds X3D one
call at a time. Each call (`create_node`, `def_node`, `use_node`, `add_child`, `add_route`,
`remove_node`) is a step on a small state, so it can be modelled and proved like any other
state machine. `X3DSpec/MCP/SceneOps.lean` does that. The property is **closure**: every name a
ROUTE or a USE mentions is DEF'd in the scene. A second property is that the node graph has no
cycle.

## What the model found at x3d_mcp 2537b00

Each row is a theorem the kernel evaluates on a concrete scene, then the same calls through the
real `SceneManager` (`mcp_probe.py`) or `tools/scene_ops.py` (`mcp_probe_xml.py`).

| # | Edit | At 2537b00 | Lean |
|---|---|---|---|
| 1 | `remove_node` on a node a ROUTE targets | The ROUTE stays; the validator reports it | `remove_breaks_closure` |
| 2 | ...then give the freed DEF name to a new Transform | **0 errors.** The stale ROUTE now drives the new node, and no validator can tell | `remove_then_reuse_retargets` |
| 3 | `def_node` renames a DEF a ROUTE uses | The ROUTE keeps the old name | `rename_breaks_closure` |
| 4 | `remove_node` on a DEF that a USE copies | The USE dangles | `remove_leaves_dangling_use` |
| 5 | `add_child` puts a Group inside its own child, or inside itself | Accepted. Neither Group has a root, so **both vanish** from the output, and the validator raises instead of reporting | `add_child_makes_cycle`, `add_child_self` |
| 6 | `add_child` puts two Materials into `Appearance.material` (SFNode) | **0 errors.** The second Material is dropped without a word | (probe only) |
| 7 | `remove_x3d_node` (document level) on a DEF a ROUTE targets | XSD-valid, 1 semantic error left behind | (probe only) |

`move_x3d_node` already refuses a cycle; `add_child` did not.

## The fix

`x3d_mcp-scene-invariants.patch` applies to x3d_mcp 2537b00 (`git apply`):

- `remove_node` and `remove_x3d_node` take the ROUTEs that touch a removed DEF with them, and say
  which (`Removed node … and the 1 ROUTE(s) that touched it: Mover.value_changed -> Door.set_translation`;
  `removed_routes` in the change log). They refuse while a USE outside the subtree copies a DEF
  inside it.
- `def_node` carries ROUTEs and USE copies across a rename.
- `add_child` refuses a cycle, and a second node in an SFNode field.
- `tests/test_scene_invariants.py`: 8 tests, one per counterexample. All 8 fail on 2537b00.

With the patch, all 2,146 x3d_mcp tests pass (29 skipped, 1 xfailed, as before), and
`results-patched.txt` shows every edit either closed or refused. The Lean side proves the fixed
operations keep closure for **every** scene (`removeNode_closed`, `defNode_closed`,
`addRoute_closed`, `useNode_closed`) and that `remove_node`'s report lists exactly the ROUTEs it
dropped (`removeNode_receipt`).

## Run it

```
python -I mcp_probe.py /path/to/x3d_mcp       # in x3d_mcp's environment (uv sync)
python -I mcp_probe_xml.py /path/to/x3d_mcp
```

The model leaves out field names and types on ROUTEs (the validator checks those) and treats a
removal as one node; `mcp_probe.py` covers subtrees.
