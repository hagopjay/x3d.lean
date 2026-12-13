# theorems.json (from x3d-export) -> loom nodes and edges.
import json, sys
th = json.load(open(sys.argv[1]))
nodes, edges = {}, []
for t in th:
    nodes[t['name']] = dict(kind='Theorem', module=t['module'], status=t['status'], statement=t['statement'], doc=t['doc'], axioms=t['axioms'])
    for c in t['clauses']:
        cid = 'ISO/IEC 19775-1 ' + c
        nodes.setdefault(cid, dict(kind='SpecClause'))
        edges.append(dict(src=cid, rel='formalized_by', dst=t['name']))
    for u in t['uses']:
        if u in {x['name'] for x in th}: edges.append(dict(src=t['name'], rel='uses', dst=u))
findings = [
 ('Finding: empty binding stack sends isBound FALSE', 'X3D.setBind_events', 'guarded_by'),
 ('Finding: X_ITE and x3d.py disagree on 6 fields', 'X3D.Schema.encodings_disagree_exactly', 'stated_by'),
 ('Finding: InstancedShapes vs X_ITE InstancedShape', 'X3D.Schema.unknown_support_names', 'stated_by'),
 ('Finding: path-traced sheen is not reciprocal', 'X3D.Math.withSheen_defect', 'stated_by'),
 ('Finding: fan-in values depend on ROUTE order', 'X3D.fan_in_order_dependent', 'stated_by'),
 ('Finding: X_ITE sends two events from one field in one timestamp', 'X3D.fired_le_routes', 'guarded_by'),
 ('Finding: X_ITE ignores set_bind FALSE below the top', 'X3D.setBind_false_below', 'guarded_by'),
 ('Finding: X_ITE sends fraction 0 at a whole cycle', 'X3D.Time.frac_eq_one_iff', 'guarded_by'),
 ('Finding: x3d_mcp remove_node leaves ROUTEs behind', 'X3DSpec.MCP.remove_breaks_closure', 'stated_by'),
 ('Finding: x3d_mcp reused DEF name inherits a stale ROUTE', 'X3DSpec.MCP.remove_then_reuse_retargets', 'stated_by'),
 ('Finding: x3d_mcp rename leaves ROUTEs on the old name', 'X3DSpec.MCP.rename_breaks_closure', 'stated_by'),
 ('Finding: x3d_mcp remove_node strands a USE', 'X3DSpec.MCP.remove_leaves_dangling_use', 'stated_by'),
 ('Finding: x3d_mcp add_child accepts a cycle', 'X3DSpec.MCP.add_child_makes_cycle', 'stated_by')]
for t in th:  # each theorem belongs to its module, so the graph has structure even where no clause is cited
    mid = 'Module: ' + t['module']
    nodes.setdefault(mid, dict(kind='Module'))
    edges.append(dict(src=mid, rel='contains', dst=t['name']))
for f, t, rel in findings:
    nodes[f] = dict(kind='Finding'); edges.append(dict(src=f, rel=rel, dst=t))
json.dump(dict(nodes=[dict(id=k, **v) for k, v in nodes.items()], edges=edges), open(sys.argv[2], 'w'), indent=1)
print(len(nodes), 'nodes', len(edges), 'edges')
