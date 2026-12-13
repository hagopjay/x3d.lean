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
 ('Finding: fan-in values depend on ROUTE order', 'X3D.fan_in_order_dependent', 'stated_by')]
for f, t, rel in findings:
    nodes[f] = dict(kind='Finding'); edges.append(dict(src=f, rel=rel, dst=t))
json.dump(dict(nodes=[dict(id=k, **v) for k, v in nodes.items()], edges=edges), open(sys.argv[2], 'w'), indent=1)
print(len(nodes), 'nodes', len(edges), 'edges')
