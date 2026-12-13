# Pull the hand-written field tables out of x3d.wgpu (text only) -> JSON.
import re, json, sys
src = sys.argv[1]
acc = open(src + '/access.rs').read()
body = acc[acc.index('pub fn fields_of'):]; body = body[:body.index('\n}\n')]
arms = re.split(r'\n\s*(?=(?:Some\(AnimNode::Behaviour\()?(?:Target|Behaviour)::\w+)', body)
fields_of = {}
for a in arms:
    m = re.match(r'(?:Some\(AnimNode::Behaviour\()?(Target|Behaviour)::(\w+)', a.strip())
    if not m: continue
    pairs = re.findall(r'\("(\w+)",\s*"(\w+)"\)', a)
    if pairs: fields_of[m.group(2)] = pairs
snd = open(src + '/sound.rs').read()
live = snd[snd.index('pub const LIVE_FIELDS'):]; live = live[:live.index('];')]
fields_of['Sound'] = re.findall(r'\("(\w+)",\s*"(\w+)"\)', live)
par = open(src + '/parse.rs').read()
ft = par[par.index('fn field_type(n: Node'):]; ft = ft[:ft.index('\n}\n')]
ft = ft[ft.index('Some(match (name, field)'):]
route = []
for m in re.finditer(r'\(([^()]*?),\s*"([\w" |]+)"\)(?:\s*\|\s*\(([^()]*?),\s*"([\w" |]+)"\))?\s*=>\s*"(\w+)"', ft):
    t = m.group(5)
    for nodes, fields in ((m.group(1), m.group(2)), (m.group(3), m.group(4))):
        if nodes is None: continue
        ns = re.findall(r'"(\w+)"', nodes) or ['*']
        for n in ns:
            for f in re.findall(r'(\w+)', fields.replace('"', ' ')): route.append([n, f, t])
json.dump(dict(fields_of=fields_of, route_out=route), open(sys.argv[2], 'w'), indent=0)
print({k: len(v) for k, v in fields_of.items()}); print(route)
sup = open(src + '/support.rs').read()
lists = {}
for m in re.finditer(r'const (\w+): &\[&str\] = &\[(.*?)\];', sup, re.S):
    lists[m.group(1)] = re.findall(r'"(\w+)"', m.group(2))
d = json.load(open(sys.argv[2])); d['support'] = lists; json.dump(d, open(sys.argv[2], 'w'), indent=0)
print({k: len(v) for k, v in lists.items()})
