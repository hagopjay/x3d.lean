# Text-only scan of X_ITE's node definitions (no JS is run). Writes {node: {component, fields:[{name,access,type,default}]}}.
import re, json, sys, glob
out = {}
hdr = re.compile(r'getStaticProperties \("([A-Za-z0-9]+)", "([A-Za-z0-9_]+)", (\d+)')
fld = re.compile(r'X3DFieldDefinition(?:_default\(\)\))? \(\(?[A-Za-z0-9_]*X3DConstants(?:_default\(\)\))? ?\.(\w+),\s*"(\w+)",\s*new \(?[A-Za-z0-9_]*Fields(?:_default\(\)\))? ?\.(\w+) \((.*?)\)\),?\s*(//.*)?$')
for path in sys.argv[2:]:
    if path.endswith('.min.js'): continue
    cur = None
    for line in open(path, encoding='utf-8', errors='replace'):
        m = hdr.search(line)
        if m:
            cur = m.group(1); out[cur] = dict(component=m.group(2), level=int(m.group(3)), fields=[]); continue
        m = fld.search(line)
        if m and cur:
            out[cur]['fields'].append(dict(access=m.group(1), name=m.group(2), type=m.group(3), default=m.group(4).strip(), experimental=bool(m.group(5) and 'experimental' in m.group(5))))
        if cur and line.strip().startswith(']),'): cur = None
json.dump(out, open(sys.argv[1], 'w'), indent=0)
print(len(out), 'nodes', sum(len(v['fields']) for v in out.values()), 'fields')
