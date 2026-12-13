/* x3d_mcp's SceneManager (src/x3d_utils/scene.py at 2537b00), re-implemented on the six behaviours the
   Lean model covers, with and without the fix (poc/x3d_mcp-scene-edits/x3d_mcp-scene-invariants.patch).
   results-2537b00.txt and results-patched.txt in the repo are the same runs through the real Python. */
(() => {
  const $ = s => document.querySelector(s), $$ = s => [...document.querySelectorAll(s)];
  const esc = s => String(s).replace(/[&<>"']/g, c => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' }[c]));
  // the slice of X3DUOM these scenes use
  const CF = { Transform: 'children', Group: 'children', Shape: 'children', TimeSensor: 'children', PositionInterpolator: 'children', Appearance: 'appearance', Material: 'material', Box: 'geometry', Sphere: 'geometry', Cone: 'geometry' };
  const SF = { Shape: ['appearance', 'geometry'], Appearance: ['material'] };
  const FIELDS = { Transform: ['translation', 'set_translation', 'rotation', 'scale'], Group: [], Shape: [], TimeSensor: ['fraction_changed', 'cycleInterval', 'loop'], PositionInterpolator: ['set_fraction', 'value_changed', 'key', 'keyValue'], Material: ['diffuseColor'], Appearance: [], Box: ['size'], Sphere: ['radius'], Cone: [] };
  class SceneError extends Error {}
  class Scene {
    constructor(fixed) { this.fixed = fixed; this.nodes = new Map(); this.kids = new Map(); this.parent = new Map(); this.cf = new Map(); this.defs = new Map(); this.idDef = new Map(); this.routes = []; this.k = 0; this.made = {}; }
    create(type, fields = {}) { const id = type[0].toLowerCase() + (++this.k); this.nodes.set(id, { type, fields: { ...fields }, USE: '' }); this.kids.set(id, []); this.made[type] = (this.made[type] || 0) + 1; return id; }
    ancestors(id) { const s = new Set(); while (this.parent.has(id) && !s.has(id)) { id = this.parent.get(id); s.add(id); } return s; }
    subtree(id) { const out = [], todo = [id]; while (todo.length) { const n = todo.pop(); out.push(n); todo.push(...(this.kids.get(n) || [])); } return out; }
    effCf(id) { return this.cf.get(id) || CF[this.nodes.get(id).type]; }
    isMF(ptype, f) { return f === 'children'; }
    addChild(p, c, cf) {
      if (!this.nodes.has(p) || !this.nodes.has(c)) throw new SceneError('No node with that ID');
      if (cf) this.cf.set(c, cf);
      if (this.fixed) {
        if (p === c || this.ancestors(p).has(c)) throw new SceneError('Cannot put a node inside itself or inside one of its own descendants: the scene graph would have a cycle');
        const f = cf || CF[this.nodes.get(c).type], pt = this.nodes.get(p).type;
        if (f && !this.isMF(pt, f) && this.kids.get(p).some(k => k !== c && this.effCf(k) === f)) throw new SceneError(`${pt}.${f} holds one node and already has one; remove it first`);
      }
      if (this.parent.has(c)) { const op = this.parent.get(c), a = this.kids.get(op); a.splice(a.indexOf(c), 1); }
      this.kids.get(p).push(c); this.parent.set(c, p);
    }
    def(id, name) {
      const node = this.nodes.get(id);
      if (this.defs.has(name)) throw new SceneError(`DEF name already in use: ${name}`);
      if (this.idDef.has(id)) {
        const old = this.idDef.get(id); this.defs.delete(old);
        if (this.fixed) { for (const r of this.routes) for (const e of ['fromNode', 'toNode']) if (r[e] === old) r[e] = name;
          for (const n of this.nodes.values()) if (n.USE === old) n.USE = name; }
      }
      node.DEF = name; this.defs.set(name, id); this.idDef.set(id, name);
    }
    use(name) { if (!this.defs.has(name)) throw new SceneError(`No node with DEF name: ${name}`); const t = this.nodes.get(this.defs.get(name)).type; const id = this.create(t); this.made[t]--; this.nodes.get(id).USE = name; return id; }
    addRoute(a, af, b, bf) {
      if (!this.idDef.has(a)) throw new SceneError('Source node has no DEF name'); if (!this.idDef.has(b)) throw new SceneError('Target node has no DEF name');
      this.routes.push({ fromNode: this.idDef.get(a), fromField: af, toNode: this.idDef.get(b), toField: bf, meant: b });
    }
    remove(id) {
      if (!this.nodes.has(id)) throw new SceneError('No node with that ID');
      let dropped = [];
      if (this.fixed) {
        const sub = new Set(this.subtree(id)), names = new Set([...sub].filter(n => this.idDef.has(n)).map(n => this.idDef.get(n)));
        const users = [...this.nodes].filter(([n, o]) => !sub.has(n) && names.has(o.USE));
        if (users.length) throw new SceneError(`Cannot remove: USE copies elsewhere in the scene name ['${[...new Set(users.map(u => u[1].USE))].join("', '")}']; remove them first`);
        dropped = this.routes.filter(r => names.has(r.fromNode) || names.has(r.toNode));
        this.routes = this.routes.filter(r => !dropped.includes(r));
      }
      this.removeTree(id); return dropped;
    }
    removeTree(id) {
      if (this.parent.has(id)) { const p = this.parent.get(id), a = this.kids.get(p); a.splice(a.indexOf(id), 1); this.parent.delete(id); }
      for (const c of [...this.kids.get(id)]) this.removeTree(c);
      if (this.idDef.has(id)) { this.defs.delete(this.idDef.get(id)); this.idDef.delete(id); }
      this.cf.delete(id); this.nodes.delete(id); this.kids.delete(id);
    }
    // to_xml: roots are nodes with no parent; an SFNode field keeps its first child (x3d.py's setattr)
    xml() {
      const written = {}, attr = o => Object.entries(o).map(([k, v]) => ` ${k}='${esc(v)}'`).join('');
      const emit = (id, ind, cfOut) => {
        const n = this.nodes.get(id); const cfa = cfOut ? ` containerField='${cfOut}'` : '';
        if (n.USE) return `${ind}<${n.type} USE='${esc(n.USE)}'${cfa}/>\n`;
        written[n.type] = (written[n.type] || 0) + 1;
        const groups = new Map();
        for (const c of this.kids.get(id)) { const f = this.effCf(c); if (!groups.has(f)) groups.set(f, []); groups.get(f).push(c); }
        let inner = '';
        for (const [f, cs] of groups) { const keep = f === 'children' ? cs : cs.slice(0, 1); for (const c of keep) inner += emit(c, ind + '  ', f === CF[this.nodes.get(c).type] ? '' : f); }
        const head = `${ind}<${n.type}${n.DEF ? ` DEF='${esc(n.DEF)}'` : ''}${attr(n.fields)}${cfa}`;
        return inner ? `${head}>\n${inner}${ind}</${n.type}>\n` : `${head}/>\n`;
      };
      let body = '';
      for (const id of this.nodes.keys()) if (!this.parent.has(id)) body += emit(id, '    ', '');
      for (const r of this.routes) body += `    <ROUTE fromNode='${r.fromNode}' fromField='${r.fromField}' toNode='${r.toNode}' toField='${r.toField}'/>\n`;
      const scene = body ? `  <Scene>\n${body}  </Scene>\n` : '';
      return { text: `<X3D profile='Interchange' version='4.1'>\n${scene}</X3D>`, written, hasScene: !!body };
    }
    // semantic_diagnostics, the checks these scenes reach
    validate(out) {
      if (!out.hasScene) return { raised: 'NoSceneError: No Scene element found in the X3D document.', errors: [] };
      const live = new Map(); for (const [id, n] of this.nodes) if (n.DEF && this.isWritten(id)) live.set(n.DEF, n.type);
      const errs = [];
      for (const r of this.routes) for (const [e, f] of [['fromNode', 'fromField'], ['toNode', 'toField']]) {
        if (!live.has(r[e])) errs.push(`ROUTE ${e}='${r[e]}' not found. Available DEFs: ${[...live.keys()].sort().join(', ') || '(none)'}.`);
        else if (!FIELDS[live.get(r[e])].includes(r[f])) errs.push(`ROUTE ${f}='${r[f]}' does not exist on ${live.get(r[e])} (DEF='${r[e]}').`);
      }
      for (const [id, n] of this.nodes) if (n.USE && this.isWritten(id) && !live.has(n.USE)) errs.push(`USE='${n.USE}' references a DEF that does not exist in this scene.`);
      return { raised: null, errors: errs };
    }
    isWritten(id) { const seen = new Set(); let n = id; while (this.parent.has(n)) { if (seen.has(n)) return false; seen.add(n); n = this.parent.get(n); } return true; }
    closed() { const names = new Set(this.defs.keys()); return this.routes.every(r => names.has(r.fromNode) && names.has(r.toNode)) && [...this.nodes.values()].every(n => !n.USE || names.has(n.USE)); }
    acyclic() { return [...this.nodes.keys()].every(id => this.isWritten(id)); }
  }

  // helpers an agent would make as several calls
  const box = (s, name, color, x, y = 0.5) => {
    const t = s.create('Transform', { translation: `${x} ${y} 0` }); s.def(t, name);
    const sh = s.create('Shape'), ap = s.create('Appearance'), m = s.create('Material', { diffuseColor: color }), g = s.create('Box', { size: '1 1 1' });
    s.addChild(t, sh); s.addChild(sh, ap); s.addChild(ap, m); s.addChild(sh, g); return t;
  };
  const animate = (s, target) => {
    const c = s.create('TimeSensor', { cycleInterval: '3', loop: 'true' }); s.def(c, 'Clock');
    const i = s.create('PositionInterpolator', { key: '0 0.5 1', keyValue: '-2 0.5 0 0 0.5 0 -2 0.5 0' }); s.def(i, 'Mover');
    s.addRoute(c, 'fraction_changed', i, 'set_fraction'); s.addRoute(i, 'value_changed', target, 'set_translation'); return c;
  };
  const YEL = '1 0.85 0', RED = '0.85 0.15 0.1', BLU = '0.15 0.35 0.9', GRN = '0.1 0.6 0.35';
  const SC = [
    { id: 'remove', title: 'Remove a node a ROUTE targets', lean: 'remove_breaks_closure', fix: 'removeNode_closed',
      say: 'A clock drives a door back and forth. The agent removes the door.',
      steps: [['build Door: a yellow box', 'create_node ×5, def_node, add_child ×4', s => (s.v.door = box(s, 'Door', YEL, -2))],
        ['animate Door with Clock → Mover', 'create_node ×2, def_node ×2, add_route ×2', s => animate(s, s.v.door)],
        ['remove_node(Door)', '', s => s.remove(s.v.door)]] },
    { id: 'reuse', title: '…then reuse the freed name', lean: 'remove_then_reuse_retargets', fix: 'removeNode_closed',
      say: 'Same as before, then the agent builds a red crane and happens to call it Door. Watch which box moves.',
      steps: [['build Door: a yellow box', 'create_node ×5, def_node, add_child ×4', s => (s.v.door = box(s, 'Door', YEL, -2))],
        ['animate Door with Clock → Mover', 'create_node ×2, def_node ×2, add_route ×2', s => animate(s, s.v.door)],
        ['remove_node(Door)', '', s => s.remove(s.v.door)],
        ['build a red crane and DEF it Door', 'create_node ×5, def_node, add_child ×4', s => (s.v.crane = box(s, 'Door', RED, 2, 2))]] },
    { id: 'rename', title: 'Rename a DEF a ROUTE uses', lean: 'rename_breaks_closure', fix: 'defNode_closed',
      say: 'The agent renames the clock from Clock to DoorClock.',
      steps: [['build Door: a yellow box', 'create_node ×5, def_node, add_child ×4', s => (s.v.door = box(s, 'Door', YEL, -2))],
        ['animate Door with Clock → Mover', 'create_node ×2, def_node ×2, add_route ×2', s => (s.v.clock = animate(s, s.v.door))],
        ['def_node(Clock, "DoorClock")', '', s => s.def(s.v.clock, 'DoorClock')]] },
    { id: 'use', title: 'Remove a DEF that a USE copies', lean: 'remove_leaves_dangling_use', fix: 'fixed_remove_refuses_shared',
      say: 'A green panel is DEF’d once and USE’d a second time, inside a Transform moved to the right. The agent removes the original.',
      steps: [['build Panel: a green box Shape, DEF Panel, in a Group', 'create_node ×5, def_node, add_child ×4', s => {
          const g = s.create('Group'), sh = s.create('Shape'), ap = s.create('Appearance'), m = s.create('Material', { diffuseColor: GRN }), b = s.create('Box', { size: '1 1 1' });
          s.def(sh, 'Panel'); s.addChild(g, sh); s.addChild(sh, ap); s.addChild(ap, m); s.addChild(sh, b); s.v.panel = sh; }],
        ['use_node("Panel") inside a Transform at x = 2', 'create_node, use_node, add_child', s => { const t = s.create('Transform', { translation: '2 0.5 0' }); s.addChild(t, s.use('Panel')); }],
        ['remove_node(Panel)', '', s => s.remove(s.v.panel)]] },
    { id: 'cycle', title: 'Put a Group inside its own child', lean: 'add_child_makes_cycle', fix: null,
      say: 'Two Groups, each holding a box; B is inside A. The agent then puts A inside B.',
      steps: [['Group A with a blue box', 'create_node ×5, add_child ×4', s => { s.v.a = s.create('Group'); const t = box(s, 'BoxA', BLU, -1.5); s.addChild(s.v.a, t); }],
        ['Group B with a yellow box, inside A', 'create_node ×5, add_child ×5', s => { s.v.b = s.create('Group'); const t = box(s, 'BoxB', YEL, 1.5); s.addChild(s.v.b, t); s.addChild(s.v.a, s.v.b); }],
        ['add_child(B, A)', '', s => s.addChild(s.v.b, s.v.a)]] },
    { id: 'sfnode', title: 'Two Materials into one SFNode field', lean: null, fix: null,
      say: 'The agent adds a red Material to a box, then a blue one to the same Appearance, meaning to change its colour.',
      steps: [['a box Shape with an Appearance', 'create_node ×4, add_child ×3', s => { const t = s.create('Transform', { translation: '0 0.5 0' }), sh = s.create('Shape'); s.v.ap = s.create('Appearance'); s.addChild(t, sh); s.addChild(sh, s.v.ap); s.addChild(sh, s.create('Box', { size: '1.4 1.4 1.4' })); }],
        ['add_child(Appearance, Material red)', '', s => s.addChild(s.v.ap, s.create('Material', { diffuseColor: RED }))],
        ['add_child(Appearance, Material blue)', '', s => s.addChild(s.v.ap, s.create('Material', { diffuseColor: BLU }))]] }
  ];

  function run(sc, fixed) {
    const s = new Scene(fixed); s.v = {}; const log = [];
    for (const [what, calls, f] of sc.steps) {
      try { const r = f(s); log.push({ what, calls, ok: true, note: Array.isArray(r) && r.length ? `Removed, and the ${r.length} ROUTE(s) that touched it: ${r.map(x => `${x.fromNode}.${x.fromField} → ${x.toNode}.${x.toField}`).join('; ')}` : '' }); }
      catch (e) { if (!(e instanceof SceneError)) throw e; log.push({ what, calls, ok: false, note: e.message }); }
    }
    const out = s.xml(), v = s.validate(out);
    // what actually happened, which the validator may not see
    const truth = [];
    for (const r of s.routes) { const now = s.defs.get(r.toNode); if (now && now !== r.meant) truth.push(`The ROUTE written to drive the door now drives a different node (${s.nodes.get(now).type} “${r.toNode}”).`); }
    for (const t of ['Group', 'Material']) { const n = [...s.nodes.values()].filter(x => x.type === t && !x.USE).length, w = out.written[t] || 0; if (w < n) truth.push(`${n} ${t}s in the scene, ${w} written to the file.`); }
    return { s, log, out, v, truth, closed: s.closed(), acyclic: s.acyclic() };
  }

  // ---------- page ----------
  let B = null, cur = SC[1], mode = 'old', xok = false;
  const env = "<NavigationInfo type='\"EXAMINE\" \"ANY\"' headlight='false'/><Viewpoint position='0 3.2 9.5' orientation='1 0 0 -0.3'/><Background skyColor='0.847 0.847 0.831'/>" +
    "<DirectionalLight direction='-0.3 -1 -0.5' intensity='0.85'/><DirectionalLight direction='0.6 -0.2 0.7' intensity='0.35'/><Transform translation='0 -0.02 0'><Shape><Appearance><Material diffuseColor='0.72 0.72 0.69'/></Appearance><Box size='12 0.04 6'/></Shape></Transform>";
  async function render(r) {
    if (!xok) return;
    const inner = r.out.hasScene ? r.out.text.replace(/^[\s\S]*?<Scene>\n/, '').replace(/ {2}<\/Scene>[\s\S]*$/, '') : '';
    const xml = `<X3D profile='Full' version='4.0'><Scene>${env}${inner}</Scene></X3D>`;
    try { const sc = await B.createX3DFromString(xml); await B.replaceWorld(sc); $('#xerr').hidden = true; }
    catch (e) { $('#xerr').hidden = false; $('#xerr').textContent = 'X_ITE would not load this file: ' + String(e && e.message || e).split('\n')[0].slice(0, 200); await B.replaceWorld(await B.createX3DFromString(`<X3D profile='Full' version='4.0'><Scene>${env}</Scene></X3D>`)); }
  }
  const verdict = r => {
    const vtxt = r.v.raised ? `<span class="st bad">raised</span> ${esc(r.v.raised)}` : r.v.errors.length ? `<span class="st bad">${r.v.errors.length} error${r.v.errors.length > 1 ? 's' : ''}</span> ${r.v.errors.map(esc).join(' ')}` : '<span class="st ok">0 errors</span>';
    const lean = r.closed && r.acyclic ? '<span class="st ok">holds</span> every ROUTE and USE names a live DEF, and no node is inside itself' : `<span class="st bad">fails</span> ${!r.closed ? 'a ROUTE or USE names a DEF that is gone' : 'the node graph has a cycle'}`;
    const truth = r.truth.length ? r.truth.map(t => `<span class="st bad">silent</span> ${esc(t)}`).join('<br>') : (r.log.some(l => !l.ok) ? '<span class="st ok">refused</span> the editor said no, so nothing was lost' : '<span class="st ok">as asked</span> the file holds what the agent asked for');
    return `<table><tbody><tr><th>Validator</th><td>${vtxt}</td></tr><tr><th>Lean closure</th><td>${lean}</td></tr><tr><th>What really happened</th><td>${truth}</td></tr></tbody></table>`;
  };
  function draw() {
    const r = run(cur, mode === 'fix');
    $$('#scen button').forEach(b => b.setAttribute('aria-pressed', b.dataset.id === cur.id));
    $$('#mode button').forEach(b => b.setAttribute('aria-pressed', b.dataset.m === mode));
    $('#say').textContent = cur.say;
    $('#steps').innerHTML = r.log.map((l, i) => `<li class="${l.ok ? '' : 'no'}"><b>${esc(l.what)}</b>${l.calls ? ` <span class="note">(${esc(l.calls)})</span>` : ''}${l.note ? `<br><span class="${l.ok ? 'note' : 'refuse'}">${l.ok ? '' : 'refused: '}${esc(l.note)}</span>` : ''}</li>`).join('');
    $('#verdict').innerHTML = verdict(r);
    $('#code').textContent = r.out.text;
    const th = mode === 'fix' ? cur.fix : cur.lean;
    $('#leanref').innerHTML = th ? `Lean: <a href="../theorems/#${encodeURIComponent('X3DSpec.MCP.' + th)}"><code>${th}</code></a>` : 'Lean: not modelled (the probe in the repository covers it)';
    render(r);
  }
  $('#scen').innerHTML = SC.map((s, i) => `<button type="button" class="btn" data-id="${s.id}"><span class="note mono">${i + 1}</span> ${esc(s.title)}</button>`).join('');
  $('#scen').addEventListener('click', e => { const b = e.target.closest('button'); if (b) { cur = SC.find(s => s.id === b.dataset.id); draw(); } });
  $('#mode').addEventListener('click', e => { const b = e.target.closest('button'); if (b) { mode = b.dataset.m; draw(); } });
  // summary table: every scenario, both editors
  $('#all').innerHTML = SC.map((s, i) => { const a = run(s, false), b = run(s, true);
    const cell = r => r.v.raised ? '<span class="st bad">raised</span>' : r.truth.length ? '<span class="st bad">silent</span>' : r.v.errors.length ? `<span class="st gap">${r.v.errors.length} error${r.v.errors.length > 1 ? 's' : ''}</span>` : r.log.some(l => !l.ok) ? '<span class="st ok">refused</span>' : '<span class="st ok">clean</span>';
    return `<tr><td>${i + 1}. ${esc(s.title)}</td><td>${cell(a)}</td><td>${cell(b)}</td></tr>`; }).join('');
  window.__mcpDemo = { run, SC };
  const startX = () => {
    if (!window.X3D) { $('#stage').innerHTML = '<p class="nogl">The X_ITE script did not load, so there is no live view. Everything else on this page still runs.</p>'; draw(); return; }
    let done = false; const go = () => { if (!done) { done = true; draw(); } };
    X3D(() => { try { B = X3D.getBrowser('#x3d'); xok = true; } catch (e) { $('#stage').innerHTML = `<p class="nogl">The live X3D view could not start here (${esc(e.message)}).</p>`; } go(); },
      e => { $('#stage').innerHTML = `<p class="nogl">The live X3D view could not start here (${esc(String(e && e.message || 'no WebGL 2'))}).</p>`; go(); });
    setTimeout(go, 15000);
  };
  startX();
})();
