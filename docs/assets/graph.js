/* The loom graph (theorems, spec clauses, findings, modules) as a live X3D scene in X_ITE.
   graphScene(canvasSel, data, {onPick, rotate}) -> Promise<{highlight(id), nodes}> */
window.LoomGraph = (() => {
  const esc = s => String(s).replace(/[&<>"']/g, c => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' }[c]));
  const PAL = ['#2f5fd0', '#0f8a6a', '#b0368f', '#d0711c', '#6a4fc9', '#2b8fb8', '#7c8a12', '#a14b2e', '#4b5563'];
  const hex = h => [1, 3, 5].map(i => (parseInt(h.slice(i, i + 2), 16) / 255).toFixed(3)).join(' ');
  function rng(seed) { let s = seed >>> 0; return () => ((s = (s * 1664525 + 1013904223) >>> 0) / 4294967296); }
  // hubs on a sphere, each module's theorems on a shell around its hub, clauses and findings
  // just outside what they link to: the same picture on every load
  function fib(k, n) { const y = 1 - 2 * (k + 0.5) / n, r = Math.sqrt(1 - y * y), t = k * 2.39996; return [Math.cos(t) * r, y, Math.sin(t) * r]; }
  function layout(nodes, edges) {
    const idx = new Map(nodes.map((d, i) => [d.id, i])), P = new Array(nodes.length);
    const hubs = nodes.filter(d => d.kind === 'Module');
    hubs.forEach((h, k) => { P[idx.get(h.id)] = fib(k, hubs.length).map(v => v * 4.4); });
    for (const h of hubs) {
      const hp = P[idx.get(h.id)], kids = edges.filter(e => e.src === h.id && e.rel === 'contains').map(e => idx.get(e.dst));
      const rad = 0.75 + 0.11 * Math.sqrt(kids.length);
      kids.forEach((i, k) => { P[i] = fib(k, kids.length).map((v, a) => hp[a] + v * rad); });
    }
    nodes.forEach((d, i) => {
      if (P[i]) return;
      const nb = edges.filter(e => e.src === d.id || e.dst === d.id).map(e => idx.get(e.src === d.id ? e.dst : e.src)).filter(j => P[j]);
      const c = nb.length ? [0, 1, 2].map(a => nb.reduce((s, j) => s + P[j][a], 0) / nb.length) : [0, 0, 0];
      const L = Math.hypot(...c) || 1, out = d.kind === 'Finding' ? 1.05 : 0.8;
      P[i] = c.map(v => v + v / L * out);
    });
    // nudge apart anything closer than 0.45
    for (let it = 0; it < 60; it++) for (let i = 0; i < P.length; i++) for (let j = i + 1; j < P.length; j++) {
      const d = [0, 1, 2].map(a => P[i][a] - P[j][a]), L = Math.hypot(...d);
      if (L < 0.45) { const f = (0.45 - L) / 2 / (L || 1e-3); for (let a = 0; a < 3; a++) { P[i][a] += d[a] * f; P[j][a] -= d[a] * f; } }
    }
    return P;
  }
  function moduleColor(mods) { const m = new Map(); [...mods].sort().forEach((x, i) => m.set(x, PAL[i % PAL.length])); return m; }
  const short = id => id.replace(/^ISO\/IEC 19775-1 /, '').replace(/^Module: X3DSpec\./, '').replace(/^Finding: /, '');
  function sceneXML(nodes, edges, P, mc, rotate) {
    const idx = new Map(nodes.map((d, i) => [d.id, i]));
    const lines = edges.map(e => [idx.get(e.src), idx.get(e.dst)]).filter(e => e[0] != null && e[1] != null);
    const pts = P.map(p => p.map(v => v.toFixed(3)).join(' ')).join(', ');
    let x = "<X3D profile='Full' version='4.0'><Scene><Background skyColor='0.847 0.847 0.831'/>" +
      "<NavigationInfo type='\"EXAMINE\" \"ANY\"'/><Viewpoint description='Graph' position='0 0 17' fieldOfView='0.7'/>" +
      "<DirectionalLight direction='-0.4 -0.6 -0.7' intensity='0.9'/><DirectionalLight direction='0.5 0.3 0.6' intensity='0.35'/>" +
      "<Transform DEF='ROT'><Shape><Appearance><Material emissiveColor='0.42 0.42 0.4' diffuseColor='0 0 0'/></Appearance>" +
      `<IndexedLineSet coordIndex='${lines.map(l => l.join(' ') + ' -1').join(' ')}'><Coordinate point='${pts}'/></IndexedLineSet></Shape>`;
    nodes.forEach((d, i) => {
      const col = d.kind === 'SpecClause' ? '#ffe600' : d.kind === 'Finding' ? '#c4261b' : mc.get(d.module || d.id.replace(/^Module: /, '')) || '#666666';
      const geo = d.kind === 'SpecClause' ? "<Box size='0.46 0.46 0.46'/>" : d.kind === 'Finding' ? "<Box size='0.36 0.36 0.36'/>" : d.kind === 'Module' ? "<Sphere radius='0.3'/>" : "<Sphere radius='0.17'/>";
      const rot = d.kind === 'Finding' ? " rotation='1 1 0 0.9553'" : '';
      x += `<Transform translation='${P[i].map(v => v.toFixed(3)).join(' ')}'${rot}><TouchSensor DEF='T${i}' description='${esc(short(d.id))}'/>` +
        `<Shape><Appearance><Material DEF='M${i}' diffuseColor='${hex(col)}' specularColor='0.25 0.25 0.25' shininess='0.3'/></Appearance>${geo}</Shape>`;
      if (d.kind === 'Module' || d.kind === 'SpecClause') x += `<Billboard axisOfRotation='0 0 0'><Transform translation='0 ${d.kind === 'Module' ? 1.35 : -0.5} 0'><Shape><Appearance><Material diffuseColor='0 0 0' emissiveColor='0.08 0.08 0.08'/></Appearance><Text string='"${esc(short(d.id)).slice(0, 34)}"'><FontStyle family='"SANS"' size='${d.kind === 'Module' ? 0.4 : 0.3}' justify='"MIDDLE" "MIDDLE"'/></Text></Shape></Transform></Billboard>`;
      x += '</Transform>';
    });
    x += "</Transform><TimeSensor DEF='CLK' cycleInterval='90' loop='true' enabled='" + (rotate ? 'true' : 'false') + "'/>" +
      "<OrientationInterpolator DEF='OI' key='0 0.5 1' keyValue='0 1 0 0, 0 1 0 3.14159, 0 1 0 6.28318'/>" +
      "<ROUTE fromNode='CLK' fromField='fraction_changed' toNode='OI' toField='set_fraction'/><ROUTE fromNode='OI' fromField='value_changed' toNode='ROT' toField='set_rotation'/></Scene></X3D>";
    return x;
  }
  async function mount(sel, data, opt = {}) {
    const nodes = data.nodes, P = layout(nodes, data.edges);
    const mc = moduleColor(new Set(nodes.filter(n => n.kind === 'Theorem').map(n => n.module)));
    const api = { nodes, colors: mc, highlight() {}, setRotate() {}, ok: false };
    if (!window.X3D) { opt.fail && opt.fail('the X_ITE script did not load'); return api; }
    await new Promise(res => { let done = false; const fin = () => { if (!done) { done = true; res(); } };
      X3D(fin, e => { opt.fail && opt.fail(String(e && e.message || 'no WebGL 2')); fin(); }); setTimeout(fin, 15000); });
    let B;
    try { B = X3D.getBrowser(sel); } catch (e) { opt.fail && opt.fail(e.message); return api; }
    const rotate = opt.rotate && !matchMedia('(prefers-reduced-motion: reduce)').matches;
    const scene = await B.createX3DFromString(sceneXML(nodes, data.edges, P, mc, rotate));
    await B.replaceWorld(scene);
    const S = B.currentScene;
    nodes.forEach((d, i) => S.getNamedNode('T' + i).addFieldCallback('pick', 'touchTime', () => opt.onPick && opt.onPick(d)));
    let lit = -1;
    api.highlight = id => {
      if (lit >= 0) { const m = S.getNamedNode('M' + lit); m.emissiveColor = new X3D.SFColor(0, 0, 0); }
      lit = nodes.findIndex(n => n.id === id);
      if (lit >= 0) { const m = S.getNamedNode('M' + lit); m.emissiveColor = new X3D.SFColor(0.9, 0.82, 0); }
    };
    api.setRotate = on => { S.getNamedNode('CLK').enabled = !!on; };
    api.ok = true;
    return api;
  }
  return { mount, short, PAL };
})();
