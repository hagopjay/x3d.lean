{
const $ = (s, r = document) => r.querySelector(s), $$ = (s, r = document) => [...r.querySelectorAll(s)];
const esc = s => String(s).replace(/[&<>"']/g, c => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' }[c]));
const wait = ms => new Promise(r => setTimeout(r, ms));
const frames = n => new Promise(r => { let k = 0; const f = () => (++k >= n ? r() : requestAnimationFrame(f)); requestAnimationFrame(f); });
const sci = x => { const a = Math.abs(x); return a === 0 ? '0' : a < 1e-3 || a >= 1e5 ? x.toExponential(1) : (+x.toFixed(3)).toString(); };
const reduced = matchMedia('(prefers-reduced-motion: reduce)').matches;
const radio = name => ($(`input[name="${name}"]:checked`) || {}).value;

/* ---------- X3D browser ---------- */
let B = null, S = null, xok = false, worldLab = null;
async function loadWorld(xml) {
  const scene = await B.createX3DFromString(xml);
  await B.replaceWorld(scene);
  S = B.currentScene;
  await frames(3);
  return S;
}
const nn = name => S.getNamedNode(name);
const xnow = () => (B && B.getCurrentTime ? B.getCurrentTime() : Date.now() / 1000);
const V3 = (x, y, z) => new X3D.SFVec3f(x, y, z);
const COL = (r, g, b) => new X3D.SFColor(r, g, b);
const BG = "<Background skyColor='0.847 0.847 0.831'/>";
const head = "<X3D profile='Full' version='4.0'><Scene>";

/* ---------- verifier panel ---------- */
const STL = { idle: 'not run', ok: 'holds', bad: 'fails', gap: 'reading differs', na: 'n/a' };
let VER = [], open = new Set();
function setTheorems(list) { VER = list.map(t => ({ ...t, st: 'idle', det: t.hint || '' })); drawVer(); }
function mark(id, st, det) { const t = VER.find(x => x.id === id); if (!t) return; t.st = st; t.det = det || ''; drawVer(); }
function drawVer() {
  $('#ver').innerHTML = VER.map(t => `<li class="th ${t.st}" data-id="${t.id}"><span class="dot" aria-hidden="true"></span><div><p class="says">${esc(t.says)}</p><p class="meta"><code>${esc(t.lean)}</code>${t.clause ? ` · ${esc(t.clause)}` : ''}${t.kind ? ` · ${esc(t.kind)}` : ''}</p>${t.det ? `<p class="det">${esc(t.det)}</p>` : ''}<details${open.has(t.id) ? ' open' : ''}><summary>Lean statement</summary><pre>${esc(t.stmt)}</pre></details></div><span class="st">${STL[t.st]}</span></li>`).join('');
  const c = k => VER.filter(t => t.st === k).length;
  $('#score').innerHTML = `<span><b>${c('ok')}</b>hold</span><span><b>${c('bad')}</b>fail</span>${c('gap') ? `<span><b>${c('gap')}</b>differ</span>` : ''}`;
}
$('#ver').addEventListener('toggle', e => { const li = e.target.closest('li'); if (!li) return; e.target.open ? open.add(li.dataset.id) : open.delete(li.dataset.id); }, true);
function log(text, cls) {
  const el = $('#log'), line = document.createElement('div');
  if (cls) line.className = cls;
  line.textContent = text;
  el.prepend(line);
  while (el.childNodes.length > 80) el.lastChild.remove();
}
function cap(html) { $('#cap').innerHTML = html; }
function ov(html) { $('#ov').innerHTML = html; }

/* =====================================================================
   1. ROUTE cascade  (Events/Cascade.lean)
   ===================================================================== */
const CA = { routes: [], inj: [0], sel: null, h: [], glow: [0, 0, 0, 0, 0, 0], mats: [], sn: [], last: null, busy: false };
const VALS = [1.6, 0.6, 1.25];
const PRE = {
  loop: { r: [[0, 1], [1, 2], [2, 0], [1, 3], [2, 3], [3, 4]], i: [0] },
  fanin: { r: [[1, 3], [2, 3], [3, 4]], i: [1, 2] },
  diamond: { r: [[0, 1], [0, 2], [1, 3], [2, 3]], i: [0] },
  two: { r: [[0, 1], [1, 0], [1, 2], [2, 3], [3, 4], [4, 2], [4, 5]], i: [0] },
  chain: { r: [[0, 1], [1, 2], [2, 3], [3, 4], [4, 5]], i: [0] },
  none: { r: [], i: [0] }
};
const MAXR = 16;
const cpos = i => { const a = Math.PI / 2 - i * Math.PI / 3; return [3.2 * Math.cos(a), 3.2 * Math.sin(a)]; };
const caXML = () => head + BG + "<NavigationInfo type='\"NONE\"'/><Viewpoint position='0 0 12.5' fieldOfView='0.7854'/>" +
  [0, 1, 2, 3, 4, 5].map(i => { const [x, y] = cpos(i); return `<Transform translation='${x} ${y} 0'><TouchSensor DEF='K${i}' description='node ${i}'/><Transform DEF='S${i}'><Shape><Appearance><Material DEF='M${i}' diffuseColor='0.16 0.16 0.16' specularColor='0.35 0.35 0.35' shininess='0.4'/></Appearance><Sphere radius='0.42'/></Shape></Transform></Transform>`; }).join('') +
  [...Array(MAXR)].map((_, k) => `<Transform DEF='R${k}' scale='0 0 0'><Shape><Appearance><Material DEF='RM${k}' diffuseColor='0 0 0' emissiveColor='0.45 0.45 0.43'/></Appearance><Cylinder radius='0.035' height='1'/></Shape></Transform><Transform DEF='A${k}' scale='0 0 0'><Shape><Appearance><Material DEF='AM${k}' diffuseColor='0 0 0' emissiveColor='0.45 0.45 0.43'/></Appearance><Cone bottomRadius='0.14' height='0.34'/></Shape></Transform>`).join('') +
  '</Scene></X3D>';

const CA_TH = [
  { id: 'c-le', says: 'Each ROUTE fires at most once, so a cascade delivers at most one event per ROUTE.', lean: 'fired_le_routes', clause: '4.4.8.3', stmt: '(cascade (init routes ev)).fired.length ≤ routes.length', hint: '' },
  { id: 'c-reach', says: 'The nodes that get events are exactly the nodes reachable from the injected ones.', lean: 'terminal_events_eq_reach', clause: '4.4.8.3', stmt: 'Run (init routes ev) s → Terminal s →\n  ∀ x, x ∈ s.events ↔ Reach routes ev x' },
  { id: 'c-fired', says: 'When a cascade ends, every ROUTE whose source got an event has fired, once.', lean: 'terminal_fired_iff', clause: '4.4.8.3', stmt: 'Run (init routes ev) s → Terminal s →\n  ∀ q ∈ routes, (q ∈ s.remaining ↔ ¬ Reach routes ev q.src)' },
  { id: 'c-fan', says: 'Fan-in results depend on firing order; the spec allows every order.', lean: 'fan_in_order_dependent', clause: '4.4.8.3', stmt: '∃ s₁ s₂, two legal runs of fanIn that end with\n  node 2 = 20 and node 2 = 10 respectively' }
];

function caDraw(state) { // state: per-route 'idle'|'fired'|'miss'
  if (!xok || worldLab !== 'cascade') return;
  const R = CA.routes, has = (a, b) => R.some(r => r[0] === a && r[1] === b);
  for (let k = 0; k < MAXR; k++) {
    const Rk = nn('R' + k), Ak = nn('A' + k);
    if (k >= R.length) { Rk.scale = V3(0, 0, 0); Ak.scale = V3(0, 0, 0); continue; }
    const [a, b] = R[k], pa = cpos(a), pb = cpos(b);
    let dx = pb[0] - pa[0], dy = pb[1] - pa[1]; const L = Math.hypot(dx, dy); dx /= L; dy /= L;
    const off = has(b, a) ? 0.16 : 0, px = -dy * off, py = dx * off;
    const s = [pa[0] + dx * 0.5 + px, pa[1] + dy * 0.5 + py], e = [pb[0] - dx * 0.7 + px, pb[1] - dy * 0.7 + py];
    const len = Math.hypot(e[0] - s[0], e[1] - s[1]), ang = Math.atan2(dy, dx) - Math.PI / 2;
    Rk.translation = V3((s[0] + e[0]) / 2, (s[1] + e[1]) / 2, 0); Rk.rotation = new X3D.SFRotation(0, 0, 1, ang); Rk.scale = V3(1, len, 1);
    Ak.translation = V3(e[0], e[1], 0); Ak.rotation = new X3D.SFRotation(0, 0, 1, ang); Ak.scale = V3(1, 1, 1);
    const st = (state && state[k]) || 'idle';
    const c = st === 'fired' ? [0.05, 0.05, 0.05] : st === 'miss' ? [0.85, 0.15, 0.1] : [0.5, 0.5, 0.48];
    nn('RM' + k).emissiveColor = COL(...c);
    nn('AM' + k).emissiveColor = st === 'fired' ? COL(1, 0.9, 0) : COL(...c);
  }
}
function caLabels() {
  if (worldLab !== 'cascade') return;
  const el = $('#x3d'), w = el.clientWidth, h = el.clientHeight, sc = (Math.min(w, h) / 2) / (12.5 * Math.tan(0.3927));
  ov([0, 1, 2, 3, 4, 5].map(i => { const [x, y] = cpos(i); const inj = CA.inj.indexOf(i); return `<span style="left:${w / 2 + x * 1.24 * sc}px;top:${h / 2 - y * 1.24 * sc}px">${i}${inj > -1 ? ` · in ${VALS[inj]}` : ''}</span>`; }).join(''));
}
function caUI() {
  $('#ca-inj').innerHTML = [0, 1, 2, 3, 4, 5].map(i => `<button class="chip" data-i="${i}" aria-pressed="${CA.inj.includes(i)}" aria-label="Inject at node ${i}">${i}</button>`).join('');
  $('#ca-routes').textContent = CA.routes.length ? 'ROUTEs: ' + CA.routes.map(([a, b]) => `${a}→${b}`).join(', ') + (CA.sel !== null ? `  ·  from ${CA.sel}: click a target` : '') : 'No ROUTEs yet: click two spheres.';
  caLabels(); caDraw(null);
}
$('#ca-inj').addEventListener('click', e => {
  const b = e.target.closest('button'); if (!b) return; const i = +b.dataset.i;
  CA.inj = CA.inj.includes(i) ? CA.inj.filter(x => x !== i) : CA.inj.length < 3 ? [...CA.inj, i] : CA.inj;
  caUI();
});
function caPick(i) {
  if (CA.busy) return;
  if (CA.sel === null) { CA.sel = i; } else if (CA.sel === i) { CA.sel = null; } else {
    const k = CA.routes.findIndex(r => r[0] === CA.sel && r[1] === i);
    if (k > -1) CA.routes.splice(k, 1); else if (CA.routes.length < MAXR) CA.routes.push([CA.sel, i]);
    log(`${k > -1 ? 'removed' : 'added'} ROUTE ${CA.sel}→${i}`);
    CA.sel = null;
  }
  for (let n = 0; n < 6; n++) CA.glow[n] = Math.max(CA.glow[n], 0);
  caUI();
}
$('#ca-preset').addEventListener('change', e => { const p = PRE[e.target.value]; CA.routes = p.r.map(r => r.slice()); CA.inj = p.i.slice(); CA.sel = null; caUI(); log(`preset: ${e.target.selectedOptions[0].text}`); });

function reach(R, inj) { const s = new Set(inj.map(e => e[0])); let ch = true; while (ch) { ch = false; for (const [a, b] of R) if (s.has(a) && !s.has(b)) { s.add(b); ch = true; } } return s; }
function caModel(R, inj, impl, sched) {
  const ev = inj.map(e => e.slice()), val = {}, fired = [];
  inj.forEach(([n, v]) => (val[n] = v));
  if (impl === 'noloop') { // every event follows every route out of its node, no once-per-timestamp rule
    const q = inj.map(e => e.slice()); let over = false;
    while (q.length && !over) {
      const [a, v] = q.shift();
      R.forEach(([s, b], i) => { if (over || s !== a) return; if (fired.length >= 60) { over = true; return; } fired.push(i); ev.push([b, v]); val[b] = v; q.push([b, v]); });
    }
    return { ev, fired, val, over };
  }
  const rem = R.map((_, i) => i).filter(i => impl !== 'fanout' || R.findIndex(r => r[0] === R[i][0]) === i);
  for (;;) {
    const en = rem.filter(i => ev.some(e => e[0] === R[i][0]));
    if (!en.length) break;
    const k = sched === 'random' ? en[Math.random() * en.length | 0] : en[0];
    rem.splice(rem.indexOf(k), 1); fired.push(k);
    const [a, b] = R[k]; ev.push([b, val[a]]); val[b] = val[a];
  }
  return { ev, fired, val, over: false };
}
function allFinals(R, inj) { // every schedule under the once-per-ROUTE rule
  const out = {}, seen = new Set(); let budget = 40000;
  const go = (rem, val, got) => {
    if (--budget < 0) return;
    const key = rem.join(',') + '|' + JSON.stringify(val); if (seen.has(key)) return; seen.add(key);
    const en = rem.filter(i => got.has(R[i][0]));
    if (!en.length) { for (const n in val) (out[n] = out[n] || new Set()).add(val[n]); return; }
    for (const k of en) { const [a, b] = R[k]; const g = new Set(got); g.add(b); go(rem.filter(i => i !== k), { ...val, [b]: val[a] }, g); }
  };
  const v0 = {}; inj.forEach(([n, v]) => (v0[n] = v));
  go(R.map((_, i) => i), v0, new Set(inj.map(e => e[0])));
  return { out, done: budget >= 0 };
}
async function caXite(R, inj) {
  for (const h of CA.h) try { S.deleteRoute(h); } catch (e) { }
  CA.h = [];
  CA.sn.forEach(s => (s.scale = V3(1, 1, 1)));
  await frames(3);
  for (const [a, b] of R) CA.h.push(S.addRoute(CA.sn[a], 'scale_changed', CA.sn[b], 'set_scale'));
  await frames(2);
  CA.rec = [];
  for (const [i, v] of inj) CA.sn[i].scale = V3(v, v, v);
  await frames(5);
  const ev = CA.rec; CA.rec = null;
  const val = {}; ev.forEach(([n, v]) => (val[n] = v));
  return { ev, fired: null, val, over: false };
}
function caCheck(T, R, inj, impl) {
  const del = T.ev.length - inj.length, name = impl === 'xite' ? 'X_ITE' : impl === 'lean' ? 'The model' : 'This mutant';
  const Rs = reach(R, inj), got = new Set(T.ev.map(e => e[0]));
  const cnt = n => T.ev.filter(e => e[0] === n).length, cap = n => inj.filter(e => e[0] === n).length + R.filter(([a, b]) => b === n && Rs.has(a)).length;
  const over2 = [0, 1, 2, 3, 4, 5].filter(n => cnt(n) > cap(n));
  if (T.over) mark('c-le', 'bad', `Stopped after ${del} deliveries for ${R.length} ROUTEs and still going: without the one-event-per-field rule a loop never ends.`);
  else if (over2.length) mark('c-le', 'bad', over2.map(n => `node ${n} got ${cnt(n)} events but has only ${cap(n) - inj.filter(e => e[0] === n).length} incoming ROUTE${cap(n) === 1 ? '' : 's'} with a live source (${R.filter(([a, b]) => b === n && Rs.has(a)).map(([a, b]) => `${a}→${b}`).join(', ')})`).join('; ') + '. So the source sent two events from one field in one timestamp. 4.4.8.3: nodes "shall produce at most one event per field per timestamp".');
  else mark('c-le', del <= R.length ? 'ok' : 'bad', `${del} deliveries for ${R.length} ROUTEs, none twice.`);
  const miss = [...Rs].filter(x => !got.has(x)), extra = [...got].filter(x => !Rs.has(x));
  const fmtS = s => '{' + [...s].sort((a, b) => a - b).join(', ') + '}';
  mark('c-reach', miss.length || extra.length ? 'bad' : 'ok', miss.length || extra.length ? `Reach is ${fmtS(Rs)} but events reached ${fmtS(got)}. Missing: ${miss.join(', ') || 'none'}.` : `Events reached ${fmtS(got)}, exactly the reachable set.`);
  const routeState = R.map(([a]) => (Rs.has(a) ? 'fired' : 'idle'));
  if (T.over) { mark('c-fired', 'bad', 'The cascade never reached a terminal state.'); }
  else {
    const bad = [];
    for (let n = 0; n < 6; n++) {
      const exp = inj.filter(e => e[0] === n).length + R.filter(([a, b]) => b === n && Rs.has(a)).length;
      const g = T.ev.filter(e => e[0] === n).length;
      if (exp !== g) bad.push([n, g, exp]);
    }
    if (T.fired) { R.forEach((r, i) => (routeState[i] = T.fired.includes(i) ? 'fired' : Rs.has(r[0]) ? 'miss' : 'idle')); }
    else { over2.forEach(n => R.forEach(([a, b], i) => { if (b === n && Rs.has(a)) routeState[i] = 'miss'; })); bad.forEach(([n, g, exp]) => R.forEach(([a, b], i) => { if (b === n && Rs.has(a) && g < exp) routeState[i] = 'miss'; })); }
    const short = bad.filter(([, g, e]) => g < e);
    if (!short.length) mark('c-fired', 'ok', bad.length ? 'Every enabled ROUTE fired at least once (the extra events are counted above).' : 'Every enabled ROUTE fired once; event counts per node match.');
    else if (bad.length !== short.length && impl === 'xite') {
      const into = short.map(([n]) => R.filter(([a, b]) => b === n && Rs.has(a)).map(([a, b]) => `${a}→${b}`).join(', ')).join('; ');
      mark('c-fired', 'gap', `${short.map(([n, g, e]) => `node ${n}: ${g} event${g === 1 ? '' : 's'}, the rule gives ${e}`).join('; ')}. X_ITE doesn't fire ${into}: it won't send an event back into a field the cascade already passed through. The spec's rule, one event per field per timestamp, stops the loop one step later, at that node's output.`);
    }
    else {
      const txt = bad.map(([n, g, e]) => `node ${n}: ${g} event${g === 1 ? '' : 's'}, the rule gives ${e}`).join('; ');
      const into = bad.map(([n]) => R.filter(([a, b]) => b === n && Rs.has(a)).map(([a, b]) => `${a}→${b}`).join(', ')).join('; ');
      if (impl === 'xite' && bad.every(([, g, e]) => g < e) && !miss.length) mark('c-fired', 'gap', `${txt}. X_ITE doesn't fire ${into}: it won't send an event back into a field the cascade already passed through. The spec's rule, one event per field per timestamp, stops the loop one step later, at that node's output.`);
      else mark('c-fired', 'bad', `${txt}. ROUTEs that should have fired: ${into}.`);
    }
  }
  if (T.over) mark('c-fan', 'na', 'No final values: the cascade did not end.');
  else {
    const { out, done } = allFinals(R, inj), dep = Object.keys(out).filter(n => out[n].size > 1);
    if (!done) mark('c-fan', 'na', 'Too many schedules to enumerate here.');
    else if (!dep.length) mark('c-fan', 'ok', 'Every schedule gives the same final values here. Try the Fan-in preset.');
    else {
      const off = dep.filter(n => !out[n].has(T.val[n]));
      const txt = dep.map(n => `node ${n} can end at ${[...out[n]].join(' or ')}`).join('; ');
      mark('c-fan', off.length ? (impl === 'xite' ? 'gap' : 'bad') : 'ok', `${txt}. ${name} gave ${dep.map(n => `${T.val[n]} at node ${n}`).join(', ')}${off.length ? ', which no once-per-ROUTE schedule gives' : ''}.`);
    }
  }
  return routeState;
}
async function caRun() {
  if (CA.busy) return; CA.busy = true;
  const impl = radio('ca-impl'), R = CA.routes.map(r => r.slice()), inj = CA.inj.map((n, i) => [n, VALS[i]]);
  if (!inj.length) { log('pick at least one node to inject at', 'bad'); CA.busy = false; return; }
  let T;
  if (impl === 'xite') {
    if (!xok) { log('X_ITE is not available here; pick the Lean model', 'bad'); CA.busy = false; return; }
    T = await caXite(R, inj);
  } else {
    for (const h of CA.h) try { S && S.deleteRoute(h); } catch (e) { }
    CA.h = [];
    T = caModel(R, inj, impl, radio('ca-s'));
  }
  const rs = caCheck(T, R, inj, impl);
  log(`${impl}: ${T.ev.slice(0, 16).map(([n, v]) => `${n}=${v}`).join(' ')}${T.ev.length > 16 ? ' …' : ''}`, VER.some(t => t.st === 'bad') ? 'bad' : VER.some(t => t.st === 'gap') ? 'gap' : 'ok');
  $('#ca-heal').hidden = !(impl === 'noloop' || impl === 'fanout');
  if (xok && worldLab === 'cascade') {
    if (impl !== 'xite') CA.sn.forEach(s => (s.scale = V3(1, 1, 1)));
    caDraw(R.map(() => 'idle'));
    const step = reduced ? 0 : 260;
    for (let k = 0; k < T.ev.length; k++) {
      const [n, v] = T.ev[k];
      CA.glow[n] = 1;
      if (impl !== 'xite') CA.sn[n].scale = V3(v, v, v);
      if (T.fired && k >= inj.length) caDraw(R.map((_, i) => (T.fired.slice(0, k - inj.length + 1).includes(i) ? 'fired' : 'idle')));
      if (step) await wait(step);
    }
    caDraw(rs);
  }
  CA.busy = false;
}
$('#ca-run').addEventListener('click', caRun);
$('#ca-heal').addEventListener('click', () => { $('#ca-i-lean').checked = true; log('healed: one event per field per timestamp', 'ok'); caRun(); });
$('#ca-many').addEventListener('click', () => {
  const R = CA.routes, inj = CA.inj.map((n, i) => [n, VALS[i]]); if (!inj.length) return;
  const Rs = reach(R, inj); let okReach = 0, okLe = 0; const finals = {};
  for (let t = 0; t < 300; t++) {
    const T = caModel(R, inj, 'lean', 'random');
    const got = new Set(T.ev.map(e => e[0]));
    if (got.size === Rs.size && [...got].every(x => Rs.has(x))) okReach++;
    if (T.fired.length <= R.length) okLe++;
    for (const n in T.val) { finals[n] = finals[n] || {}; finals[n][T.val[n]] = (finals[n][T.val[n]] || 0) + 1; }
  }
  const dep = Object.keys(finals).filter(n => Object.keys(finals[n]).length > 1);
  mark('c-reach', okReach === 300 ? 'ok' : 'bad', `300 random schedules: reached set equals Reach in ${okReach} of 300.`);
  mark('c-le', okLe === 300 ? 'ok' : 'bad', `300 random schedules: at most one firing per ROUTE in ${okLe} of 300.`);
  log(`300 random schedules: Reach ${okReach}/300` + (dep.length ? '; ' + dep.map(n => `node ${n} ended ` + Object.entries(finals[n]).map(([v, c]) => `${v} (${c}×)`).join(', ')).join('; ') : '; same final values every time'), 'ok');
});
function caGlowLoop() {
  if (worldLab === 'cascade' && xok) {
    for (let n = 0; n < 6; n++) {
      const g = CA.glow[n], sel = CA.sel === n ? 0.35 : 0;
      if (g > 0.01 || CA.mats[n]._g !== g + sel) { CA.mats[n].emissiveColor = COL(Math.max(g, sel), Math.max(g * 0.9, sel), sel); CA.mats[n]._g = g + sel; }
      CA.glow[n] = g > 0.01 ? g * 0.93 : 0;
    }
  }
  requestAnimationFrame(caGlowLoop);
}
async function caInit() {
  if (!CA.routes.length && !CA._init) { CA.routes = PRE.loop.r.map(r => r.slice()); CA.inj = [0]; CA._init = 1; }
  setTheorems(CA_TH);
  if (xok) {
    await loadWorld(caXML()); worldLab = 'cascade'; CA.h = [];
    CA.sn = [0, 1, 2, 3, 4, 5].map(i => nn('S' + i)); CA.mats = [0, 1, 2, 3, 4, 5].map(i => nn('M' + i));
    CA.sn.forEach((s, i) => s.addFieldCallback('lab', 'scale', v => { if (CA.rec) CA.rec.push([i, +v.x.toFixed(4)]); }));
    [0, 1, 2, 3, 4, 5].forEach(i => nn('K' + i).addFieldCallback('lab', 'touchTime', () => caPick(i)));
  }
  cap('<span>Spheres are Transforms; arrows are ROUTEs. <b>Yellow</b>: an event arrives. <b>Red</b>: a ROUTE that broke the once-per-timestamp rule.</span>');
  caUI();
}

/* =====================================================================
   2. Binding stack  (Events/Bindable.lean)
   ===================================================================== */
const BI = { lean: [0], st: [0], xs: ['D', 0], bound: [true, false, false, false], cap: null, ce: null, busy: false };
const VP = [['0 1.4 8', '1 0 0 -0.12', 'front'], ['-8 1.6 0.5', '0 1 0 -1.5', 'left'], ['0 10 0.01', '1 0 0 -1.5708', 'top'], ['2.6 0.9 3', '0 1 0 0.65', 'close']];
const biXML = () => head + BG + "<DirectionalLight direction='-0.35 -1 -0.45' intensity='0.85'/><NavigationInfo type='\"EXAMINE\" \"ANY\"' transitionType='\"LINEAR\"' transitionTime='0.7'/>" +
  VP.map(([p, o, d], i) => `<Viewpoint DEF='V${i}' position='${p}' orientation='${o}' description='V${i} ${d}'/>`).join('') +
  "<Transform translation='0 -0.55 0'><Shape><Appearance><Material diffuseColor='0.72 0.72 0.7'/></Appearance><Box size='9 0.1 9'/></Shape></Transform>" +
  "<Transform translation='-1.6 0.5 0'><Shape><Appearance><Material diffuseColor='0.12 0.12 0.12'/></Appearance><Box size='1.2 2 1.2'/></Shape></Transform>" +
  "<Transform translation='0.4 0.2 -0.8'><Shape><Appearance><Material diffuseColor='1 0.9 0'/></Appearance><Sphere radius='0.75'/></Shape></Transform>" +
  "<Transform translation='1.9 0.4 0.6'><Shape><Appearance><Material diffuseColor='0.35 0.35 0.33'/></Appearance><Cone bottomRadius='0.6' height='1.9'/></Shape></Transform>" +
  "<Transform translation='0.3 -0.1 1.6'><Shape><Appearance><Material diffuseColor='0.2 0.2 0.2'/></Appearance><Cylinder radius='0.35' height='0.8'/></Shape></Transform>" +
  '</Scene></X3D>';
const BI_TH = [
  { id: 'b-replay', says: 'Each set_bind sends exactly the isBound events the proved stack model sends.', lean: 'setBind_events · replay', clause: '7.2.2', stmt: 'let r := setBind s n b\n(r.2 = [] ↔ s.head? = r.1.head?) ∧ r.2.length ≤ 2 ∧\n(∀ m, (m,true) ∈ r.2 → r.1.head? = some m) ∧\n(∀ m, (m,false) ∈ r.2 → s.head? = some m)' },
  { id: 'b-ev', says: 'A set_bind sends at most two isBound events: one FALSE, one TRUE.', lean: 'boundEvents_spec', clause: '7.2.2', stmt: '(boundEvents old new).length ≤ 2 ∧\n(∀ m, (m,true) ∈ … → new = some m) ∧\n(∀ m, (m,false) ∈ … → old = some m)' },
  { id: 'b-alt', says: 'No node gets isBound FALSE unless it was bound.', lean: 'boundEvents_spec + replay', clause: '7.2.2', kind: 'follows from the theorems', stmt: 'FALSE only goes to the old top, and the old top\nreceived TRUE when it became top (boundEvents_spec).' },
  { id: 'b-below', says: 'Unbinding a node below the top sends nothing and leaves the top bound.', lean: 'setBind_false_below', clause: '7.2.2', stmt: 's.head? = some m → n ≠ m →\n(setBind s n false).1.head? = some m ∧\n(setBind s n false).2 = []' },
  { id: 'b-nodup', says: 'The stack never holds a node twice.', lean: 'setBind_nodup · replay_nodup', clause: '7.2.2', stmt: 's.Nodup → (setBind s n b).1.Nodup' }
];
const bev = (o, n) => (o === n ? [] : [...(o !== undefined ? [[o, false]] : []), ...(n !== undefined ? [[n, true]] : [])]);
function leanBind(s, n, b) { const s2 = b ? [n, ...s.filter(x => x !== n)] : s.filter(x => x !== n); return [s2, bev(s[0], s2[0])]; } // head = top
function rustBind(st, n, b, mode) { // stack bottom → top, as runtime.rs
  st = st.slice(); const ev = [];
  if (mode === 'wgpu' && !st.length) st.push(0); // the bug: silent push
  const top = st.length ? st[st.length - 1] : undefined;
  if (b) {
    if (top === n) return [st, ev];
    if (mode !== 'dup') st = st.filter(x => x !== n);
    st.push(n);
    if (top !== undefined) ev.push([top, false]);
    ev.push([n, true]);
  } else if (top === n) {
    st.pop(); ev.push([n, false]);
    if (st.length) ev.push([st[st.length - 1], true]);
  } else st = st.filter(x => x !== n);
  return [st, ev];
}
function xiteBind(st, n, b) { // X_ITE 16.9.1 BindableStack.update, transcribed; st[0] is X_ITE's default node
  st = st.slice(); const bound = st[st.length - 1];
  if (bound !== st[0] && !b && n === bound) st.pop();
  if (b) { const i = st.indexOf(n); if (i > -1) st.splice(i, 1); st.push(n); }
  const top = st[st.length - 1], ev = [];
  if (top !== bound) { if (bound !== 'D') ev.push([bound, false]); if (top !== 'D') ev.push([top, true]); }
  return [st, ev];
}
const evs = e => (e.length ? e.map(([m, x]) => `V${m} ${x ? 'TRUE' : 'FALSE'}`).join(', ') : 'nothing');
const opS = ([n, b]) => `${b ? 'bind' : 'unbind'} V${n}`;
const sameEv = (a, b) => JSON.stringify(a.map(String).sort()) === JSON.stringify(b.map(String).sort());
function biUI() {
  $('#bi-ops').innerHTML = [0, 1, 2, 3].map(i => `<span class="row" style="gap:4px"><button class="b" data-n="${i}" data-b="1">bind V${i}</button><button class="b" data-n="${i}" data-b="0">unbind V${i}</button></span>`).join('');
  biStack();
}
function biStack() {
  const impl = radio('bi-impl');
  const col = (title, arr, note) => `<div><h4>${title}</h4>${arr.length ? arr.map((x, i) => `<span class="${i === 0 ? 'top' : ''} ${x === 'D' ? 'd' : ''}">${x === 'D' ? 'X_ITE default' : 'V' + x}</span>`).join('') : '<span class="d">empty</span>'}${note ? `<p class="note">${note}</p>` : ''}</div>`;
  const implArr = impl === 'xite' ? BI.xs.slice().reverse() : BI.st.slice().reverse();
  $('#bi-stack').innerHTML = col('Lean model, top first', BI.lean) + col(impl === 'xite' ? 'X_ITE, top first' : 'Implementation, top first', implArr, impl === 'xite' ? 'From X_ITE\'s stack code; events below are live.' : '');
}
async function biReset() {
  BI.lean = [0]; BI.st = [0]; BI.xs = ['D', 0]; BI.bound = [true, false, false, false];
  if (xok && radio('bi-impl') === 'xite') await biWorld(); else if (xok && worldLab === 'binding') { nn('V0').set_bind = true; await frames(4); }
  biStack();
}
async function biWorld() {
  await loadWorld(biXML()); worldLab = 'binding';
  [0, 1, 2, 3].forEach(i => nn('V' + i).addFieldCallback('lab', 'isBound', x => { if (BI.cap) BI.cap.push([i, !!x]); }));
}
async function biOp(n, b, quiet) {
  const impl = radio('bi-impl');
  const leanTop = BI.lean[0];
  const [ls, lev] = leanBind(BI.lean, n, b);
  let iev, ist = null;
  if (impl === 'xite') {
    if (!xok) { log('X_ITE is not available here', 'bad'); return true; }
    BI.cap = []; nn('V' + n).set_bind = b; await frames(4); await wait(40); iev = BI.cap; BI.cap = null;
    [BI.xs] = xiteBind(BI.xs, n, b);
  } else {
    [BI.st, iev] = rustBind(BI.st, n, b, impl); ist = BI.st;
    if (xok && worldLab === 'binding' && BI.st.length) { nn('V' + BI.st[BI.st.length - 1]).set_bind = true; }
  }
  BI.lean = ls;
  const ok = sameEv(iev, lev);
  // monitors
  const nT = iev.filter(e => e[1]).length, nF = iev.filter(e => !e[1]).length;
  if (iev.length > 2 || nT > 1 || nF > 1) mark('b-ev', 'bad', `${opS([n, b])} sent ${evs(iev)}.`); else if (VER.find(t => t.id === 'b-ev').st !== 'bad') mark('b-ev', 'ok', `${opS([n, b])}: ${evs(iev)}.`);
  const altBad = iev.filter(([m, x]) => !x && !BI.bound[m]);
  iev.forEach(([m, x]) => (BI.bound[m] = x));
  if (altBad.length) mark('b-alt', 'bad', `V${altBad[0][0]} got isBound FALSE but was never bound.`); else if (VER.find(t => t.id === 'b-alt').st !== 'bad') mark('b-alt', 'ok', 'Every FALSE went to a bound node.');
  if (!b && leanTop !== undefined && n !== leanTop && BI.lean.length >= 0) { if (iev.length) mark('b-below', 'bad', `${opS([n, b])} (below the top) sent ${evs(iev)}.`); else if (VER.find(t => t.id === 'b-below').st !== 'bad') mark('b-below', 'ok', `${opS([n, b])} below the top sent nothing.`); }
  if (ist) { const dup = ist.length !== new Set(ist).size; if (dup) mark('b-nodup', 'bad', `Stack holds a node twice: ${ist.map(x => 'V' + x).join(', ')}.`); else if (VER.find(t => t.id === 'b-nodup').st !== 'bad') mark('b-nodup', 'ok', 'No duplicates so far.'); }
  else mark('b-nodup', 'na', 'X_ITE\'s stack isn\'t visible through its scripting interface; the replay check covers it.');
  if (!ok) mark('b-replay', 'bad', `${opS([n, b])}: implementation sent ${evs(iev)}, the model sends ${evs(lev)}.`); else if (VER.find(t => t.id === 'b-replay').st !== 'bad') mark('b-replay', 'ok', `${opS([n, b])}: both send ${evs(lev)}.`);
  if (!quiet || !ok) log(`${opS([n, b])} → ${evs(iev)}${ok ? '' : `   model: ${evs(lev)}`}`, ok ? 'ok' : 'bad');
  $('#bi-heal').hidden = !(impl === 'wgpu' || impl === 'dup') || ok && !VER.some(t => t.st === 'bad');
  biStack();
  return ok;
}
async function biScript(ops) {
  if (BI.busy) return; BI.busy = true;
  setTheorems(BI_TH); await biReset();
  log('— ' + ops.map(opS).join(', '));
  for (const o of ops) { await biOp(o[0], o[1]); if (!reduced) await wait(radio('bi-impl') === 'xite' ? 500 : 250); }
  BI.busy = false;
}
$('#bi-ops').addEventListener('click', async e => { const t = e.target.closest('button'); if (!t || BI.busy) return; BI.busy = true; await biOp(+t.dataset.n, t.dataset.b === '1'); BI.busy = false; });
$('#bi-p1').addEventListener('click', () => { $('#bi-i-wgpu').checked = true; biScript([[0, false], [1, true]]); });
$('#bi-p2').addEventListener('click', () => { $('#bi-i-xite').checked = true; biScript([[1, true], [2, true], [1, false], [2, false]]); });
$('#bi-reset').addEventListener('click', async () => { if (BI.busy) return; setTheorems(BI_TH); await biReset(); log('reset: V0 bound'); });
$('#bi-replay').addEventListener('click', () => BI.ce && biScript(BI.ce));
$('#bi-heal').addEventListener('click', async () => { $('#bi-i-fix').checked = true; $('#bi-heal').hidden = true; log('healed: the empty stack stays empty (the x3d.wgpu patch)', 'ok'); if (BI.ce) biScript(BI.ce); });
$$('input[name="bi-impl"]').forEach(r => r.addEventListener('change', async () => { BI.ce = null; $('#bi-replay').disabled = true; setTheorems(BI_TH); await biReset(); }));
$('#bi-search').addEventListener('click', () => {
  const impl = radio('bi-impl'), OPS = [];
  for (let n = 0; n < 4; n++) for (const b of [false, true]) OPS.push([n, b]);
  const runImpl = seq => {
    let L = [0], st = impl === 'xite' ? ['D', 0] : [0];
    for (let k = 0; k < seq.length; k++) {
      const [n, b] = seq[k], [l2, le] = leanBind(L, n, b), [s2, ie] = impl === 'xite' ? xiteBind(st, n, b) : rustBind(st, n, b, impl);
      L = l2; st = s2; if (!sameEv(ie, le)) return k + 1;
    }
    return 0;
  };
  let checked = 0, first = null, bad = 0, firstLen = 0;
  const rec = (seq, d) => { if (seq.length) { checked++; const r = runImpl(seq); if (r === seq.length) { bad++; if (!first) { first = seq.slice(); firstLen = seq.length; } } if (r) return; } if (d === 0) return; for (const o of OPS) rec([...seq, o], d - 1); };
  for (let len = 1; len <= 5; len++) { const before = checked; const go = (seq) => { if (seq.length === len) { checked++; const r = runImpl(seq); if (r === len) { bad++; if (!first) first = seq.slice(); } return; } for (const o of OPS) go([...seq, o]); }; go([]); if (first && !firstLen) firstLen = len; }
  const total = checked;
  BI.ce = first; $('#bi-replay').disabled = !first;
  const who = impl === 'xite' ? 'X_ITE\'s stack code (transcribed from its source)' : 'this implementation';
  if (first) { mark('b-replay', 'bad', `Searched ${total.toLocaleString()} sequences of up to 5 set_binds against ${who}. ${bad.toLocaleString()} first disagree at their last step. Shortest: ${first.map(opS).join(', ')}.`); log(`search: shortest counterexample (${first.length} steps): ${first.map(opS).join(', ')}`, 'bad'); }
  else { mark('b-replay', 'ok', `Searched ${total.toLocaleString()} sequences of up to 5 set_binds: ${who} agrees with the model on every one.`); log(`search: ${total.toLocaleString()} sequences, no disagreement`, 'ok'); }
  $('#bi-heal').hidden = !(first && (impl === 'wgpu' || impl === 'dup'));
});
async function biInit() {
  setTheorems(BI_TH);
  if (xok) await biWorld();
  BI.lean = [0]; BI.st = [0]; BI.xs = ['D', 0]; BI.bound = [true, false, false, false];
  cap('<span>Four Viewpoints around one set. The camera shows whichever the implementation has bound.</span>');
  ov(''); biUI();
}

/* =====================================================================
   3. TimeSensor  (Events/Time.lean)
   ===================================================================== */
const TM = { samples: [], pauses: [], run: null, raf: 0 };
const fracRef = (e, c) => { if (e <= 0) return 0; const r = e % c; return r < 1e-9 || c - r < 1e-9 ? 1 : r / c; };
const tmXML = () => head + BG + "<DirectionalLight direction='-0.3 -0.6 -1' intensity='0.6'/><NavigationInfo type='\"NONE\"'/><Viewpoint position='0 0 8'/>" +
  [0.9, -0.9].map(y => `<Transform translation='0 ${y} 0'><Shape><Appearance><Material diffuseColor='0.25 0.25 0.24'/></Appearance><Box size='6.4 0.05 0.05'/></Shape></Transform>` + [0, 0.25, 0.5, 0.75, 1].map(f => `<Transform translation='${-3 + 6 * f} ${y} 0'><Shape><Appearance><Material diffuseColor='0.25 0.25 0.24'/></Appearance><Box size='0.04 0.3 0.04'/></Shape></Transform>`).join('')).join('') +
  "<Transform DEF='BI' translation='-3 0.9 0'><Shape><Appearance><Material diffuseColor='0.12 0.12 0.12' specularColor='0.4 0.4 0.4'/></Appearance><Sphere radius='0.3'/></Shape></Transform>" +
  "<Transform DEF='BR' translation='-3 -0.9 0'><Shape><Appearance><Material diffuseColor='1 0.9 0'/></Appearance><Sphere radius='0.3'/></Shape></Transform>" +
  "<TimeSensor DEF='TS' cycleInterval='2'/><PositionInterpolator DEF='PI' key='0 1' keyValue='-3 0.9 0 3 0.9 0'/><PositionInterpolator DEF='PR' key='0 1' keyValue='-3 -0.9 0 3 -0.9 0'/>" +
  "<ROUTE fromNode='PI' fromField='value_changed' toNode='BI' toField='set_translation'/><ROUTE fromNode='PR' fromField='value_changed' toNode='BR' toField='set_translation'/>" +
  '</Scene></X3D>';
const TM_TH = [
  { id: 't-range', says: 'Once time has passed, fraction_changed is in (0, 1].', lean: 'frac_le_one · frac_pos', clause: '8.4.1', stmt: '0 < cycle → fracNum cycle e ≤ cycle\n0 < e → 0 < fracNum cycle e' },
  { id: 't-one', says: 'fraction_changed is 1 exactly at whole cycles, so a finished run ends at 1.', lean: 'frac_eq_one_iff', clause: '8.4.1', stmt: '0 < cycle → 0 < e →\n(fracNum cycle e = cycle ↔ e % cycle = 0)', hint: 'Run a cycle with loop off to the end.' },
  { id: 't-per', says: 'The fraction is a function of elapsed time alone, repeating every cycle.', lean: 'frac_periodic', clause: '8.4.1', stmt: '0 < cycle → 0 < e →\nfracNum cycle (e + cycle) = fracNum cycle e' },
  { id: 't-mono', says: 'Elapsed time never goes backwards.', lean: 'elapsed_mono', clause: '8.4.1', stmt: 'p ≤ r → start ≤ p → a ≤ b →\nelapsed start p r a ≤ elapsed start p r b' },
  { id: 't-frozen', says: 'While paused, elapsed time stands still.', lean: 'elapsed_frozen', clause: '8.4.1', stmt: 'start ≤ p → p ≤ a → a ≤ b → b ≤ r →\nelapsed start p r a = elapsed start p r b', hint: 'Pause a running sensor.' },
  { id: 't-after', says: 'After resuming, elapsed time leaves out the pause.', lean: 'elapsed_after', clause: '8.4.1', stmt: 'start ≤ p → p ≤ r → r ≤ now →\nelapsed start p r now = now - start - (r - p)', hint: 'Pause, then resume.' }
];
function tmSample(f, e, t) {
  const R = TM.run; if (!R) return;
  const c = R.c;
  if (f === 0 && e < 0.02) e = 0; // the activation event, at startTime: fracNum c 0 = 0
  TM.samples.push({ t, f, e, ref: fracRef(e, c) });
  if (TM.samples.length > 2000) TM.samples.shift();
  if (xok && worldLab === 'time') nn('PR').set_fraction = fracRef(e, c);
  if (e > 1e-6 && !(f > 0 && f <= 1 + 1e-9)) { if (!R.badRange) { R.badRange = 1; mark('t-range', 'bad', `fraction ${sci(f)} at elapsed ${e.toFixed(3)} s.${f === 0 && Math.min(e % c, c - (e % c)) < 0.005 ? ' That is a whole cycle, where the definition gives 1.' : ''}`); } }
  else if (!R.badRange && e > 0) mark('t-range', 'ok', `All ${TM.samples.length} samples in (0, 1].`);
  let d = Math.abs(f - fracRef(e, c)); if (R.impl === 'xite') d = Math.min(d, Math.abs(d - 1)); // a cycle end read one frame apart
  const tol = R.impl === 'xite' ? 0.035 / c : 1e-6; // X_ITE: fraction and elapsedTime can be read one frame apart
  if (e > 1e-6 && d > tol && !(Math.abs(d - 1) < 1e-6 && Math.abs(e % c) < 0.02)) { if (!R.badPer) { R.badPer = 1; mark('t-per', 'bad', `At elapsed ${e.toFixed(3)} s the definition gives ${fracRef(e, c).toFixed(4)}; the implementation sent ${f.toFixed(4)}.`); } }
  else if (!R.badPer && e > 0) mark('t-per', 'ok', `Largest gap from the definition so far: ${sci(R.maxd = Math.max(R.maxd || 0, d))}${R.impl === 'xite' ? ', within one frame' : ''}.`);
  if (R.lastE !== undefined && e < R.lastE - 1e-9) { R.badMono = 1; mark('t-mono', 'bad', `Elapsed went from ${R.lastE.toFixed(3)} to ${e.toFixed(3)} s.`); }
  else if (!R.badMono) mark('t-mono', 'ok', `Elapsed rose to ${e.toFixed(3)} s without a step back.`);
  if (R.paused) { if (Math.abs(e - R.pauseE) > 1e-6 && !R.badFrozen) { R.badFrozen = 1; mark('t-frozen', 'bad', `Paused at ${R.pauseE.toFixed(3)} s but elapsed reached ${e.toFixed(3)} s.`); } }
  if (R.justResumed) { R.justResumed = 0; const jump = e - R.pauseE; mark('t-after', jump < 0.15 ? 'ok' : 'bad', jump < 0.15 ? `Resumed at ${e.toFixed(3)} s, ${sci(jump)} s after the paused value.` : `Elapsed jumped ${jump.toFixed(2)} s on resume: the pause was counted.`); }
  R.lastE = e; R.lastF = f;
}
function tmEnd(natural) {
  const R = TM.run; if (!R) return;
  if (natural && !R.loop) mark('t-one', Math.abs(R.lastF - 1) < 1e-9 ? 'ok' : 'bad', Math.abs(R.lastF - 1) < 1e-9 ? 'The run ended with fraction_changed = 1.' : `The run ended with fraction_changed = ${sci(R.lastF)}, so the ball jumped back to the start.`);
  R.ended = 1;
  $('#tm-heal').hidden = radio('tm-impl') === 'xite' || !VER.some(t => t.st === 'bad');
}
function tmClock() { return performance.now() / 1000; }
function tmTick() {
  const R = TM.run;
  if (R && !R.ended && R.impl !== 'xite') {
    const now = tmClock(); let eTrue = now - R.start - R.pausedTotal - (R.paused ? now - R.pausedAt : 0);
    let e = R.impl === 'drift' ? now - R.start : eTrue, f;
    if (R.impl === 'fmod') f = (e % R.c) / R.c;
    else if (R.impl === 'wrap') f = e / R.c;
    else f = fracRef(e, R.c);
    const end = !R.loop && e >= R.c;
    if (end) { e = R.impl === 'drift' ? e : R.c; f = R.impl === 'fmod' ? 0 : R.impl === 'wrap' ? 1 : 1; }
    if (!R.paused || R.impl === 'drift') { if (xok && worldLab === 'time') nn('PI').set_fraction = f; tmSample(f, e, now); }
    if (end) tmEnd(true);
  }
  tmDraw();
  TM.raf = requestAnimationFrame(tmTick);
}
function tmDraw() {
  const cv = $('#tm-chart'); if (!cv.offsetParent) return;
  const w = cv.clientWidth, h = cv.clientHeight, dpr = devicePixelRatio || 1;
  if (cv.width !== w * dpr) { cv.width = w * dpr; cv.height = h * dpr; }
  const g = cv.getContext('2d'); g.setTransform(dpr, 0, 0, dpr, 0, 0); g.clearRect(0, 0, w, h);
  const ink = getComputedStyle(document.body).color, sm = TM.samples; if (!sm.length) return;
  const t1 = sm[sm.length - 1].t, t0 = t1 - 10, X = t => ((t - t0) / 10) * (w - 10) + 5, Y = f => h - 8 - Math.min(Math.max(f, -0.1), 1.25) * (h - 26);
  g.fillStyle = 'rgba(128,128,120,.25)'; TM.pauses.forEach(([a, b]) => { const x0 = X(Math.max(a, t0)), x1 = X(b ?? t1); if (x1 > 0) g.fillRect(x0, 0, x1 - x0, h); });
  g.strokeStyle = 'rgba(128,128,120,.5)'; g.lineWidth = 1; g.beginPath(); g.moveTo(0, Y(1)); g.lineTo(w, Y(1)); g.moveTo(0, Y(0)); g.lineTo(w, Y(0)); g.stroke();
  const line = (key, col, wd) => { g.strokeStyle = col; g.lineWidth = wd; g.beginPath(); let st = 0; for (const s of sm) { if (s.t < t0) continue; const x = X(s.t), y = Y(s[key]); st++ === 0 ? g.moveTo(x, y) : g.lineTo(x, y); } g.stroke(); };
  line('ref', '#e6cf00', 4); line('f', ink, 1.6);
  g.fillStyle = ink; g.font = '12px Hanken Grotesk, sans-serif'; g.fillText('1', 2, Y(1) - 3); g.fillText('0', 2, Y(0) - 3);
}
async function tmStart() {
  const impl = radio('tm-impl'), c = +$('#tm-c').value, loop = $('#tm-loop').checked;
  setTheorems(TM_TH); TM.samples = []; TM.pauses = [];
  TM.run = { impl, c, loop, start: tmClock(), pausedTotal: 0, paused: false };
  $('#tm-heal').hidden = true;
  if (xok && worldLab === 'time') {
    if (TM.route) { try { S.deleteRoute(TM.route); } catch (e) { } TM.route = null; }
    const ts = nn('TS'); ts.stopTime = xnow(); await frames(2);
    if (impl === 'xite') {
      TM.route = S.addRoute(ts, 'fraction_changed', nn('PI'), 'set_fraction');
      ts.cycleInterval = c; ts.loop = loop; ts.startTime = xnow() + 0.05;
    }
  } else if (impl === 'xite') { log('X_ITE is not available here; pick a mutant', 'bad'); TM.run = null; return; }
  log(`start: ${impl}, cycleInterval ${c} s, loop ${loop}`);
}
async function tmInit() {
  setTheorems(TM_TH); TM.samples = []; TM.run = null;
  if (xok) {
    await loadWorld(tmXML()); worldLab = 'time'; TM.route = null;
    const ts = nn('TS');
    ts.addFieldCallback('lab', 'fraction_changed', f => { if (TM.run && TM.run.impl === 'xite' && !TM.run.ended) tmSample(+f, +ts.elapsedTime, xnow()); });
    ts.addFieldCallback('lab', 'isActive', a => { if (!a && TM.run && TM.run.impl === 'xite' && !TM.run.ended) tmEnd(!TM.run.stopped); });
    ts.addFieldCallback('lab', 'elapsedTime', e => { if (TM.run && TM.run.impl === 'xite' && TM.run.paused) { const R = TM.run; if (Math.abs(e - R.pauseE) > 1e-6 && !R.badFrozen) { R.badFrozen = 1; mark('t-frozen', 'bad', `Paused but elapsed changed to ${(+e).toFixed(3)} s.`); } } });
  }
  cap('<span><b>Top</b>: the implementation drives the ball. <b>Bottom, yellow</b>: the Lean definition, from the same elapsed time.</span>');
  ov(''); if (!TM.raf) TM.raf = requestAnimationFrame(tmTick);
}
$('#tm-c').addEventListener('input', e => ($('#tm-cv').textContent = (+e.target.value).toFixed(1) + ' s'));
$('#tm-start').addEventListener('click', tmStart);
$('#tm-pause').addEventListener('click', () => {
  const R = TM.run; if (!R || R.paused || R.ended) return;
  R.paused = true; R.pausedAt = tmClock(); R.pauseE = R.lastE ?? 0; TM.pauses.push([R.impl === 'xite' ? xnow() : R.pausedAt, null]);
  if (R.impl === 'xite') nn('TS').pauseTime = xnow();
  setTimeout(() => { if (TM.run === R && R.paused && !R.badFrozen) mark('t-frozen', 'ok', `Paused at ${R.pauseE.toFixed(3)} s and still there.`); }, 600);
  log('pause');
});
$('#tm-resume').addEventListener('click', () => {
  const R = TM.run; if (!R || !R.paused) return;
  R.paused = false; R.justResumed = 1; R.pausedTotal += tmClock() - R.pausedAt; const p = TM.pauses[TM.pauses.length - 1]; if (p) p[1] = R.impl === 'xite' ? xnow() : tmClock();
  if (R.impl === 'xite') nn('TS').resumeTime = xnow();
  log('resume');
});
$('#tm-stop').addEventListener('click', () => { const R = TM.run; if (!R) return; R.stopped = 1; if (R.impl === 'xite' && xok) nn('TS').stopTime = xnow(); tmEnd(false); log('stop'); });
$('#tm-heal').addEventListener('click', () => { $('#tm-i-xite').checked = true; $('#tm-heal').hidden = true; log('healed: back to the live TimeSensor', 'ok'); tmStart(); });

/* =====================================================================
   4. Transform  (Math/Transform.lean, Math/Quaternion.lean)
   ===================================================================== */
const XF = { v: { tx: 0.6, ty: 0.3, tz: 0, cx: 1, cy: 0.5, cz: 0, ra: 0.6, sx: 1.6, sy: 0.7, sz: 1, so: 0.5 }, rax: '0 0 1', sax: '0 1 0' };
const XSL = [['tx', 'translation x', -2, 2], ['ty', 'translation y', -2, 2], ['tz', 'translation z', -2, 2], ['cx', 'center x', -1.5, 1.5], ['cy', 'center y', -1.5, 1.5], ['cz', 'center z', -1.5, 1.5], ['ra', 'rotation angle', -3.14, 3.14], ['sx', 'scale x', 0.2, 2.5], ['sy', 'scale y', 0.2, 2.5], ['sz', 'scale z', 0.2, 2.5], ['so', 'scaleOrientation angle', -3.14, 3.14]];
const AXES = ['1 0 0', '0 1 0', '0 0 1', '1 1 0', '1 1 1'];
const CORN = []; for (const x of [-1, 1]) for (const y of [-0.5, 0.5]) for (const z of [-0.25, 0.25]) CORN.push([x, y, z]);
const xfXML = () => head + BG + "<DirectionalLight direction='-0.4 -0.8 -0.6' intensity='0.7'/><NavigationInfo type='\"EXAMINE\" \"ANY\"'/><Viewpoint position='3.5 2.5 8' orientation='-0.581 0.814 0 0.493' centerOfRotation='0 0 0'/>" +
  "<Shape><IndexedLineSet coordIndex='0 1 -1 2 3 -1 4 5 -1'><Coordinate point='-4 0 0 4 0 0 0 -3 0 0 3 0 0 0 -4 0 0 4'/></IndexedLineSet></Shape>" +
  "<Transform DEF='X'><Shape><Appearance><Material diffuseColor='0.55 0.55 0.53' transparency='0.3'/></Appearance><Box size='2 1 0.5'/></Shape><Transform translation='1.15 0 0' rotation='0 0 1 -1.5708'><Shape><Appearance><Material diffuseColor='0.1 0.1 0.1'/></Appearance><Cone bottomRadius='0.2' height='0.35'/></Shape></Transform></Transform>" +
  CORN.map((_, k) => `<Transform DEF='G${k}'><Shape><Appearance><Material diffuseColor='1 0.9 0' emissiveColor='0.5 0.45 0'/></Appearance><Sphere radius='0.075'/></Shape></Transform>`).join('') +
  "<Transform DEF='GC'><Shape><Appearance><Material diffuseColor='1 0.9 0' emissiveColor='0.5 0.45 0'/></Appearance><Box size='0.14 0.14 0.14'/></Shape></Transform>" +
  '</Scene></X3D>';
const XF_TH = [
  { id: 'x-code', says: 'The factored code equals the seven-matrix definition T·C·R·SR·S·SR⁻¹·C⁻¹ at every point.', lean: 'code_eq_spec', clause: '10.4.4', stmt: '∀ t c R SR S SRi p,\n  codeTransform t c R SR S SRi p = specTransform t c R SR S SRi p' },
  { id: 'x-center', says: 'The center point lands at translation + center.', lean: 'center_goes_to_t_plus_c', clause: '10.4.4', stmt: 'specTransform t c R SR S SRi c = fun i => t i + c i' },
  { id: 'x-orth', says: 'A rotation built from a unit quaternion is orthogonal: R·Rᵀ = |q|⁴·I.', lean: 'rot_orthogonal', stmt: 'mmul (rot q) (transpose (rot q)) i j =\n  if i = j then q.norm2 * q.norm2 else 0' },
  { id: 'x-mul', says: 'Composing quaternions composes rotations.', lean: 'rot_mul', stmt: 'rot (p.mul q) i j = mmul (rot p) (rot q) i j' },
  { id: 'x-norm', says: 'Quaternion norms multiply.', lean: 'norm2_mul', stmt: '(p.mul q).norm2 = p.norm2 * q.norm2' },
  { id: 'x-dist', says: 'A uniform scale k multiplies squared distances by k².', lean: 'dist2_scale', clause: '10.4.2', stmt: '(k*x0 - k*y0)^2 + … = k^2 * ((x0 - y0)^2 + …)' }
];
const axv = s => s.split(' ').map(Number);
const qa = (ax, ang, norm) => { const L = norm ? Math.hypot(...ax) : 1, s = Math.sin(ang / 2); return [Math.cos(ang / 2), s * ax[0] / L, s * ax[1] / L, s * ax[2] / L]; };
const qmul = ([a, b, c, d], [e, f, g, h]) => [a * e - b * f - c * g - d * h, a * f + b * e + c * h - d * g, a * g - b * h + c * e + d * f, a * h + b * g - c * f + d * e];
const qn2 = q => q.reduce((s, x) => s + x * x, 0);
const rot = ([w, x, y, z]) => [[w * w + x * x - y * y - z * z, 2 * (x * y - w * z), 2 * (x * z + w * y)], [2 * (x * y + w * z), w * w - x * x + y * y - z * z, 2 * (y * z - w * x)], [2 * (x * z - w * y), 2 * (y * z + w * x), w * w - x * x - y * y + z * z]];
const mm = (A, Bm) => A.map((r, i) => [0, 1, 2].map(j => r[0] * Bm[0][j] + r[1] * Bm[1][j] + r[2] * Bm[2][j]));
const tr = A => [0, 1, 2].map(i => [0, 1, 2].map(j => A[j][i]));
const mv = (A, p) => A.map(r => r[0] * p[0] + r[1] * p[1] + r[2] * p[2]);
const dg = s => [[s[0], 0, 0], [0, s[1], 0], [0, 0, s[2]]];
const add = (a, b) => a.map((x, i) => x + b[i]), sub = (a, b) => a.map((x, i) => x - b[i]);
const m4 = (L, t) => [[...L[0], t[0]], [...L[1], t[1]], [...L[2], t[2]], [0, 0, 0, 1]];
const m4m = (A, Bm) => A.map(r => [0, 1, 2, 3].map(j => r[0] * Bm[0][j] + r[1] * Bm[1][j] + r[2] * Bm[2][j] + r[3] * Bm[3][j]));
const I3 = [[1, 0, 0], [0, 1, 0], [0, 0, 1]], Z = [0, 0, 0];
function xfParams(P) { return { t: [P.tx, P.ty, P.tz], c: [P.cx, P.cy, P.cz], s: [P.sx, P.sy, P.sz], rax: P.rax, ra: P.ra, sax: P.sax, so: P.so }; }
function specT(p, Q) { // literal 4×4 chain from 19775-1 10.4.4
  const R = rot(qa(Q.rax, Q.ra, true)), SR = rot(qa(Q.sax, Q.so, true));
  const M = [m4(I3, Q.t), m4(I3, Q.c), m4(R, Z), m4(SR, Z), m4(dg(Q.s), Z), m4(tr(SR), Z), m4(I3, Q.c.map(x => -x))].reduce(m4m);
  return [0, 1, 2].map(i => M[i][0] * p[0] + M[i][1] * p[1] + M[i][2] * p[2] + M[i][3]);
}
function implT(p, Q, impl) {
  const R = rot(qa(Q.rax, Q.ra, impl !== 'unnorm')), SR = rot(qa(Q.sax, Q.so, impl !== 'unnorm')), Sm = dg(Q.s);
  let L = impl === 'srnoinv' ? mm(mm(mm(R, SR), Sm), SR) : impl === 'order' ? mm(mm(mm(SR, Sm), tr(SR)), R) : mm(mm(mm(R, SR), Sm), tr(SR));
  if (impl === 'nocenter') return add(mv(L, p), Q.t);
  return add(mv(L, p), sub(add(Q.t, Q.c), mv(L, Q.c)));
}
const dist = (a, b) => Math.hypot(...sub(a, b));
function xfCheck(Q, impl, quiet) {
  const pts = [...CORN]; for (let k = 0; k < 200; k++) pts.push([Math.random() * 6 - 3, Math.random() * 6 - 3, Math.random() * 6 - 3]);
  let worst = 0, wp = null;
  for (const p of pts) { const d = dist(implT(p, Q, impl), specT(p, Q)); if (d > worst) { worst = d; wp = p; } }
  if (quiet) return { worst, wp };
  const f = v => v.map(x => x.toFixed(2)).join(' ');
  mark('x-code', worst < 1e-9 ? 'ok' : 'bad', worst < 1e-9 ? `Largest gap over the 8 corners and 200 random points: ${worst === 0 ? 'none, not even rounding' : sci(worst) + ', rounding'}.` : `At (${f(wp)}) the code gives (${f(implT(wp, Q, impl))}), the definition (${f(specT(wp, Q))}).`);
  const cc = dist(implT(Q.c, Q, impl), add(Q.t, Q.c));
  mark('x-center', cc < 1e-9 ? 'ok' : 'bad', cc < 1e-9 ? `Center lands at (${f(add(Q.t, Q.c))}).` : `Center lands ${cc.toFixed(3)} away from translation + center.`);
  const q = qa(Q.rax, Q.ra, impl !== 'unnorm'), R = rot(q), RR = mm(R, tr(R)), n4 = qn2(q) ** 2;
  const offI = Math.max(...[0, 1, 2].flatMap(i => [0, 1, 2].map(j => Math.abs(RR[i][j] - (i === j ? 1 : 0))))), offP = Math.max(...[0, 1, 2].flatMap(i => [0, 1, 2].map(j => Math.abs(RR[i][j] - (i === j ? n4 : 0)))));
  mark('x-orth', offI < 1e-9 ? 'ok' : 'bad', offI < 1e-9 ? `R·Rᵀ is the identity to ${sci(offI)}.` : `R·Rᵀ = ${n4.toFixed(3)}·I, not I: |q|² = ${qn2(q).toFixed(3)}. The theorem predicts this to ${sci(offP)}; the fix is to normalise the axis.`);
  const q2 = qa(Q.sax, Q.so, impl !== 'unnorm'), lhs = rot(qmul(q, q2)), rhs = mm(rot(q), rot(q2));
  mark('x-mul', 'ok', `rot(r ⊗ sr) − rot(r)·rot(sr): largest entry ${sci(Math.max(...[0, 1, 2].flatMap(i => [0, 1, 2].map(j => Math.abs(lhs[i][j] - rhs[i][j])))))}.`);
  mark('x-norm', 'ok', `|r ⊗ sr|² − |r|²·|sr|² = ${sci(qn2(qmul(q, q2)) - qn2(q) * qn2(q2))}.`);
  if (Math.abs(Q.s[0] - Q.s[1]) < 1e-9 && Math.abs(Q.s[1] - Q.s[2]) < 1e-9) {
    const k = Q.s[0]; let w2 = 0;
    for (let i = 0; i < 8; i++) for (let j = i + 1; j < 8; j++) w2 = Math.max(w2, Math.abs(dist(implT(CORN[i], Q, impl), implT(CORN[j], Q, impl)) ** 2 - k * k * dist(CORN[i], CORN[j]) ** 2));
    mark('x-dist', w2 < 1e-9 ? 'ok' : 'bad', w2 < 1e-9 ? `Every corner-to-corner distance² scaled by k² = ${(k * k).toFixed(3)}.` : `A corner distance² is off by ${w2.toFixed(3)} from k² times the original.`);
  } else mark('x-dist', 'na', 'Set the three scale sliders equal to test it.');
  $('#xf-heal').hidden = impl === 'code' || !VER.some(t => t.st === 'bad');
}
function xfUpdate() {
  const P = { ...XF.v, rax: axv(XF.rax), sax: axv(XF.sax) }, Q = xfParams(P), impl = radio('xf-impl');
  if (xok && worldLab === 'transform') {
    const X = nn('X');
    X.translation = V3(...Q.t); X.center = V3(...Q.c); X.scale = V3(...Q.s);
    X.rotation = new X3D.SFRotation(...Q.rax, Q.ra); X.scaleOrientation = new X3D.SFRotation(...Q.sax, Q.so);
    CORN.forEach((p, k) => (nn('G' + k).translation = V3(...implT(p, Q, impl))));
    nn('GC').translation = V3(...implT(Q.c, Q, impl));
  }
  xfCheck(Q, impl);
}
function xfUI() {
  $('#xf-sl').innerHTML = XSL.map(([k, l, a, b]) => `<label for="xf-${k}">${l} <b id="xf-${k}-v">${XF.v[k].toFixed(2)}</b><input type="range" id="xf-${k}" data-k="${k}" min="${a}" max="${b}" step="0.01" value="${XF.v[k]}"></label>`).join('') +
    `<label for="xf-rax">rotation axis<select id="xf-rax">${AXES.map(a => `<option${a === XF.rax ? ' selected' : ''}>${a}</option>`).join('')}</select></label><label for="xf-sax">scaleOrientation axis<select id="xf-sax">${AXES.map(a => `<option${a === XF.sax ? ' selected' : ''}>${a}</option>`).join('')}</select></label>`;
}
$('#xf-sl').addEventListener('input', e => { const k = e.target.dataset.k; if (k) { XF.v[k] = +e.target.value; $(`#xf-${k}-v`).textContent = XF.v[k].toFixed(2); } if (e.target.id === 'xf-rax') XF.rax = e.target.value; if (e.target.id === 'xf-sax') XF.sax = e.target.value; xfUpdate(); });
$('#xf-sl').addEventListener('change', e => { if (e.target.tagName === 'SELECT') { if (e.target.id === 'xf-rax') XF.rax = e.target.value; else XF.sax = e.target.value; xfUpdate(); } });
$$('input[name="xf-impl"]').forEach(r => r.addEventListener('change', () => { setTheorems(XF_TH); xfUpdate(); log(`code under test: ${r.nextElementSibling.textContent}`); }));
$('#xf-heal').addEventListener('click', () => { $('#xf-i-code').checked = true; setTheorems(XF_TH); xfUpdate(); log('healed: factored form restored', 'ok'); });
$('#xf-rand').addEventListener('click', () => {
  const impl = radio('xf-impl'), r = () => Math.random() * 4 - 2, ax = () => [r(), r(), r()];
  let worst = 0, ce = null;
  for (let k = 0; k < 10000; k++) {
    const Q = { t: ax(), c: ax(), s: [0.2 + Math.random() * 2, 0.2 + Math.random() * 2, 0.2 + Math.random() * 2], rax: ax(), ra: r() * 1.6, sax: ax(), so: r() * 1.6 };
    const p = ax(), d = dist(implT(p, Q, impl), specT(p, Q));
    if (d > worst) { worst = d; ce = { Q, p }; }
  }
  mark('x-code', worst < 1e-9 ? 'ok' : 'bad', worst < 1e-9 ? `10,000 random Transforms and points, with random unnormalised axes: largest gap ${worst === 0 ? 'zero' : sci(worst)}.` : `10,000 random Transforms: the worst point is off by ${worst.toFixed(3)}.`);
  log(`10,000 random Transforms: largest gap ${sci(worst)}`, worst < 1e-9 ? 'ok' : 'bad');
  $('#xf-heal').hidden = impl === 'code' || worst < 1e-9;
});
async function xfInit() {
  setTheorems(XF_TH);
  if (xok) { await loadWorld(xfXML()); worldLab = 'transform'; }
  cap('<span>The grey box is X_ITE\'s own Transform. <b>Yellow</b>: its corners and center as the code under test computes them. Drag to orbit.</span>');
  ov(''); xfUI(); xfUpdate();
}

/* =====================================================================
   5. BRDF  (Math/BRDF.lean)
   ===================================================================== */
const BR = { v: { rough: 0.45, m: 0.8, sr: 0.5, coat: 0.3, phi: 2.1, gain: 20 }, N: 41, pend: 0 };
const BSL = [['rough', 'roughness', 0.05, 1], ['m', 'sheen strength m', 0, 1], ['sr', 'sheen roughness', 0.1, 1], ['coat', 'coat strength', 0, 1], ['phi', 'azimuth between l and v', 0, 3.14], ['gain', 'height gain', 1, 60]];
const brXML = () => head + BG + "<NavigationInfo type='\"EXAMINE\" \"ANY\"'/><Viewpoint position='0 3.5 4.4' orientation='1 0 0 -0.66' centerOfRotation='0 0 0'/><DirectionalLight direction='0.3 -1 -0.4' intensity='0.6'/>" +
  `<Transform translation='-2 0 -2'><Shape><Appearance><Material diffuseColor='1 1 1' specularColor='0.15 0.15 0.15'/></Appearance><ElevationGrid DEF='EG' xDimension='41' zDimension='41' xSpacing='0.1' zSpacing='0.1' solid='false' creaseAngle='3' height='${Array(41 * 41).fill(0).join(' ')}'><Color DEF='EC' color='${Array(41 * 41).fill('0.85 0.85 0.83').join(' ')}'/></ElevationGrid></Shape>` +
  "<Shape><IndexedLineSet coordIndex='0 1 2 3 0 -1 0 2 -1'><Coordinate point='0 0 0 4 0 0 4 0 4 0 0 4'/></IndexedLineSet></Shape></Transform>" +
  '</Scene></X3D>';
const BR_TH = [
  { id: 'r-recip', says: 'The full BRDF is reciprocal: f(l, v) = f(v, l).', lean: 'withSheenKHR_reciprocal', stmt: '(∀ a b, mn a b = mn b a) →\nwithSheenKHR … nh nl nv … = withSheenKHR … nh nv nl …' },
  { id: 'r-defect', says: 'With one-direction sheen scaling, the error is exactly (1 − fc)·base·m·(E(n·l) − E(n·v)).', lean: 'withSheen_defect', stmt: 'withSheen … nh nl nv … - withSheen … nh nv nl … =\n  (1 - fc) * (base …) * m * (E nl - E nv)' },
  { id: 'r-base', says: 'GGX base plus coat, without sheen, is reciprocal.', lean: 'baseCoat_reciprocal', stmt: 'baseCoat sqrt pi a2 ca2 nh nl nv f diff fc =\nbaseCoat sqrt pi a2 ca2 nh nv nl f diff fc' },
  { id: 'r-dv', says: 'The height-correlated GGX term D·V is symmetric in n·l and n·v.', lean: 'ggxDV_symm', stmt: 'ggxDV sqrt pi a2 nh nl nv = ggxDV sqrt pi a2 nh nv nl' },
  { id: 'r-sheen', says: 'The sheen visibility denominator is symmetric.', lean: 'sheenDen_symm', stmt: 'sheenDen nl nv = sheenDen nv nl' },
  { id: 'r-vh', says: 'For unit l and v, v·h = l·h, so Fresnel is symmetric.', lean: 'vh_eq_lh', stmt: '|l| = 1 → |v| = 1 → v·(l + v) = l·(l + v)' }
];
const Ecurve = (mu, sr, kind) => kind === 'const' ? 0.25 : kind === 'steep' ? 0.7 * Math.pow(1 - mu, 5) * (0.4 + sr) : sr * (0.45 * Math.pow(1 - mu, 3) + 0.08);
function brdf(l, v, P, form, kind, parts) {
  const nl = l[2], nv = v[2], hh = add(l, v), hl = Math.hypot(...hh), h = hh.map(x => x / hl), nh = h[2], vh = v[0] * h[0] + v[1] * h[1] + v[2] * h[2];
  const al = P.rough * P.rough, a2 = al * al;
  const D = a2 / (Math.PI * (nh * nh * (a2 - 1) + 1) ** 2);
  const Vis = 0.5 / (nl * Math.sqrt(nv * nv * (1 - a2) + a2) + nv * Math.sqrt(nl * nl * (1 - a2) + a2));
  const F = 0.04 + 0.96 * Math.pow(1 - vh, 5);
  const base = D * Vis * F + 0.6 * (1 - F) / Math.PI;
  const as = P.sr * P.sr, Dc = (2 + 1 / as) * Math.pow(Math.max(1 - nh * nh, 0), 0.5 / as) / (2 * Math.PI), Vs = 1 / (4 * (nl + nv - nl * nv));
  const sheen = P.m * Dc * Vs;
  const ca = 0.01, Dcoat = ca / (Math.PI * (nh * nh * (ca - 1) + 1) ** 2), Vcoat = 0.5 / (nl * Math.sqrt(nv * nv * (1 - ca) + ca) + nv * Math.sqrt(nl * nl * (1 - ca) + ca));
  const fc = P.coat * (0.04 + 0.96 * Math.pow(1 - vh, 5));
  const Ev = Ecurve(nv, P.sr, kind), El = Ecurve(nl, P.sr, kind);
  const scale = form === 'khr' ? Math.min(1 - P.m * Ev, 1 - P.m * El) : 1 - P.m * Ev;
  if (parts) { parts.base = base; parts.fc = fc; parts.El = El; parts.Ev = Ev; parts.dv = D * Vis; parts.sd = 4 * (nl + nv - nl * nv); parts.vh = vh; parts.lh = l[0] * h[0] + l[1] * h[1] + l[2] * h[2]; parts.bc = fc * Dcoat * Vcoat + (1 - fc) * base; }
  return fc * Dcoat * Vcoat + (1 - fc) * (base * scale + sheen);
}
function brCompute() {
  const P = BR.v, form = radio('br-form'), kind = $('#br-e').value, N = BR.N, H = new Float64Array(N * N);
  let fmax = 0, dmax = 0, res = 0, dvS = 0, sdS = 0, vhS = 0, bcS = 0;
  const ang = i => (i / (N - 1)) * 85 * Math.PI / 180;
  for (let j = 0; j < N; j++) for (let i = 0; i < N; i++) {
    const tl = ang(i), tv = ang(j);
    const l = [Math.sin(tl), 0, Math.cos(tl)], v = [Math.sin(tv) * Math.cos(P.phi), Math.sin(tv) * Math.sin(P.phi), Math.cos(tv)];
    const a = {}, b = {};
    const f1 = brdf(l, v, P, form, kind, a), f2 = brdf(v, l, P, form, kind, b);
    const d = f1 - f2, pred = form === 'khr' ? 0 : (1 - a.fc) * a.base * P.m * (a.El - a.Ev);
    H[i + j * N] = d; fmax = Math.max(fmax, f1); dmax = Math.max(dmax, Math.abs(d)); res = Math.max(res, Math.abs(d - pred));
    dvS = Math.max(dvS, Math.abs(a.dv - b.dv)); sdS = Math.max(sdS, Math.abs(a.sd - b.sd)); vhS = Math.max(vhS, Math.abs(a.vh - a.lh)); bcS = Math.max(bcS, Math.abs(a.bc - b.bc));
  }
  const rel = dmax / fmax, flat = rel < 1e-9;
  mark('r-recip', flat ? 'ok' : 'bad', flat ? `Largest |f(l,v) − f(v,l)| over the grid: ${sci(dmax)}, rounding.` : `|f(l,v) − f(v,l)| reaches ${sci(dmax)}, ${(rel * 100).toFixed(1)}% of the peak value. ${form === 'khr' ? '' : 'This is the one-direction form; the KHR min form fixes it.'}`);
  mark('r-defect', res < 1e-9 * fmax ? 'ok' : 'bad', form === 'khr' ? `The KHR form has no defect to predict; residual ${sci(res)}.` : `The surface minus the Lean formula: largest residual ${sci(res)}, while the defect itself reaches ${sci(dmax)}.`);
  mark('r-base', bcS < 1e-9 * fmax ? 'ok' : 'bad', `Largest base-plus-coat asymmetry: ${sci(bcS)}.`);
  mark('r-dv', dvS < 1e-9 * fmax ? 'ok' : 'bad', `Largest D·V asymmetry: ${sci(dvS)}.`);
  mark('r-sheen', sdS < 1e-12 ? 'ok' : 'bad', `Largest asymmetry: ${sci(sdS)}.`);
  mark('r-vh', vhS < 1e-12 ? 'ok' : 'bad', `Largest |v·h − l·h|: ${sci(vhS)}.`);
  $('#br-heal').hidden = form === 'khr' || flat;
  cap(`<span>Left to right: light angle 0°→85°. Front to back: view angle. Height: f(l,v) − f(v,l) ×${P.gain} of peak. <b>Red</b> up, <b>blue</b> down, flat means reciprocal.</span>`);
  if (xok && worldLab === 'brdf') {
    const hs = [], cs = [];
    for (let k = 0; k < N * N; k++) {
      const y = (H[k] / fmax) * P.gain; hs.push(Math.max(-2, Math.min(2, y)));
      const t = Math.min(1, Math.abs(H[k] / fmax) * P.gain * 1.6);
      const c = H[k] >= 0 ? [0.85 + (0.84 - 0.85) * t, 0.85 + (0.18 - 0.85) * t, 0.83 + (0.13 - 0.83) * t] : [0.85 + (0.18 - 0.85) * t, 0.85 + (0.43 - 0.85) * t, 0.83 + (0.56 - 0.83) * t];
      cs.push(COL(...c));
    }
    const eg = nn('EG'); eg.set_height = new X3D.MFFloat(...hs); nn('EC').color = new X3D.MFColor(...cs);
  }
}
function brSchedule() { if (BR.pend) return; BR.pend = requestAnimationFrame(() => { BR.pend = 0; brCompute(); }); }
function brUI() {
  $('#br-sl').innerHTML = BSL.map(([k, l, a, b]) => `<label for="br-${k}">${l} <b id="br-${k}-v">${BR.v[k].toFixed(2)}</b><input type="range" id="br-${k}" data-k="${k}" min="${a}" max="${b}" step="0.01" value="${BR.v[k]}"></label>`).join('');
}
$('#br-sl').addEventListener('input', e => { const k = e.target.dataset.k; if (!k) return; BR.v[k] = +e.target.value; $(`#br-${k}-v`).textContent = BR.v[k].toFixed(2); brSchedule(); });
$('#br-e').addEventListener('change', brSchedule);
$$('input[name="br-form"]').forEach(r => r.addEventListener('change', () => { brSchedule(); log(`sheen scaling: ${r.nextElementSibling.textContent}`); }));
$('#br-heal').addEventListener('click', () => { $('#br-f-k').checked = true; brCompute(); log('healed: KHR min form', 'ok'); });
async function brInit() {
  setTheorems(BR_TH);
  if (xok) { await loadWorld(brXML()); worldLab = 'brdf'; }
  ov(''); brUI(); brCompute();
}

/* =====================================================================
   6. Field types and ROUTE typing  (Schema/*.lean)
   ===================================================================== */
// [node DEF, node type, field, standard type, standard access, X_ITE type, X_ITE access]
const FLD = [
  ['TS', 'TimeSensor', 'fraction_changed', 'SFFloat', 'outputOnly'], ['TS', 'TimeSensor', 'elapsedTime', 'SFTime', 'outputOnly'], ['TS', 'TimeSensor', 'cycleTime', 'SFTime', 'outputOnly'], ['TS', 'TimeSensor', 'isActive', 'SFBool', 'outputOnly'],
  ['SI', 'ScalarInterpolator', 'value_changed', 'SFFloat', 'outputOnly'], ['IS', 'IntegerSequencer', 'value_changed', 'SFInt32', 'outputOnly'], ['PI', 'PositionInterpolator', 'value_changed', 'SFVec3f', 'outputOnly'], ['BT', 'BooleanToggle', 'toggle', 'SFBool', 'inputOutput'],
  ['PS', 'ParticleSystem', 'particleLifetime', 'SFFloat', 'inputOutput', 'SFTime', 'inputOutput'], ['PS', 'ParticleSystem', 'lifetimeVariation', 'SFFloat', 'inputOutput'], ['PS', 'ParticleSystem', 'maxParticles', 'SFInt32', 'inputOutput'],
  ['BA', 'BufferAudioSource', 'loopStart', 'SFFloat', 'inputOutput', 'SFTime', 'inputOutput'], ['SI', 'ScalarInterpolator', 'set_fraction', 'SFFloat', 'inputOnly'], ['TR', 'Transform', 'translation', 'SFVec3f', 'inputOutput'],
  ['TS', 'TimeSensor', 'cycleInterval', 'SFTime', 'inputOutput'], ['TS', 'TimeSensor', 'enabled', 'SFBool', 'inputOutput'], ['VP', 'Viewpoint', 'set_bind', 'SFBool', 'inputOnly'], ['TS', 'TimeSensor', 'isActive', 'SFBool', 'outputOnly']
].map(([d, n, f, t, a, xt, xa]) => ({ d, n, f, t, a, xt: xt || t, xa: xa || a }));
const SRC = FLD.slice(0, 8), DST = FLD.slice(8);
const DIFFS = [['BufferAudioSource', 'loopEnd', 'SFFloat', 'SFTime', 'confirmed'], ['BufferAudioSource', 'loopStart', 'SFFloat', 'SFTime', 'confirmed'], ['InlineGeometry', 'smooth', 'initializeOnly', 'inputOutput', 'to confirm'], ['OrthoViewpoint', 'fieldOfView', 'MFFloat', 'SFVec4f', 'to confirm'], ['ParticleSystem', 'particleLifetime', 'SFFloat', 'SFTime', 'confirmed'], ['RenderedTexture', 'height', 'initializeOnly', 'inputOutput', 'to confirm']];
const legal = (s, d, x) => (x ? s.xt === d.xt : s.t === d.t) && ['outputOnly', 'inputOutput'].includes(x ? s.xa : s.a) && ['inputOnly', 'inputOutput'].includes(x ? d.xa : d.a);
const scXML = () => head + BG + "<NavigationInfo type='\"EXAMINE\" \"ANY\"'/><Viewpoint DEF='VP' position='0 1.2 7'/>" +
  "<TimeSensor DEF='TS' cycleInterval='3' loop='true'/><ScalarInterpolator DEF='SI' key='0 0.5 1' keyValue='0.3 3 0.3'/><IntegerSequencer DEF='IS' key='0 1' keyValue='50 400'/><PositionInterpolator DEF='PI' key='0 0.5 1' keyValue='-1 0 0 1 0 0 -1 0 0'/><BooleanToggle DEF='BT'/>" +
  "<ROUTE fromNode='TS' fromField='fraction_changed' toNode='SI' toField='set_fraction'/><ROUTE fromNode='TS' fromField='fraction_changed' toNode='PI' toField='set_fraction'/><ROUTE fromNode='TS' fromField='fraction_changed' toNode='IS' toField='set_fraction'/>" +
  "<Sound><BufferAudioSource DEF='BA'/></Sound>" +
  "<Transform DEF='TR' translation='0 -1 0'><ParticleSystem DEF='PS' maxParticles='400' particleLifetime='1.6' lifetimeVariation='0.2' particleSize='0.06 0.06' geometryType='QUAD'><ConeEmitter direction='0 1 0' angle='0.35' speed='2.2'/><ForcePhysicsModel force='0 -0.6 0'/><Appearance><Material emissiveColor='0.12 0.12 0.12' diffuseColor='0 0 0'/></Appearance></ParticleSystem>" +
  "<Shape><Appearance><Material diffuseColor='1 0.9 0'/></Appearance><Cylinder radius='0.25' height='0.2'/></Shape></Transform>" +
  '</Scene></X3D>';
const SC_TH = [
  { id: 's-diff', says: 'X_ITE and the standard disagree on exactly six fields.', lean: 'encodings_disagree_exactly', clause: 'X3DUOM', stmt: 'diffs = [loopEnd, loopStart, smooth,\n         fieldOfView, particleLifetime, height]\n  := by decide +kernel', kind: 'decided over 266 + 299 nodes' },
  { id: 's-rule', says: 'A ROUTE needs the same type at both ends, from an output to an input.', lean: 'rust_route_table_sound', clause: '4.4.8.2', stmt: 'badRouteEntries = [] := by decide +kernel' },
  { id: 's-self', says: 'X_ITE\'s live ROUTE checks follow its own field table.', lean: 'encodings_disagree_exactly', kind: 'checked live', stmt: 'Each live addRoute result matches the ROUTE rule\napplied to the X_ITE table the proof was run on.', hint: 'Press Try all 80 pairs.' },
  { id: 's-pred', says: 'Every live disagreement with the standard comes from one of the six.', lean: 'encodings_disagree_exactly', kind: 'checked live', stmt: 'live(src, dst) ≠ standard(src, dst) →\n  (dst.node, dst.field) ∈ diffs', hint: 'Press Try all 80 pairs.' },
  { id: 's-bind', says: 'The seven bindable nodes all have set_bind, isBound and bindTime.', lean: 'bindables_have_interface', clause: '7.2.2', stmt: 'badBindables = [] := by decide +kernel' }
];
async function liveRoute(s, d) {
  try { const r = S.addRoute(nn(s.d), s.f, nn(d.d), d.f); return { ok: true, r }; }
  catch (e) { return { ok: false, msg: String(e.message || e).split('\n')[0].slice(0, 160) }; }
}
const fname = x => `${x.n}.${x.f}`;
function scVerdict(s, d, live) {
  const st = legal(s, d, false), xt = legal(s, d, true);
  const cell = b => `<td class="${b ? 'y' : 'n'}">${b ? 'allowed' : 'refused'}</td>`;
  $('#sc-verdict').innerHTML = `<table><thead><tr><th>ROUTE</th><th>Standard (X3DUOM)</th><th>X_ITE's table</th><th>X_ITE, live</th></tr></thead><tbody><tr><td><code>${esc(fname(s))}</code> → <code>${esc(fname(d))}</code><br><span class="note">${esc(s.t)} ${esc(s.a)} → ${esc(d.t)}${d.xt !== d.t ? ` (X_ITE: ${esc(d.xt)})` : ''} ${esc(d.a)}</span></td>${cell(st)}${cell(xt)}${live ? cell(live.ok) : '<td>not tried</td>'}</tr></tbody></table>${live && !live.ok ? `<p class="note">X_ITE says: ${esc(live.msg)}</p>` : ''}` +
    `<h3 style="font-size:16px;margin:16px 0 4px">The six disagreements</h3><table><thead><tr><th>Field</th><th>Standard</th><th>X_ITE 16.9.1</th><th>Spec text</th></tr></thead><tbody>${DIFFS.map(r => `<tr><td><code>${r[0]}.${r[1]}</code></td><td>${r[2]}</td><td>${r[3]}</td><td>${r[4]}</td></tr>`).join('')}</tbody></table>`;
}
function scUI() {
  $('#sc-src').innerHTML = SRC.map((x, i) => `<option value="${i}">${esc(fname(x))} (${x.t})</option>`).join('');
  $('#sc-dst').innerHTML = DST.map((x, i) => `<option value="${i}">${esc(fname(x))} (${x.t}${x.xt !== x.t ? ', X_ITE ' + x.xt : ''})</option>`).join('');
  $('#sc-src').value = '4'; $('#sc-dst').value = '0';
  scVerdict(SRC[4], DST[0], null);
}
const scSel = () => [SRC[+$('#sc-src').value], DST[+$('#sc-dst').value]];
$('#sc-src').addEventListener('change', () => scVerdict(...scSel(), null));
$('#sc-dst').addEventListener('change', () => scVerdict(...scSel(), null));
let SC_LIVE = [];
$('#sc-try').addEventListener('click', async () => {
  const [s, d] = scSel(); if (!xok) { log('X_ITE is not available here', 'bad'); scVerdict(s, d, null); return; }
  const r = await liveRoute(s, d); if (r.ok) SC_LIVE.push(r.r);
  scVerdict(s, d, r);
  const st = legal(s, d, false);
  log(`${fname(s)} → ${fname(d)}: standard ${st ? 'allows' : 'refuses'}, X_ITE ${r.ok ? 'accepted' : 'refused'}${r.ok && s.f === 'cycleTime' && d.f === 'particleLifetime' ? ' (lifetime now ≈ ' + Math.round(xnow() / 3.156e7) + ' years)' : ''}`, st === r.ok ? 'ok' : 'bad');
});
$('#sc-clear').addEventListener('click', () => { for (const r of SC_LIVE) try { S.deleteRoute(r); } catch (e) { } SC_LIVE = []; if (xok) { nn('PS').particleLifetime = 1.6; } log('live ROUTEs removed'); });
$('#sc-all').addEventListener('click', async () => {
  if (!xok) { log('X_ITE is not available here', 'bad'); return; }
  let self = 0, n = 0; const dis = [], selfBad = [];
  for (const s of SRC) for (const d of DST) {
    n++;
    const r = await liveRoute(s, d); if (r.ok) try { S.deleteRoute(r.r); } catch (e) { }
    if (r.ok === legal(s, d, true)) self++; else selfBad.push(`${fname(s)} → ${fname(d)}`);
    if (r.ok !== legal(s, d, false)) dis.push([s, d, r.ok]);
  }
  const unexplained = dis.filter(([, d]) => !DIFFS.some(x => x[0] === d.n && x[1] === d.f));
  mark('s-self', self === n ? 'ok' : 'bad', self === n ? `${n} of ${n} live results match X_ITE's generated table.` : `${self} of ${n} match. Off: ${selfBad.slice(0, 3).join('; ')}.`);
  mark('s-pred', unexplained.length ? 'bad' : 'ok', `${dis.length} of ${n} pairs disagree with the standard, all on ${[...new Set(dis.map(([, d]) => fname(d)))].join(' and ')}${unexplained.length ? `; ${unexplained.length} not on the list` : ', both on the proved list'}.`);
  log(`80 live pairs: ${self}/${n} match X_ITE's table; ${dis.length} disagree with the standard`, unexplained.length || self !== n ? 'bad' : 'ok');
  dis.forEach(([s, d, ok]) => log(`  ${fname(s)} → ${fname(d)}: X_ITE ${ok ? 'accepts' : 'refuses'}, standard ${ok ? 'refuses' : 'allows'}`, 'gap'));
});
async function scInit() {
  setTheorems(SC_TH);
  mark('s-diff', 'ok', 'Kernel-checked: loopEnd, loopStart, smooth, fieldOfView, particleLifetime, height.');
  mark('s-rule', 'ok', 'Kernel-checked for x3d.wgpu\'s 30-entry ROUTE table.');
  mark('s-bind', 'ok', 'Background, Fog, GeoViewpoint, NavigationInfo, OrthoViewpoint, TextureBackground, Viewpoint.');
  if (xok) { await loadWorld(scXML()); worldLab = 'schema'; SC_LIVE = []; }
  cap('<span>A ParticleSystem, a TimeSensor and three interpolators. Route their fields together and see who accepts what.</span>');
  ov(''); scUI();
}

/* ---------- tabs ---------- */
const INIT = { cascade: caInit, binding: biInit, time: tmInit, transform: xfInit, brdf: brInit, schema: scInit };
let curLab = null, switching = Promise.resolve();
function show(id) {
  if (!INIT[id] && id !== 'findings') id = 'cascade';
  if (id === curLab) return;
  curLab = id;
  $$('#tabs button').forEach(b => b.setAttribute('aria-selected', b.dataset.lab === id));
  $$('.sec').forEach(s => s.classList.toggle('on', s.dataset.for === id));
  $('#labview').hidden = id === 'findings';
  if (location.hash.slice(1) !== id) history.replaceState(null, '', '#' + id);
  if (id === 'findings') return;
  $('#log').textContent = '';
  switching = switching.then(() => INIT[id]()).catch(e => { log('error: ' + e.message, 'bad'); console.error(e); });
}
$('#tabs').addEventListener('click', e => { const b = e.target.closest('button'); if (b) show(b.dataset.lab); });
$('#tabs').addEventListener('keydown', e => {
  if (!['ArrowLeft', 'ArrowRight'].includes(e.key)) return;
  const bs = $$('#tabs button'), i = bs.indexOf(document.activeElement); if (i < 0) return;
  const j = (i + (e.key === 'ArrowRight' ? 1 : -1) + bs.length) % bs.length; bs[j].focus(); show(bs[j].dataset.lab);
});
addEventListener('hashchange', () => show(location.hash.slice(1)));
const ro = new ResizeObserver(() => { if (curLab === 'cascade') caLabels(); tmDraw(); });
ro.observe($('#stage'));

function start() {
  biUI();
  requestAnimationFrame(caGlowLoop);
  show(location.hash.slice(1) || 'cascade');
}
function noX3D(why) {
  xok = false;
  $$('input[value="xite"]').forEach(r => { r.disabled = true; r.nextElementSibling.style.opacity = .45; });
  const alt = { 'ca-impl': 'ca-i-lean', 'bi-impl': 'bi-i-fix', 'tm-impl': 'tm-i-fmod' };
  for (const k in alt) $('#' + alt[k]).checked = true;
  $('#stage').innerHTML = `<p class="nogl">The live X3D browser couldn't start here (${esc(why)}). The models, mutants and theorem checks all still run.</p>`;
}
if (window.X3D) {
  let started = false;
  const go = () => { if (started) return; started = true; start(); };
  X3D(() => {
    try { B = X3D.getBrowser('#x3d'); B.setBrowserOption && B.setBrowserOption('PrimitiveQuality', 'HIGH'); xok = true; }
    catch (e) { noX3D(e.message); }
    go();
  }, e => { noX3D(String(e && e.message || 'no WebGL 2')); go(); });
  setTimeout(() => { if (!started) { noX3D('it took too long to load'); go(); } }, 15000);
} else { noX3D('the X_ITE script did not load'); start(); }
}
