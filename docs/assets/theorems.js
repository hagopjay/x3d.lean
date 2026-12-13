(async () => {
  const $ = s => document.querySelector(s);
  const esc = s => String(s).replace(/[&<>"']/g, c => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' }[c]));
  const REPO = 'https://github.com/hagopjay/x3d.lean/blob/main/';
  const [th, g] = await Promise.all([fetch('../data/theorems.json').then(r => r.json()), fetch('../data/loom-graph.json').then(r => r.json())]);
  const byName = new Map(th.map(t => [t.name, t]));
  const shortName = n => n.split('.').pop();
  const modShort = m => m.replace(/^X3DSpec\./, '');
  let graph = null;
  const edgesOf = id => g.edges.filter(e => e.src === id || e.dst === id);
  function show(id) {
    const t = byName.get(id), d = $('#detail');
    if (graph) graph.highlight(id);
    if (t) {
      const ax = t.axioms.length ? t.axioms.map(a => `<code>${esc(a)}</code>`).join(' ') : 'none';
      const rel = edgesOf(id).filter(e => !e.src.startsWith('Module: ')).map(e => e.src === id ? e.dst : e.src);
      d.innerHTML = `<p class="kick">${esc(modShort(t.module))}</p><h3 style="overflow-wrap:anywhere">${esc(shortName(t.name))}</h3>` +
        (t.doc ? `<p>${esc(t.doc.replace(/\[19775-1 [^\]]*\]/g, '').trim())}</p>` : '') +
        `<pre style="white-space:pre-wrap;margin:10px 0"><code>${esc(t.statement)}</code></pre>` +
        `<p class="note">Clause: ${t.clauses.length ? t.clauses.map(c => '19775-1 ' + esc(c)).join(', ') : 'none cited'} · Axioms: ${ax} · <span class="st ok">${esc(t.status)}</span></p>` +
        (rel.length ? `<p class="note">Linked: ${rel.map(r => `<a href="#" data-id="${esc(r)}">${esc(LoomGraph.short(r))}</a>`).join(' · ')}</p>` : '') +
        (t.src ? `<p><a href="${REPO}${esc(t.src)}">Read the proof on GitHub →</a></p>` : '');
    } else {
      const kind = id.startsWith('Module: ') ? 'Module' : id.startsWith('Finding: ') ? 'Finding' : 'Spec clause';
      const rel = edgesOf(id).map(e => e.src === id ? e.dst : e.src);
      d.innerHTML = `<p class="kick">${kind}</p><h3>${esc(LoomGraph.short(id))}</h3>` +
        `<p class="note">${rel.length} linked theorem${rel.length === 1 ? '' : 's'}:</p><ul style="padding-left:20px;margin:0">${rel.map(r => `<li><a href="#" data-id="${esc(r)}">${esc(shortName(r))}</a></li>`).join('')}</ul>`;
    }
  }
  $('#detail').addEventListener('click', e => { const a = e.target.closest('a[data-id]'); if (a) { e.preventDefault(); show(a.dataset.id); } });
  const mods = [...new Set(th.map(t => t.module))].sort();
  $('#mod').innerHTML += mods.map(m => `<option value="${esc(m)}">${esc(modShort(m))}</option>`).join('');
  function rows() {
    const q = $('#q').value.trim().toLowerCase(), m = $('#mod').value;
    const list = th.filter(t => (!m || t.module === m) && (!q || (t.name + ' ' + t.statement + ' ' + t.doc + ' ' + t.clauses.join(' ')).toLowerCase().includes(q)));
    $('#count').textContent = `${list.length} of ${th.length} theorems`;
    $('#rows').innerHTML = list.map(t => `<tr><td><a href="#" data-id="${esc(t.name)}"><code>${esc(shortName(t.name))}</code></a><br><span class="note">${esc(modShort(t.module))}</span></td><td><code style="white-space:pre-wrap">${esc(t.statement.length > 220 ? t.statement.slice(0, 220) + '…' : t.statement)}</code></td><td>${t.clauses.map(esc).join(', ') || '<span class="note">none</span>'}</td></tr>`).join('');
  }
  $('#rows').addEventListener('click', e => { const a = e.target.closest('a[data-id]'); if (a) { e.preventDefault(); show(a.dataset.id); $('#detail').scrollIntoView({ block: 'nearest', behavior: 'smooth' }); } });
  $('#q').addEventListener('input', rows); $('#mod').addEventListener('change', rows); rows();
  const c = k => g.nodes.filter(n => n.kind === k).length;
  $('#legend').textContent = `${c('Theorem')} theorems, ${c('SpecClause')} clauses, ${c('Finding')} findings, ${c('Module')} modules`;
  graph = await LoomGraph.mount('#x3d', g, { rotate: false, onPick: n => show(n.id),
    fail: why => { $('#stage').innerHTML = `<p class="nogl">The live X3D view could not start here (${esc(why)}). The list below has every theorem.</p>`; } });
  let spin = false;
  $('#spin').addEventListener('click', () => { spin = !spin; graph.setRotate(spin); $('#spin').setAttribute('aria-pressed', spin); $('#spin').textContent = spin ? 'Stop turning' : 'Turn the graph'; });
  const first = location.hash.slice(1); const ids = new Set(g.nodes.map(n => n.id)), want = decodeURIComponent(first);
  show(ids.has(want) ? want : 'X3DSpec.MCP.remove_then_reuse_retargets');
})();
