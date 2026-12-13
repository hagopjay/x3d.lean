(async () => {
  const g = await fetch('data/loom-graph.json').then(r => r.json());
  await LoomGraph.mount('#x3d', g, { rotate: true, onPick: n => { location.href = 'theorems/#' + encodeURIComponent(n.id); },
    fail: why => { document.getElementById('stage').innerHTML = `<p class="nogl">The live X3D view could not start here (${why}). <a href="theorems/">The explorer</a> lists every theorem.</p>`; } });
})();
