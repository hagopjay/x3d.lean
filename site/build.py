"""Build the GitHub Pages site into docs/ (Pages serves docs/ from main).

    pip install markdown
    python3 site/build.py            # write docs/
    python3 site/build.py --check    # fail if docs/ is not what this would write

Sources: site/ (template, pages, assets), theorems.json and loom-graph.json at the root,
poc/proof-lab/src (the lab), docs/*.md (prior art, paper). docs/evaluation.html and
docs/cycle1.html are edited in place: their links out of docs/ point at GitHub.
"""
import filecmp, json, pathlib, re, shutil, sys, tempfile
import markdown

ROOT = pathlib.Path(__file__).resolve().parent.parent
SITE = ROOT / "site"
REPO = "https://github.com/hagopjay/x3d.lean"
NAV = [("", "Overview"), ("lab/", "Proof lab"), ("mcp/", "MCP demo"), ("theorems/", "Theorems"),
       ("#findings", "Findings"), ("prior-art/", "Prior art"), ("paper/", "Paper"), ("evaluation.html", "Evaluation")]
SAYS = {
    "Schema.Facts": "Field tables from X3DUOM, X_ITE and x3d.wgpu, decided by the kernel: defaults in range, the bindable interface, the ROUTE table, exactly six X_ITE disagreements",
    "Events.Cascade": "ROUTE cascades terminate, and every schedule that stops reaches the same fields and fires the same ROUTEs; fan-in values do depend on order",
    "Events.Bindable": "The binding stack of 7.2.2: no duplicates, isBound FALSE only to the old top and TRUE only to the new top",
    "Events.Time": "TimeSensor: elapsedTime monotone and frozen while paused; fraction in [0,1], 1 exactly at cycle ends, periodic",
    "Math.Quaternion": "Quaternion composition over any commutative ring, and the rotation matrices it gives",
    "Math.Transform": "x3d.wgpu's fused Transform matrix equals the standard's seven-factor product",
    "Math.BRDF": "Reciprocity of GGX·Smith and the coat; the exact defect of one-direction sheen; the KHR form is reciprocal",
    "MCP.SceneOps": "x3d_mcp's scene editor: six counterexamples, and the fixed edits proved to keep every ROUTE and USE pointing at a live DEF",
}

def page(title, desc, body, base, current, scripts=""):
    nav = "\n".join(f'<a class="n" href="{base}{h}"{" aria-current=page" if h == current else ""}>{t}</a>'
                    if not h.startswith("#") else f'<a class="n" href="{base}{h}">{t}</a>' for h, t in NAV)
    t = (SITE / "template.html").read_text()
    return (t.replace("{{TITLE}}", title).replace("{{DESC}}", desc).replace("{{NAV}}", nav)
             .replace("{{BODY}}", body).replace("{{SCRIPTS}}", scripts).replace("{{B}}", base))

def theorem_sources(th):
    """Each theorem's file and line, for links to its proof."""
    out = []
    for t in th:
        f = ROOT / (t["module"].replace(".", "/") + ".lean")
        short = t["name"].split(".")[-1]
        lines = f.read_text().splitlines() if f.exists() else []
        line = next((i for i, l in enumerate(lines, 1)
                     if re.match(rf"\s*(private\s+)?theorem\s+(\S+\.)?{re.escape(short)}\b", l)), None)
        if line is None:  # a structure field, such as Inv.sound
            line = next((i for i, l in enumerate(lines, 1) if re.match(rf"\s+{re.escape(short)}\s*:", l)), None)
        out.append(dict(t, src=f"{f.relative_to(ROOT)}#L{line}" if line else str(f.relative_to(ROOT))))
    return out

def md_page(src, title, desc, current):
    html = markdown.markdown(src.read_text(), extensions=["tables", "fenced_code"])
    html = re.sub(r"<table>", '<div class="tbl"><table>', html).replace("</table>", "</table></div>")
    return page(title, desc, f'<main class="band"><div class="wrap narrow prose">{html}</div></main>', "../", current)

def build(out: pathlib.Path):
    th = json.loads((ROOT / "theorems.json").read_text())
    g = json.loads((ROOT / "loom-graph.json").read_text())
    (out / "data").mkdir(parents=True, exist_ok=True)
    (out / "data" / "theorems.json").write_text(json.dumps(theorem_sources(th), ensure_ascii=False, indent=1) + "\n")
    shutil.copy(ROOT / "loom-graph.json", out / "data" / "loom-graph.json")
    shutil.copytree(SITE / "assets", out / "assets", dirs_exist_ok=True)
    (out / ".nojekyll").write_text("")
    mods = {}
    for t in th:
        mods.setdefault(t["module"].removeprefix("X3DSpec."), []).append(t)
    rows = "\n".join(f'  <tr><td><a href="theorems/"><code>{m}</code></a></td><td>{SAYS.get(m, "")}</td><td class="n">{len(v)}</td></tr>'
                     for m, v in sorted(mods.items(), key=lambda kv: -len(kv[1])))
    kinds = {k: sum(1 for n in g["nodes"] if n["kind"] == k) for k in ("Theorem", "SpecClause", "Finding", "Module")}
    counts = f'{kinds["Theorem"]} theorems, {kinds["SpecClause"]} spec clauses, {kinds["Finding"]} findings and {kinds["Module"]} modules'
    fill = lambda s: (s.replace("{{N_THEOREMS}}", str(len(th))).replace("{{N_MODULES}}", str(len(mods)))
                       .replace("{{MODULE_ROWS}}", rows).replace("{{GRAPH_COUNTS}}", counts))
    xite = '<script src="https://cdn.jsdelivr.net/npm/x_ite@16.9.1/dist/x_ite.min.js"></script>'
    pages = {
        "index.html": page("x3d.lean: X3D, machine-checked", "A Lean 4 model of X3D's run-time semantics, proved and used as a referee against X_ITE, x3d.wgpu and x3d_mcp.",
                           fill((SITE / "pages" / "index.html").read_text()), "", "",
                           f'{xite}\n<script src="assets/graph.js"></script>\n<script src="assets/home.js"></script>'),
        "theorems/index.html": page("Theorem explorer · x3d.lean", "Every theorem in the x3d.lean model of X3D, with its statement, clause, axioms and proof.",
                                    fill((SITE / "pages" / "theorems.html").read_text()), "../", "theorems/",
                                    f'{xite}\n<script src="../assets/graph.js"></script>\n<script src="../assets/theorems.js"></script>'),
        "mcp/index.html": page("Break an MCP scene · x3d.lean", "Six sequences of x3d_mcp tool calls that break an X3D scene, on the editor as it was and with the Lean-checked fix, live in X_ITE.",
                               (SITE / "pages" / "mcp.html").read_text(), "../", "mcp/", f'{xite}\n<script src="../assets/mcp.js"></script>'),
        "prior-art/index.html": md_page(ROOT / "docs" / "prior-art.md", "Prior art: formal methods in 3D · x3d.lean", "Formal methods across all 3D graphics and visualization work, in 11 fields, with a gap analysis.", "prior-art/"),
        "paper/index.html": md_page(ROOT / "docs" / "paper-outline.md", "Paper outline · x3d.lean", "Proved semantics as a test oracle for X3D: the paper outline.", "paper/"),
    }
    for rel, html in pages.items():
        (out / rel).parent.mkdir(parents=True, exist_ok=True)
        (out / rel).write_text(html)
    # the lab, with a way back
    lab = (ROOT / "poc/proof-lab/src/page.html").read_text().replace("/*APP*/", (ROOT / "poc/proof-lab/src/app.js").read_text())
    back = ('<div style="font:500 14px/1.2 Hanken Grotesk,system-ui,sans-serif;padding:10px max(4vw,16px);border-bottom:1px solid #c4c4bf">'
            '<a href="../" style="color:inherit">← x3d.lean</a> · <a href="https://github.com/hagopjay/x3d.lean/tree/main/poc/proof-lab" style="color:inherit">source</a></div>')
    (out / "lab").mkdir(exist_ok=True)
    (out / "lab" / "index.html").write_text(lab.replace("<body>", "<body>\n" + back, 1))
    # the two reports: links that leave docs/ go to GitHub
    for name in ("evaluation.html", "cycle1.html"):
        s = (ROOT / "docs" / name).read_text()
        s = re.sub(r'href="\.\./([^"]*)"', lambda m: f'href="{REPO}/{"tree" if m.group(1).endswith("/") or "." not in m.group(1).split("/")[-1] else "blob"}/main/{m.group(1)}"', s)
        (out / name).write_text(s)

def main():
    docs = ROOT / "docs"
    if "--check" in sys.argv:
        with tempfile.TemporaryDirectory() as d:
            tmp = pathlib.Path(d)
            for f in docs.glob("*.md"):
                shutil.copy(f, tmp / f.name)
            build(tmp)
            bad = [str(p.relative_to(tmp)) for p in tmp.rglob("*") if p.is_file() and p.suffix != ".md"
                   and (not (docs / p.relative_to(tmp)).exists() or not filecmp.cmp(p, docs / p.relative_to(tmp), shallow=False))]
            print("docs/ is up to date" if not bad else "docs/ is stale: " + ", ".join(bad) + "\nrun python3 site/build.py")
            sys.exit(1 if bad else 0)
    build(docs)
    print("wrote", ", ".join(sorted(str(p.relative_to(docs)) for p in docs.rglob("*.html"))))

if __name__ == "__main__":
    main()
