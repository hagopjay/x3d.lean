"""Inline src/app.js into src/page.html and write index.html.

    python3 -I build.py                 # index.html, X_ITE from the jsDelivr CDN
    python3 -I build.py --local DIR     # also DIR/lab.html, X_ITE from DIR/x_ite/x_ite.min.js (offline tests)
"""
import pathlib
import sys

HERE = pathlib.Path(__file__).resolve().parent
CDN = "https://cdn.jsdelivr.net/npm/x_ite@16.9.1/dist/x_ite.min.js"

page = (HERE / "src" / "page.html").read_text()
app = (HERE / "src" / "app.js").read_text()
out = page.replace("/*APP*/", app)
(HERE / "index.html").write_text(out)
if len(sys.argv) == 3 and sys.argv[1] == "--local":
    d = pathlib.Path(sys.argv[2])
    d.mkdir(parents=True, exist_ok=True)
    (d / "lab.html").write_text(out.replace(CDN, "x_ite/x_ite.min.js"))
print(len(out), "bytes")
