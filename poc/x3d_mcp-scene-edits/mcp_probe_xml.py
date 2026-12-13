"""Three document-level edits through x3d_mcp's tools/scene_ops.py, each checked by the validator.
Usage: python -I mcp_probe_xml.py /path/to/x3d_mcp"""
import sys; sys.path.insert(0, sys.argv[1] + "/src")
from tools.scene_ops import _remove_node, _move_node
from validation.semantic import semantic_diagnostics
from validation.validate import validate_xml
DOC = """<?xml version="1.0" encoding="UTF-8"?>
<X3D profile='Immersive' version='4.0'><Scene>
<Transform DEF='Door'><Transform DEF='Hinge'><Shape DEF='Panel'><Box/></Shape></Transform></Transform>
<Transform DEF='Copy'><Shape USE='Panel'/></Transform>
<TimeSensor DEF='Clock' loop='true'/>
<PositionInterpolator DEF='Mover' key='0 1' keyValue='0 0 0 1 0 0'/>
<ROUTE fromNode='Clock' fromField='fraction_changed' toNode='Mover' toField='set_fraction'/>
<ROUTE fromNode='Mover' fromField='value_changed' toNode='Door' toField='set_translation'/>
</Scene></X3D>"""
def show(tag, out):
    if not out.lstrip().startswith("<"):
        print(tag, "-> refused:", out[:140]); return
    errs = [d.message[:100] for d in semantic_diagnostics(out) if d.level == "error"]
    print(tag, "-> XSD valid:", validate_xml(out)["valid"], "| semantic errors:", len(errs), errs[:2])
show("remove Door (ROUTE target, holds the DEF a USE copies)", _remove_node(DOC, def_name="Door"))
show("move Door into its own child Hinge", _move_node(DOC, "Door", new_parent_def="Hinge"))
show("remove Door when nothing copies it", _remove_node(DOC.replace("<Transform DEF='Copy'><Shape USE='Panel'/></Transform>", ""), def_name="Door"))
