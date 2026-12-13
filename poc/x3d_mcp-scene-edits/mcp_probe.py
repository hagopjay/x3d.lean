"""Six edit sequences through x3d_mcp's SceneManager, each checked by the validator.
Usage: python -I mcp_probe.py /path/to/x3d_mcp"""
import sys; sys.path.insert(0, sys.argv[1] + "/src")
from x3d_utils.scene import SceneManager, SceneError
from validation.semantic import semantic_diagnostics

def check(tag, build):
    try:
        s, look = build()
    except SceneError as e:
        print(f"{tag}\n   refused: {e}"); return
    xml = s.to_xml()
    try:
        errs = [d.message[:90] for d in semantic_diagnostics(xml) if d.level == "error"]
    except Exception as e:
        errs = [f"validator raised {type(e).__name__}: {e}"]
    print(f"{tag}\n   semantic errors: {len(errs)} {errs[:2]}" + (f"\n   {look(s, xml)}" if look else ""))

def animated():
    s = SceneManager()
    t = s.create_node("TimeSensor", loop=True); s.def_node(t, "Clock")
    i = s.create_node("PositionInterpolator", key=[0, 1], keyValue=[(0, 0, 0), (1, 0, 0)]); s.def_node(i, "Mover")
    door = s.create_node("Transform"); s.def_node(door, "Door")
    s.add_route(t, "fraction_changed", i, "set_fraction"); s.add_route(i, "value_changed", door, "set_translation")
    return s, t, door

routes = lambda s, xml: "ROUTEs written: " + str([l.split("toNode=")[1][:-2] for l in xml.splitlines() if "<ROUTE" in l])

def b1():
    s, t, door = animated(); s.remove_node(door); return s, routes
def b2():
    s, t, door = animated(); s.remove_node(door)
    crane = s.create_node("Transform"); s.def_node(crane, "Door")   # an unrelated Transform reuses the name
    return s, routes
def b3():
    s, t, door = animated(); s.def_node(t, "Clock2"); return s, routes
def b4():
    s = SceneManager(); g = s.create_node("Group"); sh = s.create_node("Shape"); s.def_node(sh, "Panel")
    s.add_child(g, sh); u = s.use_node("Panel"); s.add_child(g, u); s.remove_node(sh); return s, None
def b5():
    s = SceneManager(); p = s.create_node("Group"); c = s.create_node("Group"); s.add_child(p, c); s.add_child(c, p)
    return s, lambda s, xml: f"Groups written: {xml.count('<Group')} of 2"
def b6():
    s = SceneManager(); ap = s.create_node("Appearance")
    s.add_child(ap, s.create_node("Material", diffuseColor=(1, 0, 0))); s.add_child(ap, s.create_node("Material", diffuseColor=(0, 0, 1)))
    return s, lambda s, xml: f"Materials written: {xml.count('<Material')} of 2"

for tag, b in [("1 remove a node a ROUTE targets", b1), ("2 ...then give its DEF name to a new Transform", b2),
               ("3 rename a DEF a ROUTE uses", b3), ("4 remove a DEF that a USE copies", b4),
               ("5 put a Group inside its own child", b5), ("6 two Materials into Appearance.material (SFNode)", b6)]:
    check(tag, b)
