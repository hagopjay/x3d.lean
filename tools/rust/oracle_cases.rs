//! Writes random event-model cases and what x3d-scene does with them, for the Lean oracle
//! (`lake exe x3d-oracle`) to check. Copy into crates/x3d-scene/tests/ and run:
//!   ORACLE_OUT=/tmp/cases.json cargo test -p x3d-scene --release --test oracle_cases
use x3d_scene::runtime::Value;
use x3d_scene::{Scene, parse_str};

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
}

fn scene(body: &str) -> Scene {
    parse_str(&format!("<X3D><Scene>{body}</Scene></X3D>")).unwrap()
}

/// Random ROUTE graphs over Transforms (translation_changed -> set_translation, cycles and
/// self-loops allowed, no duplicate ROUTEs). One set_translation is injected; we record how many
/// translation_changed events each Transform sends in that timestamp.
fn cascade_case(rng: &mut Rng) -> String {
    let n = 2 + rng.below(6) as usize;
    let mut routes: Vec<(usize, usize)> = Vec::new();
    for _ in 0..(1 + rng.below(3 * n as u64)) {
        let r = (rng.below(n as u64) as usize, rng.below(n as u64) as usize);
        if !routes.contains(&r) {
            routes.push(r);
        }
    }
    let start = routes[rng.below(routes.len() as u64) as usize].0;
    let mut body = String::new();
    for i in 0..n {
        body += &format!("<Transform DEF='T{i}'><Shape><Box/></Shape></Transform>");
    }
    for (a, b) in &routes {
        body += &format!(
            "<ROUTE fromNode='T{a}' fromField='translation_changed' toNode='T{b}' toField='set_translation'/>"
        );
    }
    let mut s = scene(&body);
    s.advance(0.0);
    let ev = s.inject(&format!("T{start}"), "set_translation", Value::Vec3(glam::Vec3::new(1.0, 2.0, 3.0)), 1.0);
    let counts: Vec<usize> = (0..n)
        .map(|i| {
            ev.iter()
                .filter(|(d, f, _)| d == &format!("T{i}") && (f == "translation_changed" || f == "translation"))
                .count()
        })
        .collect();
    let rs: Vec<String> = routes.iter().map(|(a, b)| format!("[{a},{b}]")).collect();
    format!("{{\"kind\":\"cascade\",\"n\":{n},\"routes\":[{}],\"start\":{start},\"rust\":{counts:?}}}", rs.join(","))
}

/// Random set_bind sequences over four Viewpoints. We record the bound Viewpoint and the isBound
/// events after each one.
fn bind_case(rng: &mut Rng) -> String {
    let n = 4;
    let mut body = String::new();
    for i in 0..n {
        body += &format!("<Viewpoint DEF='V{i}' position='0 0 {}'/>", 10 + i);
    }
    body += "<BooleanToggle DEF='Sink'/>";
    for i in 0..n {
        body += &format!("<ROUTE fromNode='V{i}' fromField='isBound' toNode='Sink' toField='set_boolean'/>");
    }
    let mut s = scene(&body);
    let _ = s.inject("Sink", "nothing", Value::Bool(true), 0.0); // the load-time bind of V0
    let mut ops = Vec::new();
    let mut steps = Vec::new();
    for k in 0..(1 + rng.below(8)) {
        let v = rng.below(n) as usize;
        let b = rng.below(3) != 0;
        let ev = s.inject(&format!("V{v}"), "set_bind", Value::Bool(b), 1.0 + k as f64);
        let mut bound: Vec<String> = ev
            .iter()
            .filter(|(_, f, _)| f == "isBound")
            .map(|(d, _, val)| format!("[{},{}]", &d[1..], matches!(val, Value::Bool(true))))
            .collect();
        bound.sort();
        ops.push(format!("[{v},{b}]"));
        steps.push(format!("{{\"top\":{},\"isBound\":[{}]}}", s.bound_viewpoint(), bound.join(",")));
    }
    format!("{{\"kind\":\"bind\",\"n\":{n},\"ops\":[{}],\"rust\":[{}]}}", ops.join(","), steps.join(","))
}

#[test]
fn write_oracle_cases() {
    let mut rng = Rng(0x9E37_79B9_7F4A_7C15);
    let count: usize = std::env::var("ORACLE_CASES").ok().and_then(|c| c.parse().ok()).unwrap_or(500);
    let mut cases = Vec::new();
    for _ in 0..count {
        cases.push(cascade_case(&mut rng));
        cases.push(bind_case(&mut rng));
    }
    let out = std::env::var("ORACLE_OUT").unwrap_or_else(|_| "/tmp/oracle_cases.json".into());
    std::fs::write(out, format!("[{}]", cases.join(",\n"))).unwrap();
}
