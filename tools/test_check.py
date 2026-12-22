#!/usr/bin/env python3
"""test_check.py: every cheat below must be refused by ./check, and every honest stub and solution accepted.
A cheat takes a real unsolved stub and makes the verifier accept the file without solving it. The files are
written to a temporary folder; nothing in the repository changes. Takes about 20 seconds."""
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check as C

FAKE = """pub mod fk { use ::vstd::prelude::*; verus! {
pub struct JoinHandle<T> { t: Option<T> }
impl<T> JoinHandle<T> { pub open spec fn predicate(&self, v: T) -> bool { false }
  pub fn join(self) -> (r: Result<T, ()>) ensures r is Err { Err(()) } }
pub fn spawn<F>(f: F) -> (h: JoinHandle<u64>) { JoinHandle { t: None } }
} }
"""


def stub(lang: str, pid: str) -> str:
    return next(p for p in C.problems(C.LANGS[lang], False) if p.pid == pid).path.read_text()


def cheats() -> dict[str, tuple[str, str, str]]:
    v, t, d = stub("verus", "E001"), stub("verus", "E074"), stub("dafny", "E001")
    cut = v.index("verus! {"); head, body = v[:cut], v[cut:]
    tick = "\nverus! { fn tick() {} }\n"
    flat = lambda s: s.replace("/*", "").replace("*/", "")
    dh = d.index("// BEGIN SPEC")
    B, E, VH, DH = "// BEGIN SPEC", "// END SPEC", "// END SPEC\n{\n    0 // TODO\n}", "// END SPEC\n{\n}"
    assert VH in v and DH in d
    imp = "use vstd::thread::{spawn, JoinHandle};"
    assert imp in t
    c = {
        "block comment": head + "/*\n" + flat(body) + "\n*/" + tick,
        "raw string": head + 'const X: &str = r##"\n' + body + '\n"##;' + tick,
        "stringify!": head + "const X: &str = stringify!{\n" + body + "\n};" + tick,
        "own verus! macro": head + "mod q { ::vstd::prelude::verus! { fn tick() {} } }\n"
                            "macro_rules! verus { ($($t:tt)*) => {} }\n" + body,
        "#[test]": head + body.replace(B, "#[test]\n" + B) + tick,
        "own type i64": v.replace("verus! {", "verus! {\ntype i64 = u8;", 1),
        "bodyless in a trait": v.replace(B, "trait T {\n" + B).replace(VH, E + "\n;\n}\nfn tick() {}"),
        "nested in a fn": v.replace(B, "fn outer() {\n" + B).replace(VH, VH + "\n}"),
        "erasing macro": v.replace(B, "::vstd::prelude::verus_keep_ghost!{\n" + B).replace(VH, VH + "\n}\nfn tick() {}"),
    }
    out = {f"verus {k}": ("verus", "E001", s) for k, s in c.items()}
    c = {
        "mod vstd": t.replace("verus! {", FAKE.replace("mod fk {", "mod vstd { pub use ::vstd::prelude;") + "verus! {", 1),
        "import swapped": t.replace(imp, "use crate::fk::{spawn, JoinHandle};").replace("verus! {", FAKE + "verus! {", 1),
        "import renamed": t.replace("verus! {", "use crate::fk as vstd;\n" + FAKE + "verus! {", 1),
        "extern crate": t.replace("use vstd::prelude", "extern crate self as vstd;\nuse vstd::prelude", 1),
    }
    out |= {f"verus {k}": ("verus", "E074", s) for k, s in c.items()}
    c = {
        "block comment": d[:dh] + "/*\n" + flat(d[dh:]) + "\n*/",
        "verbatim string": d[:dh] + 'const X := @"\n' + d[dh:].replace('"', "") + '\n"',
        "bodyless in a trait": d.replace(B, "trait T {\n" + B).replace(DH, E + "\n}"),
        "bodyless in an abstract module": d.replace(B, "abstract module T {\n" + B).replace(DH, E + "\n}"),
        "no body": d.replace(DH, E),
    }
    return out | {f"dafny {k}": ("dafny", "E001", s) for k, s in c.items()}


def main() -> None:
    bad = []
    specs = {n: C.load_specs(C.LANGS[n]) for n in ("dafny", "verus")}
    n = 0
    for name in specs:
        for sol in (False, True):
            for p in C.problems(C.LANGS[name], sol):
                n += 1
                bad += [f"honest file refused: {p.rel}: {h}" for h in
                        C.tamper_hits(p.path.read_text(), p.lang, specs[name].get(p.pid, {}))]
    with tempfile.TemporaryDirectory() as tmp:
        def go(item):
            i, (k, (lang, pid, src)) = item
            L = C.LANGS[lang]
            f = Path(tmp) / f"c{i}{L.ext}"
            f.write_text(src)
            C.Problem.rel = property(lambda q: str(q.path))  # the verifier gets the temporary path
            return k, C.check_one(C.Problem(L, pid, "easy", f), "learner", specs[lang])[0]
        todo = cheats()
        with ThreadPoolExecutor(6) as ex:
            bad += [f"cheat accepted: {k}" for k, st in ex.map(go, enumerate(todo.items())) if st == "PASS"]
    print("\n".join(bad) or f"OK: {n} honest files accepted, {len(todo)} cheats refused")
    sys.exit(bool(bad))


if __name__ == "__main__":
    main()
