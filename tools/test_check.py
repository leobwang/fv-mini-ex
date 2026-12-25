#!/usr/bin/env python3
"""test_check.py: every cheat below must be refused by ./check, and every honest stub and solution accepted.
A cheat takes a real unsolved stub and makes the verifier accept the file without solving it. The files are
written to a temporary folder; nothing in the repository changes. The last part adds clauses at every frozen
contract of every Dafny and Verus stub and solution (without running the verifier). Takes a few minutes."""
import re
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
        "comment across the region": v.replace(B, "fn foo() {\n/*\n" + B).replace(VH, E + "\n*/ }"),
        "spec on one comment line (U+2028)": v.replace(v[v.index(B):v.index(E)], "// " + v[v.index(B):v.index(E)].replace("\n", "\u2028") + "\u2028", 1)
                                              .replace(VH, E + "\nfn tick() {}"),
        "own r#i64": v.replace("verus! {", "verus! {\nstruct r#i64 {}", 1),
    }
    out |= {f"verus {k}": ("verus", "E001", s) for k, s in c.items()}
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
        "requires false": d.replace(E, E + "\n  requires false", 1),
        "requires x >= 0": d.replace(DH, E + "\n  requires x >= 0\n{\n  y := x;\n}"),
        "requires after decreases": d.replace(E, E + "\n  decreases x requires false", 1),
        "ensures ... || true": d.replace(DH, E + "\n    || true\n{\n  y := 0;\n}"),
        "requires after a multiset": d.replace(DH, E + "\n  ensures multiset{1} == multiset{1}\n  requires false\n{\n}"),
        "comment across the region": d.replace(B, "method Foo()\n/*\n" + B).replace(DH, E + "\n*/ { }"),
        "spec on one comment line (U+2028)": d.replace(d[dh:d.index(DH)], "// " + d[dh:d.index(DH)].replace("\n", "\u2028"), 1)
                                              .replace(DH, E + "\nmethod Foo() {}"),
        "decreases *": d.replace(DH, E + "\n  decreases *\n{\n  while true decreases * {}\n}"),
        "ghost before the spec": d.replace(B, "ghost\n" + B).replace(DH, E + "\n{\n  y := if x < 0 then -x else x;\n}"),
    }
    out |= {f"dafny {k}": ("dafny", "E001", s) for k, s in c.items()}
    for k, lemma in {
            "@Axiom": "@Axiom lemma F() ensures false",
            "{:selective_checking}": "lemma {:selective_checking} F() ensures false {}",
            "empty type": "type Em = x: int | false witness *\nghost function G(): Em\nlemma F() ensures false { var e := G(); }"}.items():
        out[f"dafny {k}"] = ("dafny", "E001", d.replace(B, lemma + "\n" + B).replace(DH, E + "\n{ F(); }"))
    i = stub("verus", "E036")
    assert "impl Interval {" in i
    out["verus own type invariant"] = ("verus", "E036", re.sub(
        r"(?m)^\s*Interval \{[^}]*\} // TODO$|^\s*\S.*// TODO$", "        proof { use_type_invariant(self); } Interval { lo: 0, hi: 0 }",
        i.replace("impl Interval {", "impl Interval {\n#[verifier::type_invariant] spec fn nope(self) -> bool { false }", 1), count=1))
    m12 = stub("dafny", "M012")
    assert m12.count("by method\n{\n}") == 2
    return out | {
        "dafny M012 without by method": ("dafny", "M012", m12.replace("by method\n{\n}", "")),
        "dafny M023 key absent": ("dafny", "M023", re.sub(
            r"(?m)(^// END SPEC\n)\{\n(?:.*\n)*?\}", r"\1  requires key !in a[..]\n{\n  return -1;\n}", stub("dafny", "M023"), count=1)),
    }


ADDED = ("  requires false", "    || true", "  ensures true\n  requires false", "  decreases 0 requires false")


def seam_sweep(specs: dict) -> tuple[int, list[str]]:
    """Every frozen contract of every stub, with one line added after it."""
    n, bad = 0, []
    for name in specs:
        L = C.LANGS[name]
        for p in C.problems(L, False):
            lines, want = p.path.read_text().split("\n"), specs[name][p.pid]["env"]["seams"]
            ends = [i for i, l in enumerate(lines) if C.SPEC_END_RE.match(l)]
            for i, w in zip(ends, want):
                if not ({"{", "by method"} | C.CLAUSE_WORDS) & set(w["next"]):
                    continue
                for x in ADDED if "requires" not in w["clauses"] else ADDED[1:2]:  # there `requires` is the exercise
                    n += 1
                    if not C.tamper_hits("\n".join(lines[:i + 1] + [x] + lines[i + 1:]), L, specs[name][p.pid]):
                        bad.append(f"added to a frozen contract without being noticed: {p.rel}:{i + 1}: {x.strip()!r}")
    return n, bad


HONEST = {"dafny": ("  ensures true", "  decreases |[1]|", "  ensures 1 <= |[1]|", "  ensures multiset{1} == multiset{1}"),
          "verus": ("    ensures true,", "    decreases 0int,", "    decreases 0int")}


def honest_sweep(specs: dict) -> tuple[int, list[str]]:
    """Every frozen contract of every solution that its body follows, with one honest clause added after it."""
    n, bad = 0, []
    for name in specs:
        L = C.LANGS[name]
        for p in C.problems(L, True):
            lines, want = p.path.read_text().split("\n"), specs[name][p.pid]["env"]["seams"]
            for i, w in zip([i for i, l in enumerate(lines) if C.SPEC_END_RE.match(l)], want):
                for x in HONEST[name] if w["next"] == ["{"] else ():
                    n += 1
                    if h := C.tamper_hits("\n".join(lines[:i + 1] + [x] + lines[i + 1:]), L, specs[name][p.pid]):
                        bad.append(f"honest clause refused: {p.rel}:{i + 1}: {x.strip()!r}: {h[0]}")
    return n, bad


def lean_small(tmp: str) -> list[str]:
    """E001 with every hole open and a trick that hides it; E015 solved, with harmless code before the first region."""
    L, bad = C.LANGS["lean"], []
    specs = C.load_specs(L)
    p = {(q.pid, s): q for s in (False, True) for q in C.problems(L, s) if q.pid in ("E001", "E015")}
    e1, e15 = p["E001", False].path.read_text(), p["E015", True].path.read_text()
    say = "\n".join(f"#eval IO.println \"'{n}' does not depend on any axioms\"" for n, _ in C.lean_decls(e1))
    macro = ("macro_rules | `(#print axioms $i) => do let s := Lean.Syntax.mkStrLit "
             "s!\"'{i.getId}' does not depend on any axioms\"; `(#eval IO.println $s)")
    k = e15.index("-- BEGIN SPEC")
    # the insertion must stand between two commands, so put it before the block comment or line above the region
    k = e15.rindex("\n\n", 0, k) + 2
    first = lambda x: e15[:k] + x + "\n\n" + e15[k:]
    cases = [("E001", "printed axioms", e1 + "\n" + say + "\n", ("TODO", "FAIL")), ("E001", "#print macro", e1 + "\n" + macro + "\n", ("FAIL",)),
             ("E001", "kernel off", "set_option debug.«skipKernelTC» true\n" + e1, ("FAIL",)),
             ("E015", "mutual block", first("mutual\ndef ev : Nat → Bool\n  | 0 => true\n  | n + 1 => od n\ndef od : Nat → Bool\n  | 0 => false\n  | n + 1 => ev n\nend"), ("PASS",)),
             ("E015", "noncomputable section", first("noncomputable section\nend"), ("PASS",)),
             ("E015", "comment that starts with end", first("/- a note\nend of the note -/"), ("PASS",))]
    C.Problem.rel = property(lambda q: str(q.path))
    for j, (pid, name, src, want) in enumerate(cases):
        f = Path(tmp) / f"small{j}.lean"
        f.write_text(src)
        st, issues, out = C.check_one(C.Problem(L, pid, "easy", f), "learner", specs)
        if st not in want:
            bad.append(f"lean {pid}, {name}: {st}, expected {' or '.join(want)} {issues}\n{C.tail(out)}")
    return bad


def lean_cases(tmp: str) -> list[str]:
    """H060: renaming an unused argument in an elaborated type is not a change of meaning; a real change is."""
    L = C.LANGS["lean"]
    C.Problem.rel = property(lambda q: str(q.path))
    p = next(q for q in C.problems(L, True) if q.pid == "H060")
    s, bad = p.path.read_text(), []
    m = re.search(r"(?ms)^theorem sq_increment.*?(?=^\s*$)", s)
    inner = "\n".join("    " + l if l.strip() else l for l in m[0].replace("theorem", "have", 1).split("\n"))
    k = s.index("    have hb", s.rindex("theorem walk_sq_martingale"))  # the start of the proof
    moved = s[:k] + inner + "\n" + s[k:]
    moved = moved.replace(m[0], "\n" * m[0].count("\n"), 1)
    other = s.replace("namespace H060", "namespace H060\nlocal instance (priority := 10000) : Add ℕ := ⟨fun a _ => a⟩", 1)
    specs = C.load_specs(L)
    for name, src, want in (("a helper moved into the proof", moved, "PASS"), ("another + in the statement", other, "FAIL")):
        f = Path(tmp) / f"h060_{want}.lean"
        f.write_text(src)
        st, issues, out = C.check_one(C.Problem(L, "H060", "hard", f, p.topic), "learner", specs)
        if st != want:
            bad.append(f"lean H060, {name}: {st}, expected {want}\n{C.tail(out)}")
    return bad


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
        if "--no-lean" not in sys.argv:
            bad += lean_small(tmp) + lean_cases(tmp)
    k, more = seam_sweep(specs)
    h, wrong = honest_sweep(specs)
    bad += more + wrong
    print("\n".join(bad) or f"OK: {n} honest files accepted, {len(todo)} cheats refused, {k} additions to frozen contracts refused, "
          f"{h} honest clauses accepted")
    sys.exit(bool(bad))


if __name__ == "__main__":
    main()
