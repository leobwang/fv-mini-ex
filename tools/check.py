#!/usr/bin/env python3
"""fv-mini-ex checker (stdlib only; runs on Linux and macOS).

Learner use:
  ./check                       check every problem in every language
  ./check dafny                 check every Dafny problem
  ./check lean E007 M012        check specific problems
  ./check -v verus E003         also print the verifier output
  ./check --scratch FILE        verify any .dfy/.rs file (e.g. a copy of problem.<ext> for a
                                checkpoint experiment) with the learner settings; no spec check

Author use:
  ./check --freeze [lang]       record spec hashes of the stubs in <lang>/specs.json
  ./check --stubs [lang] [ID]   stubs: header parses, spec frozen, well-formed, NOT already passing
  ./check --solutions [lang]    solutions: spec identical to stub, passes at the strict limit
  ./check --index               regenerate <lang>/INDEX.md from the problem headers

A problem folder <lang>/<tier>/[<topic>/]<ID>_<name>/ holds problem, solution and guide files
(.lean, .dfy or .rs) plus cheatsheet.md; ./check reads problem.<ext>, --solutions reads
solution.<ext>. Every problem in every language is a folder (easy flat, medium/hard in topic
folders); single-file problems and a <lang>/solutions/ tree are rejected.

A problem PASSES when the verifier accepts the file, nothing forbidden appears
in the code, and every BEGIN SPEC ... END SPEC region is byte-identical
(modulo trailing whitespace) to the frozen stub. Dafny and Verus also check that the
frozen text still counts (see "tampering"); tools/test_check.py tests that part.
"""
from __future__ import annotations

import argparse
import concurrent.futures as cf
import contextlib
import fcntl
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from dataclasses import dataclass, field
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
TIERS = ("easy", "medium", "hard")

# Resource limits. The learner limit is what ./check uses; reference solutions
# must pass at the strict limit (half), leaving headroom for solver variance
# across platforms. Both are deterministic counters, not wall-clock timeouts.
DAFNY_RLIMIT = {"learner": 10_000_000, "strict": 5_000_000}
VERUS_RLIMIT = {"learner": 10, "strict": 5}
LEAN_ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

HEADER_RE = re.compile(
    r"^\s*(?:/-!?|--|//|/\*!?)\s*([EMH]\d{2,3})\s*\|\s*(.+?)\s*\|\s*(.+?)\s*\|\s*(.*?)\s*(?:-/|\*/)?\s*$"
)
# A marker is a line holding only the marker in a line comment, so prose that
# mentions "BEGIN SPEC" (cards, hints) is not mistaken for one.
SPEC_BEGIN_RE = re.compile(r"^\s*(?:--|//)\s*BEGIN SPEC\s*$")
SPEC_END_RE = re.compile(r"^\s*(?:--|//)\s*END SPEC\s*$")


@dataclass
class Lang:
    name: str
    ext: str
    line_comment: str
    block_open: str
    block_close: str
    nested_blocks: bool
    forbidden: list[tuple[str, str]] = field(default_factory=list)  # (regex, reason)


LANGS = {
    "lean": Lang(
        "lean", ".lean", "--", "/-", "-/", True,
        [
            (r"\baxiom\b", "axiom declaration"),
            (r"\bnative_decide\b", "native_decide (trusts the compiler)"),
            (r"\bimplemented_by\b", "implemented_by"),
            (r"@\[\s*extern\b", "extern"),
            (r"\bunsafe\b", "unsafe"),
            (r"debug\.skipKernelTC", "skipKernelTC"),
        ],
    ),
    "dafny": Lang(
        "dafny", ".dfy", "//", "/*", "*/", True,
        [
            (r"\bassume\b", "assume"),
            (r"\bexpect\b", "expect (the verifier assumes it)"),
            (r"\{:\s*axiom\b", "{:axiom}"),
            (r"\{:\s*extern\b", "{:extern}"),
            (r"\{:\s*verify\s+false", "{:verify false}"),
            (r"\{:\s*(only|focus)\b", "{:only}/{:focus}"),
        ],
    ),
    "verus": Lang(
        "verus", ".rs", "//", "/*", "*/", True,
        [
            (r"\bassume\s*\(", "assume"),
            (r"\badmit\s*\(", "admit"),
            (r"verifier\s*::\s*external", "verifier::external*"),
            (r"verifier\s*\(\s*external", "verifier(external*)"),
            (r"assume_specification", "assume_specification"),
            (r"#\s*!?\[\s*cfg", "#[cfg]"),
            (r"exec_allows_no_decreases_clause", "exec_allows_no_decreases_clause"),
            (r"\bunsafe\b", "unsafe"),
        ],
    ),
}


# ---------------------------------------------------------------- toolchain


def tool(name: str) -> str:
    env = {"dafny": "FV_DAFNY", "verus": "FV_VERUS"}[name]
    if os.environ.get(env):
        return os.environ[env]
    p = ROOT / ".toolchain" / name / name
    if p.exists():
        return str(p)
    found = shutil.which(name)
    if found:
        return found
    sys.exit(f"error: {name} not found. Run tools/setup.sh, or set {env}=/path/to/{name}.")


def lake() -> str:
    found = shutil.which("lake") or str(Path.home() / ".elan" / "bin" / "lake")
    if not Path(found).exists():
        sys.exit("error: lake not found. Install elan: https://github.com/leanprover/elan")
    return found


def run(cmd: list[str], cwd: Path | None = None, timeout: int = 1800) -> tuple[int, str]:
    try:
        p = subprocess.run(cmd, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                           text=True, timeout=timeout)
        return p.returncode, p.stdout
    except subprocess.TimeoutExpired as e:
        return 124, (e.stdout or "") + f"\n[timed out after {timeout}s]"


# ---------------------------------------------------------------- source scanning


# Char literals: `'x'`, `'\''`, `'"'`, `'\n'`, `'\u{1F600}'`, `'\x41'`. A `'` right
# after an identifier character is a prime (`x'` in Dafny and Lean), never the start of a char.
CHAR_LIT_RE = re.compile(r"'(?:\\u\{[0-9a-fA-F]{1,6}\}|\\U\{[0-9a-fA-F]{1,6}\}|\\u[0-9a-fA-F]{4}"
                         r"|\\x[0-9a-fA-F]{2}|\\.|[^'\\\n])'")
PRIME_BEFORE = {"lean": r"[\w'!?.»]", "dafny": r"[\w'?]", "verus": r"\w"}
# Strings in which `\` is not an escape: Dafny `@"..."` (only `""` escapes a quote),
# Rust `r"..."` / `r#"..."#` / `br"..."`, Lean `r"..."` / `r#"..."#`.
RAW_STR_RE = {"verus": re.compile(r'b?r(#*)"'), "lean": re.compile(r'r(#*)"')}


def _literal_end(src: str, i: int, lang: Lang) -> tuple[int, str] | None:
    """If a char literal, verbatim string or raw string starts at i: (end index, text to emit)."""
    prev = src[i - 1] if i else " "
    if src[i] == "'" and not (lang.name == "verus" and src.startswith("b'", i - 1)) \
            and re.match(PRIME_BEFORE[lang.name], prev):
        return None
    if src[i] == "'":
        m = CHAR_LIT_RE.match(src, i)
        return (m.end(), m[0]) if m else None  # kept as written: one char opens nothing
    if re.match(r"\w", prev):
        return None
    if lang.name == "dafny" and src.startswith('@"', i):
        j = i + 2
        while j < len(src):
            if src.startswith('""', j):
                j += 2; continue
            if src[j] == '"':
                break
            j += 1
        return j + 1, '""' + "\n" * src.count("\n", i, j)
    rx = RAW_STR_RE.get(lang.name)
    m = rx.match(src, i) if rx else None
    if m:
        close = '"' + m[1]
        j = src.find(close, m.end())
        j = len(src) if j < 0 else j + len(close)
        return j, '""' + "\n" * src.count("\n", i, j)
    return None


def strip_comments(src: str, lang: Lang) -> str:
    """Blank out comments (keeping newlines, so line numbers survive) and string bodies. Char
    literals, verbatim and raw strings are each skipped whole, so the `"` in `'"'` or the `\\` in
    `@"\\"` cannot open or extend a string that hides the code after it."""
    out, i, n, depth = [], 0, len(src), 0
    lc, bo, bc = lang.line_comment, lang.block_open, lang.block_close
    while i < n:
        if depth:
            if src.startswith(bc, i):
                depth -= 1; i += len(bc); continue
            if lang.nested_blocks and src.startswith(bo, i):
                depth += 1; i += len(bo); continue
            out.append("\n" if src[i] == "\n" else " "); i += 1; continue
        if src[i] in "'@rb":
            lit = _literal_end(src, i, lang)
            if lit:
                out.append(lit[1]); i = lit[0]; continue
        if src.startswith(bo, i):
            depth = 1; i += len(bo); continue
        if src.startswith(lc, i):
            j = src.find("\n", i)
            i = n if j < 0 else j
            continue
        if src[i] == '"':
            j = i + 1
            while j < n and src[j] != '"':
                j += 2 if src[j] == "\\" else 1
            out.append('""'); out.extend("\n" for c in src[i:j] if c == "\n"); i = j + 1; continue
        out.append(src[i]); i += 1
    return "".join(out)


def spec_regions(src: str) -> list[tuple[int, str]]:
    """[(start line, normalized text)] for each BEGIN SPEC ... END SPEC region."""
    regions, cur, start = [], None, 0
    for ln, line in enumerate(src.splitlines(), 1):
        if SPEC_BEGIN_RE.match(line):
            if cur is not None:
                raise ValueError(f"line {ln}: nested BEGIN SPEC")
            cur, start = [], ln
        elif SPEC_END_RE.match(line):
            if cur is None:
                raise ValueError(f"line {ln}: END SPEC without BEGIN SPEC")
            regions.append((start, "\n".join(l.rstrip() for l in cur).strip("\n")))
            cur = None
        elif cur is not None:
            cur.append(line)
    if cur is not None:
        raise ValueError(f"line {start}: BEGIN SPEC without END SPEC")
    return regions


def sha(s: str) -> str:
    return hashlib.sha256(s.encode()).hexdigest()[:16]


def parse_header(src: str) -> dict | None:
    for line in src.splitlines():
        if line.strip():
            m = HEADER_RE.match(line)
            if not m:
                return None
            return {"id": m[1], "title": m[2], "time": m[3], "tags": m[4]}
    return None


# ---------------------------------------------------------------- problems


@dataclass
class Problem:
    lang: Lang
    pid: str
    tier: str
    path: Path
    topic: str = ""  # e.g. "06_probability" for lean/medium/06_probability/M041_x.lean

    @property
    def rel(self) -> str:
        return str(self.path.relative_to(ROOT))


PROBLEM_FILE = {False: "problem", True: "solution"}  # + the language's extension


def problems(lang: Lang, solutions: bool) -> list[Problem]:
    """A problem folder is <lang>/<tier>/[<topic>/]<ID>_<name>/ holding problem.<ext>, solution.<ext>,
    guide.<ext> and cheatsheet.md. Easy folders sit flat in <lang>/easy/; medium and hard folders sit
    in a topic folder. A single-file problem (<lang>/[solutions/]<tier>/**/<ID>_<name>.<ext>), a
    <lang>/solutions/ tree, or a four-digit ID is an error."""
    out = []
    fname = PROBLEM_FILE[solutions] + lang.ext
    if (ROOT / lang.name / "solutions").exists():
        sys.exit(f"error: {lang.name}/solutions/ exists; solutions live in problem folders (solution{lang.ext})")
    for tier in TIERS:
        d = ROOT / lang.name / tier
        if not d.is_dir():
            continue
        stray = [f for f in d.rglob(f"*{lang.ext}") if re.match(r"[EMH]\d+_", f.name)]
        if stray:
            sys.exit(f"error: {stray[0].relative_to(ROOT)} is a single-file problem; every problem is a folder "
                     f"<ID>_<name>/ with problem{lang.ext} and solution{lang.ext}")
        # Problem folders sit directly in the tier folder or one level down in a topic folder.
        for p in sorted(d.glob(f"*/{fname}")) + sorted(d.glob(f"*/*/{fname}")):
            if re.match(r"[EMH]\d{4,}_", p.parent.name):
                sys.exit(f"error: {p.parent.relative_to(ROOT)}: four-digit IDs are not supported")
            m = re.match(r"([EMH]\d{2,3})_", p.parent.name)
            if m:
                topic = p.parent.parent.name if p.parent.parent != d else ""
                out.append(Problem(lang, m[1], tier, p, topic))
    out.sort(key=lambda q: (TIERS.index(q.tier), id_key(q.pid)))
    seen: dict[str, Problem] = {}
    for q in out:
        if q.pid in seen:
            sys.exit(f"error: duplicate id {q.pid}: {seen[q.pid].rel} and {q.rel}")
        seen[q.pid] = q
    return out


def id_key(pid: str) -> tuple[str, int]:
    """`M41`, `m041` and `M041` all name the same problem."""
    return pid[0].upper(), int(pid[1:])


def load_specs(lang: Lang) -> dict:
    p = ROOT / lang.name / "specs.json"
    return json.loads(p.read_text()) if p.exists() else {}


def forbidden_hits(src: str, lang: Lang) -> list[str]:
    code = strip_comments(src, lang)
    hits = []
    for rx, why in lang.forbidden:
        for m in re.finditer(rx, code):
            ln = code.count("\n", 0, m.start()) + 1
            hits.append(f"line {ln}: {why}")
    return hits


BANNED_RE = re.compile(r"^\s*(?:--|//)?\s*BANNED:\s*(.+?)\s*$", re.M)


AXIOMS_RE = re.compile(r"^\s*(?:--|//)?\s*AXIOMS:\s*(.+?)\s*$", re.M)


def allowed_axioms(src: str) -> list[str] | None:
    """Lean: a card line `AXIOMS: propext, Quot.sound` narrows the allowed axioms."""
    m = AXIOMS_RE.search(src)
    return [a.strip() for a in m[1].split(",") if a.strip()] if m else None


def banned_names(src: str) -> list[str]:
    """Library names a problem forbids (declared on a `BANNED: a, b` line of the card)."""
    return [n.strip() for m in BANNED_RE.finditer(src) for n in m[1].split(",") if n.strip()]


def banned_hits(src: str, lang: Lang, banned: list[str]) -> list[str]:
    """Match on the last name component, so `open Nat` + `foo` is caught like `Nat.foo`.
    Spec regions are skipped: the frozen statement may itself use the banned name."""
    code = strip_comments(blank_spec_regions(src), lang)
    if lang.name == "lean":  # λ, Π, Σ are reserved in Lean, never part of an identifier
        code = re.sub(r"([λΠΣ])", r" \1 ", code)
    hits = []
    for name in banned:
        last = name.rsplit(".", 1)[-1] if re.search(r"\w\.\w", name) else name
        # Word boundaries only on word-character ends: `λ`, `▸`, `try?` must match in `λhp`, `h▸rfl`.
        left = r"(?<![\w'])" if re.match(r"\w", last) else ""
        right = r"(?![\w'])" if re.search(r"\w$", last) else ""
        for m in re.finditer(left + re.escape(last) + right, code):
            hits.append(f"line {code.count(chr(10), 0, m.start()) + 1}: banned for this problem: {name}")
    return hits


def blank_spec_regions(src: str) -> str:
    out, inside = [], False
    for line in src.split("\n"):
        if SPEC_BEGIN_RE.match(line):
            inside = True
        elif SPEC_END_RE.match(line):
            inside = False
        out.append("" if inside else line)
    return "\n".join(out)


def spec_problems(src: str, pid: str, frozen: dict) -> list[str]:
    if pid not in frozen:
        return [f"no frozen spec for {pid} (author: run ./check --freeze)"]
    try:
        regs = spec_regions(src)
    except ValueError as e:
        return [f"spec markers: {e}"]
    want = frozen[pid]["spec"]
    if len(regs) != len(want):
        return [f"expected {len(want)} BEGIN/END SPEC regions, found {len(regs)}"]
    return [f"spec region at line {ln} was modified" for (ln, txt), h in zip(regs, want) if sha(txt) != h]


# ---------------------------------------------------------------- tampering (Dafny, Verus)
#
# The spec hashes show that the frozen text is still in the file, not that it still counts: it could sit
# in a comment, a string, a macro that discards it or a trait (whose methods need no body), or the names
# it uses could be redefined. `env` in specs.json records, for the stub, what the frozen text sits in,
# the imports, and which names in it are declared outside it; a learner's file must keep those. (Lean
# needs none of this: its probes read the elaborated declarations back.)

CODE_CHAR_RE = re.compile(r"(?<![\w?'])" + CHAR_LIT_RE.pattern)
CONTAINER_RE = re.compile(r"(?:(?:pub(?:\s*\([^)]*\))?|abstract|replaceable|ghost|unsafe)\s+)*"
                          r"(impl|trait|mod|module|class|iterator|datatype|codatatype|newtype|type)\b")
CALLABLE_RE = re.compile(r"\b(fn|method|lemma|function|predicate|constructor)\b(?:\s*\{:[^}]*\})*\s*([\w'?]*)")
RUST_ITEM_RE = re.compile(r"\b(struct|enum|union|trait|type|mod|const|static|fn)\s+([A-Za-z_]\w*)")
RUST_MACROS = {
    "verus", "seq", "set", "map", "vec", "matches", "calc", "assert_by_contradiction", "assert_seqs_equal",
    "assert_sets_equal", "assert_maps_equal", "struct_with_invariants", "open_atomic_invariant",
    "open_local_invariant", "atomic_with_ghost"}
RUST_BEFORE_NOT = {  # words after which `!(` is a negation, not a macro call
    "if", "while", "in", "return", "match", "else", "requires", "ensures", "recommends", "invariant",
    "invariant_except_break", "invariant_ensures", "decreases", "returns", "implies", "and", "or", "by", "when"}
RUST_ATTRS = {"trigger", "auto", "all_triggers", "derive", "via_fn", "inline", "allow", "must_use"} | {
    f"verifier::{a}" for a in (
        "inline", "opaque", "type_invariant", "loop_isolation", "truncate", "spinoff_prover", "memoize",
        "rlimit", "nonlinear", "integer_ring", "ext_equal", "reject_recursive_types",
        "accept_recursive_types", "reject_recursive_types_in_ground_variants", "when_used_as_spec",
        "broadcast_forall", "all_triggers")}


LIBS = {"vstd", "std", "core", "alloc", "builtin", "builtin_macros", "verus_builtin", "verus"}


def code_only(src: str, lang: Lang) -> str:
    """The live code: no comments, strings or char literals, lines kept."""
    return CODE_CHAR_RE.sub("' '", strip_comments(src, lang))


def enclosing(code: str) -> list[list[str]]:
    """For each line, the headers of the containers (module, trait, impl, macro call, ...) and callables
    that enclose its start, outermost first. Other blocks (loops, ifs, proof blocks) are skipped."""
    lines, stack, head = [[]], [], ""
    for c in code:
        if c == "{":
            h = " ".join(re.sub(r"#!?\[[^\]]*\]|\{:[^}]*\}", " ", head).split())
            name = None
            if m := re.search(r"([\w:]+)\s*!$", h):
                name = m[1].split("::")[-1] + "!"
            elif CONTAINER_RE.match(h):
                name = h
            elif m := CALLABLE_RE.search(h):
                name = f"{m[1]} {m[2]}"
            stack.append(name); head = ""
        elif c == "}":
            if stack:
                stack.pop()
            head = ""
        elif c == ";":
            head = ""
        else:
            head += c
        if c == "\n":
            lines.append([h for h in stack if h])
    return lines


def rust_uses(code: str) -> dict[str, str]:
    """{name in scope: path} for every `use` (a glob is keyed by its whole path)."""
    out: dict[str, str] = {}

    def walk(prefix: str, t: str) -> None:
        t = t.strip()
        if m := re.match(r"(.*?)\{(.*)\}$", t, re.S):
            depth, item = 0, ""
            for c in m[2] + ",":
                if c == "," and depth == 0:
                    if item.strip():
                        walk(prefix + m[1], item)
                    item = ""
                else:
                    depth += (c == "{") - (c == "}"); item += c
            return
        path, _, alias = (prefix + t).partition(" as ")
        path = re.sub(r"\s", "", path)
        last = path.split("::")[-1]
        name = alias.strip() or (path.split("::")[-2] if last == "self" and "::" in path else last)
        out[path if last == "*" else name] = path

    for m in re.finditer(r"(?<!broadcast\s)\buse\s+([^;]+);", code):  # not Verus's `broadcast use`
        walk("", m[1])
    return out


def spec_env(src: str, lang: Lang) -> dict:
    """What a stub's frozen text depends on outside itself."""
    code = code_only(src, lang)
    around = enclosing(code)
    live = code.split("\n")
    env: dict = {"in": []}
    for start, text in spec_regions(src):
        # The first line of the region that holds code; the marker is line `start` (1-based).
        n = len(text.split("\n"))
        first = next((i for i in range(start, min(start + n + 2, len(live))) if live[i].strip()), start)
        env["in"].append(around[first])
    if lang.name == "verus":
        words = set(re.findall(r"[A-Za-z_]\w*", code_only("\n".join(t for _, t in spec_regions(src)), lang)))
        free = code_only(blank_spec_regions(src), lang)
        env["uses"] = rust_uses(code)
        env["names"] = sorted({f"{k} {n}" for k, n in RUST_ITEM_RE.findall(free) if n in words})
    return env


def tamper_hits(src: str, lang: Lang, entry: dict) -> list[str]:
    if lang.name == "lean" or not entry:
        return []
    try:
        regs = spec_regions(src)
    except ValueError:
        return []  # reported by spec_problems
    code = code_only(src, lang)
    live = code.split("\n")
    hits = []
    for start, text in regs:
        want = code_only(text, lang).split("\n")
        got = live[start:start + len(text.split("\n")) + 2]
        if [w.split() for w in want if w.strip()] and not any(l.strip() for l in got):
            hits.append(f"line {start}: the frozen spec is inside a comment or a string")
    if lang.name == "dafny":
        hits += [f"line {code.count(chr(10), 0, m.start()) + 1}: include (included files are not verified)"
                 for m in re.finditer(r"^\s*include\b", code, re.M)]
    if "env" not in entry:
        return hits + ["no frozen env (author: run ./check --freeze)"]
    env, want = spec_env(src, lang), entry["env"]
    if len(env["in"]) == len(want["in"]):
        for (start, _), a, b in zip(regs, env["in"], want["in"]):
            if a != b:
                hits.append(f"line {start}: the frozen spec was moved: it sits in {a or 'the top level'}, "
                            f"not {b or 'the top level'}")
    if lang.name != "verus":
        return hits
    at = lambda m: f"line {code.count(chr(10), 0, m.start()) + 1}"
    for m in re.finditer(r"\b(\w+)\s*!\s*(?=[\[({])", code):
        if m[1] not in RUST_MACROS and m[1] not in RUST_BEFORE_NOT:
            hits.append(f"{at(m)}: macro {m[1]}! is not on the checker's list")
    for m in re.finditer(r"\bmacro_rules\b|\bmacro\s+\w+|\bextern\s+crate\b", code):
        hits.append(f"{at(m)}: {' '.join(m[0].split())}")
    for m in re.finditer(r"#\s*!?\s*\[\s*([\w:]+)", code):
        if m[1] not in RUST_ATTRS and m[1] != "verifier":
            hits.append(f"{at(m)}: attribute #[{m[1]}] is not on the checker's list")
    outside = re.sub(r"\buse\s+[^;]+;|;", " ", outside_verus(code))
    if len(re.findall(r"\bverus\s*!", code)) != 1 or outside.strip():
        hits.append("only `use` lines and one verus! { } block may stand at the top level")
    for n, path in want["uses"].items():
        if env["uses"].get(n, path) != path:  # leaving out an import the solution does not need is fine
            hits.append(f"the import {path} was changed to {env['uses'][n]}")
    words = set(re.findall(r"[A-Za-z_]\w*", code_only("\n".join(t for _, t in regs), lang)))
    for n, path in env["uses"].items():
        if n not in want["uses"] and n in words:
            hits.append(f"the import {path} changes the name `{n}` in the frozen spec")
    for x in env["names"]:
        if x not in want["names"]:
            hits.append(f"`{x}` redefines a name the frozen spec uses: rename it")
    if LIBS & set(env["uses"]) or re.search(rf"\b(mod|struct|enum|union|trait|type)\s+({'|'.join(LIBS)})\b", code):
        hits.append("nothing may be named like a library (vstd, std, ...)")
    return hits


def outside_verus(code: str) -> str:
    m = re.search(r"\bverus\s*!\s*\{", code)
    if not m:
        return code
    i, depth = m.end(), 1
    while depth and i < len(code):
        depth += (code[i] == "{") - (code[i] == "}"); i += 1
    return code[:m.start()] + code[i:]


# ---------------------------------------------------------------- verifiers


LEAN_DECL_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|partial|unsafe)\s+)*"
    r"(class\s+inductive|theorem|lemma|def|abbrev|instance|inductive|structure|class)\s+([^\s:({\[]+)"
)
LEAN_PROOF_KINDS = ("theorem", "lemma", "def", "abbrev", "instance")  # gated by #print axioms
LEAN_VALUE_KINDS = ("def", "abbrev", "instance")  # value frozen when the stub gives it


def lean_decls(src: str) -> list[tuple[str, str]]:
    """(fully qualified name, kind) of each named declaration inside spec regions."""
    decls, stack, in_spec = [], [], False
    for line in src.splitlines():
        if SPEC_BEGIN_RE.match(line):
            in_spec = True; continue
        if SPEC_END_RE.match(line):
            in_spec = False; continue
        s = line.strip()
        if m := re.match(r"namespace\s+(\S+)", s):
            stack.append(m[1])
        elif re.match(r"section\b", s):
            stack.append(None)
        elif re.match(r"end\b", s) and stack and not in_spec:
            stack.pop()
        elif in_spec and (m := LEAN_DECL_RE.match(line)):
            prefix = ".".join(x for x in stack if x)
            kind = "inductive" if m[1].startswith("class") and "inductive" in m[1] else m[1]
            decls.append((f"{prefix}.{m[2]}" if prefix else m[2], kind))
    return decls


def lean_ident(name: str) -> str:
    return ".".join(f"\u00ab{c}\u00bb" for c in name.split("."))


@dataclass
class LeanRun:
    ok: bool                       # compiled without errors
    out: str
    axioms: dict[str, set[str]]    # name -> axioms used (proof kinds only)
    types: dict[str, str]          # name -> hash of its pp.all elaborated type
    values: dict[str, str]         # name -> hash of its pp.all value (requested names only)


def lean_run(p: Problem, value_names: list[str] | None = None) -> LeanRun:
    """Compile the file with probes appended: #print axioms per spec declaration, and the
    fully explicit (pp.all) type of each, plus the value of the given definitions. Hashing the
    elaborated form catches context tricks (variable, open, instances, notation, macros) that
    change what a frozen statement means without changing its text."""
    src = p.path.read_text()
    decls = lean_decls(src)
    if value_names is None:
        value_names = [n for n, k in decls if k in LEAN_VALUE_KINDS]
    probe = ["", ""]
    probe += [f"#print axioms {lean_ident(n)}" for n, k in decls if k in LEAN_PROOF_KINDS]
    for n, _ in decls:
        probe += [f'#eval "FVSEC type {n}"', "set_option pp.all true in", f"#check @{lean_ident(n)}"]
    for n in value_names:
        probe += [f'#eval "FVSEC value {n}"', "set_option pp.all true in", f"#print {lean_ident(n)}"]
    probe += ['#eval "FVSEC end"', ""]
    tmpdir = ROOT / "lean" / ".lake" / "fvcheck"
    tmpdir.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile("w", suffix=".lean", dir=tmpdir, delete=False) as f:
        f.write(src + "\n".join(probe))
        tmp = f.name
    try:
        code, out = run([lake(), "env", "lean", tmp], cwd=ROOT / "lean")
    finally:
        os.unlink(tmp)
    out = out.replace(tmp, p.rel)
    ok = code == 0 and not re.search(r"(^|\n)\S*:\d+:\d+: error", out)
    axioms: dict[str, set[str]] = {}
    for m in re.finditer(r"'(\S+)' depends on axioms: \[(.*?)\]", out, re.S):
        axioms[m[1]] = {a.strip() for a in m[2].split(",") if a.strip()}
    for m in re.finditer(r"'(\S+)' does not depend on any axioms", out):
        axioms[m[1]] = set()
    types: dict[str, str] = {}
    values: dict[str, str] = {}
    parts = re.split(r'^"FVSEC (type|value|end) ?(.*)"$', out, flags=re.M)
    # parts = [prefix, kind, name, body, kind, name, body, ...]
    for i in range(1, len(parts) - 2, 3):
        kind, name, body = parts[i], parts[i + 1], parts[i + 2]
        if kind == "end":
            continue
        text = "\n".join(l.rstrip() for l in body.strip().splitlines())
        (types if kind == "type" else values)[name] = sha(text)
    printed = "\n".join(l for l in out.splitlines() if not l.startswith('"FVSEC'))
    return LeanRun(ok, printed, axioms, types, values)


def verify_lean(p: Problem, mode: str, entry: dict | None = None) -> tuple[str, str]:
    r = lean_run(p, value_names=list((entry or {}).get("elab", {}).get("values", {})))
    out = r.out
    if not r.ok:
        return "FAIL", out
    names = [n for n, k in lean_decls(p.path.read_text()) if k in LEAN_PROOF_KINDS]
    missing = [n for n in names if n not in r.axioms]
    if missing:
        return "FAIL", out + f"\n[checker] could not read axioms for: {missing}"
    elab = (entry or {}).get("elab")
    if elab:
        changed = [n for n, h in elab["types"].items() if r.types.get(n) != h]
        changed += [n for n, h in elab["values"].items() if r.values.get(n) != h]
        if changed:
            return "FAIL", out + (f"\n[checker] the elaborated meaning of frozen declarations changed: {changed}"
                                  " (did code outside the spec add a variable, open, instance or notation?)")
    allowed = set((entry or {}).get("axioms") or LEAN_ALLOWED_AXIOMS)
    holes = [n for n, ax in r.axioms.items() if "sorryAx" in ax]
    bad = {n: ax - allowed - {"sorryAx"} for n, ax in r.axioms.items()}
    bad = {n: ax for n, ax in bad.items() if ax}
    if bad:
        return "FAIL", out + f"\n[checker] axioms not allowed here (allowed: {sorted(allowed)}): {bad}"
    if holes:
        done = len(names) - len(holes)
        return "TODO", out + f"\n[checker] {done}/{len(names)} spec declarations sorry-free; still open: {holes}"
    return "PASS", out


def verify_dafny(p: Problem, mode: str, entry: dict | None = None) -> tuple[str, str]:
    cmd = [tool("dafny"), "verify", "--resource-limit", str(DAFNY_RLIMIT[mode]), "--cores", "2", p.rel]
    code, out = run(cmd, cwd=ROOT)
    if code == 0:
        return "PASS", out
    if "verified" in out and "error" in out and "resolution/type errors" not in out:
        return "TODO", out
    return "FAIL", out


def verify_verus(p: Problem, mode: str, entry: dict | None = None) -> tuple[str, str]:
    cmd = [tool("verus"), "--crate-type=lib", "--no-cheating", "--rlimit", str(VERUS_RLIMIT[mode]),
           "--num-threads", "2", p.rel]
    if mode == "learner":
        cmd.insert(-1, "--expand-errors")  # a failed spec fn is shown as a ✔/✘ tree of its parts
    code, out = run(cmd, cwd=ROOT)
    m = re.search(r"verification results::\s*(\d+) verified,\s*(\d+) errors", out)
    if code == 0 and m and int(m[1]) > 0 and int(m[2]) == 0:
        return "PASS", out
    if m:
        return "TODO", out
    return "FAIL", out


VERIFY = {"lean": verify_lean, "dafny": verify_dafny, "verus": verify_verus}


def wellformed(p: Problem) -> tuple[bool, str]:
    """Stub must type-check (holes allowed)."""
    if p.lang.name == "lean":
        r = lean_run(p)
        return r.ok, r.out
    if p.lang.name == "dafny":
        code, out = run([tool("dafny"), "resolve", p.rel], cwd=ROOT)
        return code == 0, out
    code, out = run([tool("verus"), "--crate-type=lib", "--no-verify", p.rel], cwd=ROOT)
    return code == 0, out


# ---------------------------------------------------------------- commands


def check_one(p: Problem, mode: str, frozen: dict) -> tuple[str, list[str], str]:
    src = p.path.read_text()
    issues = [f"forbidden: {h}" for h in forbidden_hits(src, p.lang)]
    issues += spec_problems(src, p.pid, frozen)
    issues += tamper_hits(src, p.lang, frozen.get(p.pid, {}))
    issues += banned_hits(src, p.lang, frozen.get(p.pid, {}).get("banned", []))
    status, out = VERIFY[p.lang.name](p, mode, frozen.get(p.pid))
    if issues:
        status = "FAIL"
    return status, issues, out


def check_stub(p: Problem, frozen: dict) -> tuple[str, list[str], str]:
    src = p.path.read_text()
    issues = []
    h = parse_header(src)
    if not h:
        issues.append("first line is not a valid header `ID | title | time | tags`")
    elif h["id"] != p.pid:
        issues.append(f"header id {h['id']} != filename id {p.pid}")
    issues += spec_problems(src, p.pid, frozen)
    issues += tamper_hits(src, p.lang, frozen.get(p.pid, {}))
    if "HINTS" not in src:
        issues.append("no HINTS section")
    ok, out = wellformed(p)
    if not ok:
        issues.append("stub does not type-check")
    else:
        st, out2 = VERIFY[p.lang.name](p, "learner", frozen.get(p.pid))
        if st == "PASS":
            issues.append("stub already passes (nothing to do)")
        out += "\n" + out2
    return ("PASS" if not issues else "FAIL"), issues, out


@contextlib.contextmanager
def specs_lock(lang: Lang):
    """Serialize read-modify-write of specs.json across concurrent ./check runs."""
    with open(ROOT / lang.name / ".specs.lock", "w") as f:
        fcntl.flock(f, fcntl.LOCK_EX)
        try:
            yield
        finally:
            fcntl.flock(f, fcntl.LOCK_UN)


def freeze(langs: list[Lang], ids: set[tuple[str, int]], jobs: int) -> None:
    """Freeze every stub, or with ids only those (merging into the existing specs.json)."""
    for lang in langs:
        with specs_lock(lang):
            freeze_lang(lang, ids, jobs)


def freeze_entry(p: Problem) -> dict:
    src = p.path.read_text()
    try:
        regs = spec_regions(src)
    except ValueError as e:
        sys.exit(f"error: {p.rel}: {e}")
    if not regs:
        print(f"warning: {p.rel} has no spec regions")
    entry = {"spec": [sha(t) for _, t in regs], "banned": banned_names(src)}
    if p.lang.name != "lean":
        entry["env"] = spec_env(src, p.lang)
    if p.lang.name == "lean":
        decls = lean_decls(src)
        entry["axioms"] = allowed_axioms(src)
        r = lean_run(p)
        if not r.ok:
            sys.exit(f"error: {p.rel} does not compile; cannot freeze it\n{tail(r.out)}")
        missing = [n for n, _ in decls if n not in r.types]
        if missing:
            sys.exit(f"error: {p.rel}: could not read the elaborated type of {missing}")
        given = [n for n, k in decls if k in LEAN_VALUE_KINDS and "sorryAx" not in r.axioms.get(n, {"sorryAx"})]
        entry["elab"] = {"types": r.types, "values": {n: r.values[n] for n in given if n in r.values}}
    return entry


def freeze_lang(lang: Lang, ids: set[tuple[str, int]], jobs: int) -> None:
    specs = load_specs(lang) if ids else {}
    todo = [p for p in problems(lang, solutions=False) if not ids or id_key(p.pid) in ids]
    with cf.ThreadPoolExecutor(max_workers=max(1, jobs)) as ex:
        for p, entry in zip(todo, ex.map(freeze_entry, todo)):
            specs[p.pid] = entry
    out = ROOT / lang.name / "specs.json"
    tmp = out.with_suffix(".json.tmp")
    tmp.write_text(json.dumps(specs, indent=1, sort_keys=True) + "\n")
    tmp.replace(out)
    print(f"froze {len(todo)} specs ({len(specs)} total) -> {out.relative_to(ROOT)}")


def index(langs: list[Lang]) -> None:
    for lang in langs:
        groups: dict[tuple[str, str], list[str]] = {}
        for p in problems(lang, solutions=False):
            h = parse_header(p.path.read_text()) or {"title": "?", "time": "?", "tags": "?"}
            link = p.path.relative_to(ROOT / lang.name)
            groups.setdefault((p.tier, p.topic), []).append(f"| {p.pid} | [{h['title']}]({link}) | {h['time']} | {h['tags']} |")
        md = [f"# {lang.name.capitalize()} problems", "",
              "Generated by `./check --index`. `[Rnn]` marks a problem that also appears in the other languages.", ""]
        for t in TIERS:
            topics = [(k, v) for k, v in groups.items() if k[0] == t]
            md += [f"## {t.capitalize()} ({sum(len(v) for _, v in topics)})", ""]
            for (_, topic), rows in topics:
                if topic:
                    name = topic.split('_', 1)[-1].replace('_', ' ')
                    md += [f"### {name[:1].upper() + name[1:]} ({len(rows)})", ""]
                md += ["| ID | Problem | Time | Tags |", "|---|---|---|---|", *rows, ""]
        (ROOT / lang.name / "INDEX.md").write_text("\n".join(md))
        print(f"wrote {lang.name}/INDEX.md")


_TTY = sys.stdout.isatty()
ICON = {k: (f"\033[{c}m{k}\033[0m" if _TTY else k) for k, c in (("PASS", 32), ("TODO", 33), ("FAIL", 31))}


_DIAG_HEAD = re.compile(r"^(error|warning|note)\b|^verification results::")


def _drop_trigger_notes(lines: list[str]) -> tuple[list[str], int]:
    """Drop Verus 'note: … trigger …' blocks (header at column 0 plus its indented body) so that
    trigger-selection notes cannot push the real errors out of the short tail."""
    kept, hidden, skipping = [], 0, False
    for l in lines:
        if _DIAG_HEAD.match(l):
            skipping = l.startswith("note") and "trigger" in l
            hidden += skipping
        if not skipping:
            kept.append(l)
    return kept, hidden


def tail(out: str, n: int = 25) -> str:
    lines = [l for l in out.strip().splitlines() if l.strip()]
    hidden = 0
    if n < 1000:  # the short tail only; -v shows everything
        lines, hidden = _drop_trigger_notes(lines)
    shown = [("    " + l) for l in lines[-n:]]
    if n < 1000 and len(lines) > n:
        # error headers cut off by the window (long ✔/✘ trees): list each with its location first
        cut = []
        for k, l in enumerate(lines[:-n]):
            if l.startswith("error") and "aborting due to" not in l:
                loc = lines[k + 1].strip() if k + 1 < len(lines) and lines[k + 1].strip().startswith("-->") else ""
                cut.append(f"    {l}  {loc}".rstrip())
        if cut:
            shown = ["    (errors above the tail; ./check -v shows everything)", *cut, "    …", *shown]
    if hidden:
        shown.append(f"    ({hidden} trigger-selection note(s) hidden; ./check -v shows them)")
    return "\n".join(shown)


def scratch(f: Path, verbose: bool) -> None:
    """Verify a file outside the problem folders with the learner's settings (same flags and limits
    as `./check <lang> ID`): for checkpoint experiments on a copy. No spec or BANNED check."""
    if not f.is_file():
        sys.exit(f"error: {f} is not a file")
    f = f.resolve()
    if f.suffix == ".dfy":
        cmd = [tool("dafny"), "verify", "--resource-limit", str(DAFNY_RLIMIT["learner"]), "--cores", "2", str(f)]
    elif f.suffix == ".rs":
        cmd = [tool("verus"), "--crate-type=lib", "--no-cheating", "--rlimit", str(VERUS_RLIMIT["learner"]),
               "--num-threads", "2", "--expand-errors", str(f)]
    else:
        sys.exit("error: --scratch takes a .dfy or .rs file (Lean experiments: use the infoview)")
    code, out = run(cmd, cwd=ROOT)
    status = "PASS" if code == 0 else ("TODO" if re.search(r"\berrors?\b", out) else "FAIL")
    print(f"{ICON[status]}  {f}  (scratch: verifier only, no spec check)")
    print(tail(out, 1000 if verbose else 25))
    sys.exit(0 if status == "PASS" else 1)


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("targets", nargs="*", help="[lang] [ID ...]")
    g = ap.add_mutually_exclusive_group()
    g.add_argument("--solutions", action="store_true")
    g.add_argument("--stubs", action="store_true")
    g.add_argument("--freeze", action="store_true")
    g.add_argument("--index", action="store_true")
    g.add_argument("--scratch", metavar="FILE", help="verify one .dfy/.rs file as the learner would")
    ap.add_argument("-j", "--jobs", type=int, default=4)
    ap.add_argument("-v", "--verbose", action="store_true")
    a = ap.parse_args()
    if a.scratch:
        return scratch(Path(a.scratch), a.verbose)

    targets = list(a.targets)
    langs = list(LANGS.values())
    if targets and targets[0] in LANGS:
        langs = [LANGS[targets.pop(0)]]
    try:
        ids = {id_key(t) for t in targets}
    except ValueError:
        sys.exit(f"error: bad problem id in {targets}")

    if a.freeze:
        return freeze(langs, ids, a.jobs)
    if a.index:
        return index(langs)

    jobs = []
    for lang in langs:
        frozen = load_specs(lang)
        for p in problems(lang, solutions=a.solutions):
            if not ids or id_key(p.pid) in ids:
                jobs.append((p, frozen))
    if not jobs:
        sys.exit("no matching problems")

    def work(job):
        p, frozen = job
        if a.stubs:
            return p, check_stub(p, frozen)
        return p, check_one(p, "strict" if a.solutions else "learner", frozen)

    tally: dict[tuple[str, str], dict[str, int]] = {}
    failed = 0
    with cf.ThreadPoolExecutor(max_workers=max(1, a.jobs)) as ex:
        for p, (status, issues, out) in ex.map(work, jobs):
            t = tally.setdefault((p.lang.name, p.tier), {"PASS": 0, "TODO": 0, "FAIL": 0})
            t[status] += 1
            failed += status != "PASS"
            print(f"{ICON[status]}  {p.rel}")
            for i in issues:
                print(f"    ! {i}")
            if a.verbose or (status != "PASS" and len(jobs) <= 3):
                print(tail(out, 1000 if a.verbose else 25))
    if len(jobs) > 1:
        print("\nsummary")
        for (lang, tier), t in tally.items():
            print(f"  {lang:6} {tier:7} pass {t['PASS']:3}  todo {t['TODO']:3}  fail {t['FAIL']:3}")
    sys.exit(1 if failed else 0)


if __name__ == "__main__":
    main()
