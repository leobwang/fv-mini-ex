#!/usr/bin/env python3
"""fv-mini-ex checker (stdlib only; runs on Linux and macOS).

Learner use:
  ./check                       check every problem in every language
  ./check dafny                 check every Dafny problem
  ./check lean E007 M012        check specific problems
  ./check -v verus E003         also print the verifier output
  ./check --hint 1 verus E003   print only the first hint (2 and 3: the next ones)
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
frozen text still counts and that nothing is added to a frozen contract (see "tampering");
tools/test_check.py tests that part.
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
import secrets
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


# Attributes that cannot make a false claim pass. All others are refused: axiom, extern, verify, only,
# selective_checking, autoReq, ...
DAFNY_ATTRS = ("autocontracts|compile|contradiction|error|fuel|induction|inductionTrigger|isolate|isolate_assertions|"
               "nativeType|nowarn|opaque|print|resource_limit|rlimit|split_here|subsumption|tailrecursion|test|timeLimit|"
               "timeLimitMultiplier|trigger|vcs_split_on_every_assert")
DAFNY_AT_ATTRS = ("AutoContracts|Compile|Contradiction|Fuel|Induction|InductionTrigger|IsolateAssertions|Print|"
                  "ResourceLimit|TailRecursion|Test|TimeLimit|TimeLimitMultiplier|Trigger")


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
            (r"skipKernelTC|addDeclWithoutChecking", "a declaration that the kernel does not check"),
            (r"`\(\s*(?:command\s*\|)?\s*#|printAxioms|\bcommand_elab\b|@\[[^\]]*\bmacro\b", "a macro on a # command (the checker's probes)"),
        ],
    ),
    "dafny": Lang(
        "dafny", ".dfy", "//", "/*", "*/", True,
        [
            (r"\bassume\b", "assume"),
            (r"\bexpect\b", "expect (the verifier assumes it)"),
            (rf"\{{:\s*(?!(?:{DAFNY_ATTRS})\b)[^}}\s]*", "attribute not on the checker's list"),
            (rf"(?<![\w'?])@\s*(?!(?:{DAFNY_AT_ATTRS})\b)[A-Z]\w*", "attribute not on the checker's list"),
            (r"\bdecreases\s*\*", "decreases * (a method that never ends proves any postcondition)"),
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
        got = e.stdout or ""
        if isinstance(got, bytes):  # subprocess hands back undecoded bytes on a timeout
            got = got.decode(errors="replace")
        return 124, got + f"\n[timed out after {timeout}s]"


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
    for ln, line in enumerate(src.split("\n"), 1):  # splitlines() would also cut at U+2028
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
            hits.append(f"line {ln}: {why}" + (f": {m[0].strip()}" if "checker's list" in why else ""))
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
    """The live code: no comments, strings or char literals, lines kept. In Rust `r#name` is `name`."""
    code = CODE_CHAR_RE.sub("' '", strip_comments(src, lang))
    return re.sub(r"\br#(?=[A-Za-z_])", "", code) if lang.name == "verus" else code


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


# A frozen contract ends at END SPEC, but the verifier reads on: `requires false` or `|| true` on the next
# line would still belong to it, and `ghost` on the line before BEGIN SPEC to its first declaration. A seam
# is what stands on the two sides of a region: the modifier before it, the first token after it, and the
# header clauses between it and the body (or the next region).
CLAUSE_WORDS = {"requires", "ensures", "reads", "modifies", "decreases", "invariant", "recommends", "returns",
                "when", "via", "opens_invariants", "no_unwind", "invariant_except_break"}
FREE_CLAUSES = {"ensures", "decreases", "invariant", "invariant_except_break"}  # more to prove, never less
MODIFIERS = (r"ghost|static|abstract|opaque|twostate|least|greatest|transparent|replaceable|by|"
             r"pub|open|closed|proof|spec|exec|broadcast|uninterp|axiom|tracked|const|async")
SEAM_TOKEN_RE = re.compile(r"[A-Za-z_][\w'?]*|\d[\w.]*|<==>|==>|<==|===|=~=|&&&|\|\|\||&&|\|\||==|!=|<=|>=|::|:=|"
                           r"=>|->|\.\.|\S")
CONTINUES = {"||", "&&", "==>", "<==", "<==>", "===", "=~=", "&&&", "|||", "==", "!=", "<", "<=", ">", ">=", "+",
             "-", "*", "/", "%", "&", "|", "^", ".", "..", "[", "(", "!", "in", "is", "as", "::", "implies", ","}
OPERAND_AFTER = CONTINUES - {"!"} | {"!", "=>", "then", "else", "if", ":=", "->"}


def seam_after(code: str, verus: bool = False) -> dict:
    """{"next": first token after a region, "clauses": the header clauses before the body, "odd": tokens that
    make the header unreadable}. `code` is comment-free and ends where the next region starts."""
    toks = SEAM_TOKEN_RE.findall(code)
    out: dict = {"next": toks[0] if toks else "", "clauses": [], "odd": []}
    if out["next"] == "by" and toks[1:2] == ["method"]:
        out["next"] = "by method"
    if out["next"] not in CLAUSE_WORDS and not (out["next"] == "{" and toks[1:2] == [":"]):
        return out
    depth, prev, bars = 0, "", 0
    for i, t in enumerate(toks):
        # Can a `{` here still belong to the clause (a set)? After a closing bar, as in `decreases |s|`, after
        # `decreases *` and, in Verus, after a comma it is the body.
        operand = prev in CLAUSE_WORDS | {"multiset", "iset"} or prev in OPERAND_AFTER and not (
            prev == "*" and toks[i - 2] in CLAUSE_WORDS or prev == "|" and bars % 2 == 0 or prev == "," and verus)
        if t == "{" and depth == 0 and toks[i + 1:i + 2] != [":"] and not operand:
            break  # the body; any other brace is a set, an attribute or inside parentheses
        depth += (t in "([{") - (t in ")]}")
        if depth < 0 or t in ("method", "lemma", "class", "module", "fn"):
            break
        if t in CLAUSE_WORDS:
            out["clauses"].append(t); bars = 0
        elif t == "match" and depth == 0:
            out["odd"].append(t)  # its braces cannot be told from a body
        bars += t == "|"
        prev = t
    out["clauses"] = sorted(set(out["clauses"]))
    return out


def seams(src: str, lang: Lang) -> list[dict]:
    code = code_only(src, lang).split("\n")
    raw = src.split("\n")
    begins = [i for i, l in enumerate(raw) if SPEC_BEGIN_RE.match(l)]
    ends = [i for i, l in enumerate(raw) if SPEC_END_RE.match(l)]
    out = []
    for k, (b, e) in enumerate(zip(begins, ends)):
        before = "\n".join(code[ends[k - 1] + 1 if k else 0:b])
        m = re.search(rf"\b({MODIFIERS})\s*(?:\([^)]*\)\s*)?$", before)
        nxt = begins[k + 1] if k + 1 < len(begins) else len(raw)
        frozen = "\n".join(code[b + 1:e]).rstrip()
        out.append({"before": m[1] if m else "", "open": not re.search(r"[\w)\]}'\"?]$", frozen),
                    **seam_after("\n".join(code[e + 1:nxt]), lang.name == "verus")})
    return out


def merge_seams(files: list[list[dict]]) -> list[dict]:
    """What the stub and the solution have at each seam: a learner's file may have any of it."""
    return [{"before": sorted({s["before"] for s in at}), "next": sorted({s["next"] for s in at}),
             "clauses": sorted({c for s in at for c in s["clauses"]} - FREE_CLAUSES)}
            for at in zip(*files)]


def seam_hits(src: str, lang: Lang, want: list[dict]) -> list[str]:
    hits = []
    got = seams(src, lang)
    ends = [i for i, l in enumerate(src.split("\n"), 1) if SPEC_END_RE.match(l)]
    if len(got) != len(want):
        return [f"expected {len(want)} BEGIN/END SPEC pairs, found {len(got)}"]
    for ln, g, w in zip(ends, got, want):
        header = bool({"{", "by method"} & set(w["next"]) or CLAUSE_WORDS & set(w["next"]))
        if g["before"] not in w["before"]:
            hits.append(f"line {ln}: `{g['before'] or 'nothing'}` before this frozen region changes what it declares")
        if g["next"] in CONTINUES and g["next"] not in w["next"] and not g["open"] \
                or "by method" in w["next"] and g["next"] != "by method" \
                or header and g["next"] not in w["next"] and g["next"] not in CLAUSE_WORDS | {"{", ""}:
            hits.append(f"line {ln}: `{g['next']}` after END SPEC continues or replaces the frozen header; "
                        f"expected {' or '.join('`' + x + '`' for x in w['next'] if x) or 'nothing'}")
        extra = [c for c in g["clauses"] if c not in w["clauses"] and c not in FREE_CLAUSES]
        if extra:
            hits.append(f"line {ln}: the contract is frozen: {', '.join(extra)} may not be added after END SPEC")
        if g["odd"] and lang.name == "dafny":  # Verus fixes the order of the clauses: no `requires` can follow
            hits.append(f"line {ln}: write the clause after END SPEC without {', '.join(g['odd'])}")
    return hits


# Sound in themselves, but they assume something at every use: an empty type, a type invariant.
SPECIAL = {"dafny": {"witness *": r"\bwitness\s*\*"},
           "verus": {"type_invariant": r"\btype_invariant\b"}}


def special(src: str, lang: Lang) -> dict[str, int]:
    """{construct: line} of those used outside the frozen regions."""
    free = code_only(blank_spec_regions(src), lang)
    return {k: free.count("\n", 0, m.start()) + 1 for k, rx in SPECIAL[lang.name].items() if (m := re.search(rx, free))}


def spec_env(src: str, lang: Lang, others: list[str] = []) -> dict:
    """What a stub's frozen text depends on outside itself. `others`: the solution, for the seams."""
    code = code_only(src, lang)
    around = enclosing(code)
    live = code.split("\n")
    env: dict = {"in": [], "seams": merge_seams([seams(s, lang) for s in [src, *others]]),
                 "special": sorted({k for s in [src, *others] for k in special(s, lang)})}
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
    live, raw = code.split("\n"), src.split("\n")
    hits = []
    for start, text in regs:
        end = next(i for i in range(start, len(raw)) if SPEC_END_RE.match(raw[i]))
        if code_only(text, lang).split() != "\n".join(live[start:end]).split():
            hits.append(f"line {start}: the frozen spec is (partly) inside a comment or a string")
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
    hits += seam_hits(src, lang, want["seams"]) if "seams" in want else ["no frozen seams (author: run ./check --freeze)"]
    hits += [f"line {ln}: `{k}` is not allowed here: the stub and the solution do not use it"
             for k, ln in special(src, lang).items() if k not in want.get("special", [])]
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
    for line, code in zip(src.split("\n"), strip_comments(src, LANGS["lean"]).split("\n")):
        if SPEC_BEGIN_RE.match(line):
            in_spec = True; continue
        if SPEC_END_RE.match(line):
            in_spec = False; continue
        s = code.strip()
        if m := re.match(r"namespace\s+(\S+)", s):
            stack.append(m[1])
        elif re.match(r"(?:(?:@\[[^\]]*\]|public|noncomputable|meta)\s+)*section\b|mutual\b", s):
            stack.append(None)
        elif re.match(r"end\b", s) and stack:
            stack.pop()
        elif in_spec and (m := LEAN_DECL_RE.match(code)):
            prefix = ".".join(x for x in stack if x)
            kind = "inductive" if m[1].startswith("class") and "inductive" in m[1] else m[1]
            decls.append((f"{prefix}.{m[2]}" if prefix else m[2], kind))
    return decls


def lean_ident(name: str) -> str:
    return ".".join(f"\u00ab{c}\u00bb" for c in name.split("."))


LEAN_ERROR_RE = re.compile(r"^\S*:\d+:\d+: error", re.M)


@dataclass
class LeanRun:
    ok: bool                       # compiled without errors
    out: str
    axioms: dict[str, set[str]]    # name -> axioms used (proof kinds only)
    types: dict[str, str]          # name -> hash of its pp.all elaborated type
    values: dict[str, str]         # name -> hash of its pp.all value (requested names only)


# Prints the type (and value) of a declaration with the name of every unused lambda argument replaced by `_`.
LEAN_PLAIN = """
open Lean Meta in
partial def FVPlain.go : Expr → Expr
  | .lam n d b i => .lam (if b.hasLooseBVar 0 then n else `_x) (go d) (go b) i
  | .forallE n d b i => .forallE n (go d) (go b) i
  | .letE n t v b i => .letE n (go t) (go v) (go b) i
  | .app f a => .app (go f) (go a)
  | .mdata m e => .mdata m (go e)
  | .proj n i e => .proj n i (go e)
  | e => e
open Lean Meta Elab Command in
elab "#fvplain " v:(&"value")? n:ident : command => liftTermElabM do
  let c ← getConstInfo (← realizeGlobalConstNoOverload n)
  let e := if v.isSome then c.value?.getD c.type else c.type
  withOptions (fun o => ((o.setBool `pp.all true).setBool `pp.deepTerms true).set `pp.maxSteps (100000000 : Nat)) do logInfo m!"{FVPlain.go e}"
"""


def lean_run(p: Problem, value_names: list[str] | None = None, plain: bool = False) -> LeanRun:
    """Compile the file with probes appended: #print axioms per spec declaration, and the
    fully explicit (pp.all) type of each, plus the value of the given definitions. Hashing the
    elaborated form catches context tricks (variable, open, instances, notation, macros) that
    change what a frozen statement means without changing its text."""
    src = p.path.read_text()
    decls = lean_decls(src)
    if value_names is None:
        value_names = [n for n, k in decls if k in LEAN_VALUE_KINDS]
    sec = f"FVSEC{secrets.token_hex(8)}"  # the file cannot print it, so its own output cannot pass for a probe's
    full = "set_option pp.maxSteps 100000000 in set_option pp.deepTerms true in set_option pp.all true in"
    probe = ["", "", f'#eval "{sec} axioms"']
    probe += [f"#print axioms {lean_ident(n)}" for n, k in decls if k in LEAN_PROOF_KINDS]
    for n, _ in decls:
        probe += [f'#eval "{sec} type {n}"'] + ([f"#fvplain {lean_ident(n)}"] if plain else
                                                 [full, f"#check @{lean_ident(n)}"])
    for n in value_names:
        probe += [f'#eval "{sec} value {n}"'] + ([f"#fvplain value {lean_ident(n)}"] if plain else
                                                  [full, f"#print {lean_ident(n)}"])
    probe += [f'#eval "{sec} end"', ""]
    if plain:
        probe.insert(2, LEAN_PLAIN)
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
    types: dict[str, str] = {}
    values: dict[str, str] = {}
    parts = re.split(rf'^"{sec} (axioms|type|value|end) ?(.*)"$', out, flags=re.M)
    # parts = [prefix, kind, name, body, kind, name, body, ...]
    for i in range(1, len(parts) - 2, 3):
        kind, name, body = parts[i], parts[i + 1], parts[i + 2]
        if kind == "axioms":
            for m in re.finditer(r"'(\S+)' depends on axioms: \[(.*?)\]", body, re.S):
                axioms[m[1]] = {a.strip() for a in m[2].split(",") if a.strip()}
            for m in re.finditer(r"'(\S+)' does not depend on any axioms", body):
                axioms[m[1]] = set()
        if kind in ("axioms", "end"):
            continue
        text = "\n".join(l.rstrip() for l in body.strip().splitlines())
        (types if kind == "type" else values)[name] = sha(text)
    # What the learner sees: the messages about the file. The probes' own output starts at the first marker;
    # an error there (a frozen declaration that did not compile) matters only if the file shows none.
    printed = parts[0].rstrip()
    if not ok and not LEAN_ERROR_RE.search(printed):
        printed += "\n" + "\n".join(l for l in "\n".join(parts[3::3]).splitlines() if LEAN_ERROR_RE.match(l))
    return LeanRun(ok, printed, axioms, types, values)


def only_unused_names_differ(p: Problem, entry: dict, changed: list[str]) -> bool:
    """`fun x => c` and `fun i => c` mean the same, but print differently, and moving a helper into a proof can
    change which of the two Lean writes into a type (H060). The solution has the frozen meaning, so compare
    with it after replacing the names of unused lambda arguments. Any doubt counts as a real change."""
    sol = p.path.with_name("solution.lean")
    if not sol.exists():
        folder = next((q.path for q in problems(p.lang, True) if q.pid == p.pid), None)
        if folder is None:
            return False
        sol = folder
    ref = Problem(p.lang, p.pid, p.tier, sol, p.topic)
    vals = list(entry["elab"]["values"])
    r = lean_run(ref, vals)
    if not r.ok or r.types != entry["elab"]["types"] or any(r.values.get(n) != h for n, h in entry["elab"]["values"].items()):
        return False  # not a trustworthy reference
    a, b = lean_run(p, vals, plain=True), lean_run(ref, vals, plain=True)
    if not (a.ok and b.ok):  # for example a file that does not import Lean
        return False
    return all(n in b.types and a.types.get(n) == b.types[n] and a.values.get(n) == b.values.get(n) for n in changed)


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
        if changed and not only_unused_names_differ(p, entry, changed):
            return "FAIL", out + (f"\n[checker] the elaborated meaning of frozen declarations changed: {changed}"
                                  " (did code outside the spec add a variable, open, instance, notation or"
                                  " `set_option`? Scope such an option to one declaration with `in`.)")
    allowed = set((entry or {}).get("axioms") or LEAN_ALLOWED_AXIOMS)
    holes = [n for n, ax in r.axioms.items() if "sorryAx" in ax]
    bad = {n: ax - allowed - {"sorryAx"} for n, ax in r.axioms.items()}
    bad = {n: ax for n, ax in bad.items() if ax}
    if bad:
        return "FAIL", out + f"\n[checker] axioms not allowed here (allowed: {sorted(allowed)}): {bad}"
    if holes:
        done = len(names) - len(holes)
        return "TODO", out + f"\n[checker] {done}/{len(names)} spec declarations sorry-free; still open: {holes}"
    used = sorted(set().union(*r.axioms.values()))
    return "PASS", out + f"\n[checker] all {len(names)} spec declarations done; axioms used: {', '.join(used) or 'none'}"


def verify_dafny(p: Problem, mode: str, entry: dict | None = None) -> tuple[str, str]:
    return dafny_file(p.rel, mode)


def dafny_file(path: str, mode: str) -> tuple[str, str]:
    code, out = run([tool("dafny"), "verify", "--resource-limit", str(DAFNY_RLIMIT[mode]), "--cores", "2", path], cwd=ROOT)
    if code == 0:
        return "PASS", out
    if "verified" in out and "error" in out and "resolution/type errors" not in out:
        return "TODO", out
    return "FAIL", out


def verify_verus(p: Problem, mode: str, entry: dict | None = None) -> tuple[str, str]:
    return verus_file(p.rel, mode)


def verus_file(path: str, mode: str) -> tuple[str, str]:
    name = re.sub(r"\W", "_", Path(path).stem)  # a copy may be called `problem copy.rs` or `problem.copy.rs`
    cmd = [tool("verus"), "--crate-type=lib", "--crate-name", name if re.match(r"[A-Za-z_]", name) else f"f_{name}",
           "--no-cheating", "--rlimit", str(VERUS_RLIMIT[mode]), "--num-threads", "2", path]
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


def not_text(p: Problem) -> str | None:
    try:
        p.path.read_text()
    except UnicodeDecodeError as e:
        return f"the file is not UTF-8 text: {e}"
    return None


def check_one(p: Problem, mode: str, frozen: dict) -> tuple[str, list[str], str]:
    if why := not_text(p):
        return "FAIL", [why], ""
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
    if why := not_text(p):
        return "FAIL", [why], ""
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
        sol = p.path.with_name("solution" + p.lang.ext)
        entry["env"] = spec_env(src, p.lang, [sol.read_text()] if sol.exists() else [])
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


def md_cell(text: str) -> str:
    """Header text as one Markdown table cell: `|`, `<` and a single backtick would otherwise end the cell,
    start an HTML tag or open a code span."""
    if text.count("`") % 2:
        text = text.replace("`", "\\`")
        spans = [text]
    else:
        spans = re.split(r"(`[^`]*`)", text)
    out = "".join(x if i % 2 else x.replace("<", "&lt;") for i, x in enumerate(spans))
    return re.sub(r"(?<!\\)\|", r"\\|", out)


def index(langs: list[Lang]) -> None:
    for lang in langs:
        groups: dict[tuple[str, str], list[str]] = {}
        for p in problems(lang, solutions=False):
            h = parse_header(p.path.read_text()) or {"title": "?", "time": "?", "tags": "?"}
            link = p.path.relative_to(ROOT / lang.name)
            groups.setdefault((p.tier, p.topic), []).append(
                f"| {p.pid} | [{md_cell(h['title'])}]({link}) | {md_cell(h['time'])} | {md_cell(h['tags'])} |")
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


# `file:line:col: error: ...` (Lean), `file(line,col): Error: ...` (Dafny), `error: ...` then `--> file` (Verus)
_ERROR_HEAD = re.compile(r"^(?:\S+:\d+:\d+: error\b|\S+\(\d+,\d+\): Error\b|error(?:\[\w+\])?:)")


def own_location(out: str, path: str) -> str:
    """Verus reports some failures at a line of its library; the place in the learner's file is then a `:::` line
    further down. Put that one first, so that an editor can jump to it."""
    lines, res = out.splitlines(), []
    for i, l in enumerate(lines):
        m = re.match(r"\s*--> (\S+?):\d+:\d+$", l)
        if m and m[1] != path and not m[1].endswith("/" + path) and i and _ERROR_HEAD.match(lines[i - 1]):
            for k in lines[i + 1:]:
                if _DIAG_HEAD.match(k):
                    break
                if (o := re.match(r"\s*::: (\S+:\d+:\d+)$", k)) and o[1].startswith(path + ":"):
                    res.append(f"  --> {o[1]}")
                    break
        res.append(l)
    return "\n".join(res)


def tail(out: str, n: int | None = 25) -> str:
    """The last n lines, after the message and location of every error above them. None: everything."""
    lines = [l for l in out.strip().splitlines() if l.strip()]
    if n is None:
        return "\n".join("    " + l for l in lines)
    lines, hidden = _drop_trigger_notes(lines)
    shown = [("    " + l) for l in lines[-n:]]
    if len(lines) > n:
        cut, seen = [], set(lines[-n:])
        for k, l in enumerate(lines[:-n]):
            if _ERROR_HEAD.match(l) and "aborting due to" not in l and (l.startswith("error") or l not in seen):
                loc = lines[k + 1].strip() if l.startswith("error") and lines[k + 1].strip().startswith("-->") else ""
                cut.append(f"    {l}  {loc}".rstrip())
        if cut:
            shown = ["    (errors above the tail; ./check -v shows everything)", *dict.fromkeys(cut), "    …", *shown]
    if hidden:
        shown.append(f"    ({hidden} trigger-selection note(s) hidden; ./check -v shows them)")
    return "\n".join(shown)


def scratch(f: Path, verbose: bool) -> None:
    """Verify a file outside the problem folders with the learner's settings (same flags and limits
    as `./check <lang> ID`): for checkpoint experiments on a copy. No spec or BANNED check."""
    if not f.is_file():
        sys.exit(f"error: {f} is not a file")
    f = f.resolve()
    if f.suffix not in (".dfy", ".rs"):
        sys.exit("error: --scratch takes a .dfy or .rs file (Lean experiments: use the infoview)")
    status, out = (dafny_file if f.suffix == ".dfy" else verus_file)(str(f), "learner")
    print(f"SCRATCH {ICON[status]}  {f}  (verifier only: the spec and the bans were not checked)")
    print(tail(out, None if verbose else 25))
    sys.exit(0 if status == "PASS" else 1)


def hint(p: Problem, level: str) -> None:
    """Print one hint of a problem, and nothing else of the HINTS block."""
    lines = p.path.with_name("problem" + p.lang.ext).read_text().split("\n")
    start = next((i for i, l in enumerate(lines) if re.match(rf"\s*H{level}\.", l)), None)
    if start is None:
        sys.exit(f"{p.rel} has no hint H{level}")
    end = next((i for i in range(start + 1, len(lines))
                if re.match(r"\s*H[1-9]\.|\s*(-/|\*/)\s*$", lines[i])), len(lines))
    print(f"{p.lang.name} {p.pid}, hint {level} of 3")
    print("\n".join(lines[start:end]).rstrip())


def one_file(name: str) -> None:
    """tools/check-file: check exactly the named file, however its path is written."""
    f = Path(name)
    if not f.is_file():
        sys.exit(f"error: no such file: {name}")
    f = f.resolve()
    sync = [sys.executable, str(ROOT / "tools" / "guide_sync.py")]
    for lang in LANGS.values():
        for p in problems(lang, solutions=False) if f.is_relative_to(ROOT / lang.name) else []:
            folder = p.path.resolve().parent
            if f.parent != folder:
                continue
            me = [sys.executable, str(ROOT / "tools" / "check.py"), "-v"]
            cmd = {f"problem{lang.ext}": me + [lang.name, p.pid],
                   f"solution{lang.ext}": me + ["--solutions", lang.name, p.pid],
                   "cheatsheet.md": sync + [lang.name, p.pid],
                   f"guide{lang.ext}": sync + ([lang.name, p.pid] if lang.name == "lean" else
                                               ["--verify", str(f.relative_to(ROOT))])}.get(f.name)
            if cmd:
                sys.exit(subprocess.run(cmd, cwd=ROOT).returncode)
    if f.suffix in (".dfy", ".rs"):  # any other file, such as a copy of a problem
        return scratch(f, True)
    sys.exit(f"error: not a problem file: {name} (problem, solution, guide or cheatsheet of a problem folder, "
             "or any .dfy or .rs file; for a Lean copy use the infoview)")


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("targets", nargs="*", help="[lang] [ID ...]")
    g = ap.add_mutually_exclusive_group()
    g.add_argument("--solutions", action="store_true")
    g.add_argument("--stubs", action="store_true")
    g.add_argument("--freeze", action="store_true")
    g.add_argument("--index", action="store_true")
    g.add_argument("--scratch", metavar="FILE", help="verify one .dfy/.rs file as the learner would")
    g.add_argument("--hint", choices="123", metavar="N", help="print only hint N (1, 2 or 3) of the given problem")
    g.add_argument("--file", metavar="FILE", help="check exactly this file of a problem folder (tools/check-file)")
    ap.add_argument("-j", "--jobs", type=int, default=4)
    ap.add_argument("-v", "--verbose", action="store_true")
    a = ap.parse_intermixed_args()
    if (a.scratch is not None or a.file is not None) and a.targets:
        sys.exit(f"error: {' '.join(a.targets)}: --scratch and --file take one file and nothing else")
    if a.scratch is not None:
        return scratch(Path(a.scratch), a.verbose)
    if a.file is not None:
        return one_file(a.file)

    targets = list(a.targets)
    langs = list(LANGS.values())
    if targets and targets[0] in LANGS:
        langs = [LANGS[targets.pop(0)]]
    try:
        ids = {id_key(t) for t in targets}
    except (ValueError, IndexError):
        sys.exit(f"error: bad problem id in {targets}")
    known = {id_key(p.pid) for lang in langs for p in problems(lang, solutions=False)} if ids else set()
    if ids - known:
        sys.exit(f"error: no such problem: {', '.join(sorted(t for t in targets if id_key(t) not in known))}"
                 + (f" in {langs[0].name}" if len(langs) == 1 else ""))

    if a.hint:
        if len(ids) != 1:
            sys.exit("usage: ./check --hint N <lang> <ID>")
        for p in [p for lang in langs for p in problems(lang, solutions=False) if id_key(p.pid) in ids]:
            hint(p, a.hint)
        return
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

    if len(jobs) <= 3 and sys.stderr.isatty():
        print(f"checking {', '.join(p.rel for p, _ in jobs)} (Ctrl+C stops it)", file=sys.stderr)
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
                print(tail(own_location(out, p.rel), None if a.verbose else 25))
    if len(jobs) > 1:
        print("\nsummary")
        for (lang, tier), t in tally.items():
            print(f"  {lang:6} {tier:7} pass {t['PASS']:3}  todo {t['TODO']:3}  fail {t['FAIL']:3}")
    sys.exit(1 if failed else 0)


if __name__ == "__main__":
    main()
