#!/usr/bin/env python3
r"""Check each problem folder's guide and cheatsheet.md against the verifier and the problem.

A problem folder is <lang>/<tier>/[<topic>/]<ID>_<name>/ holding problem, solution and guide files
(.lean, .dfy or .rs) and cheatsheet.md. For every folder (or only the IDs given), in every language:

  * shape: all four files exist; the headers of problem and solution have a GUIDE block, no
    REFERENCE card and no NOTE: line, and a SKELETON comment comes before each spec region with a
    hole (Lean: each spec theorem with a hole, and each spec def/abbrev whose body is a hole);
  * the guide is named after the problem: Lean `namespace <ID>Guide`, Dafny `module <ID>Guide`,
    Verus a first line `/* Guide for <ID> (…`;
  * every relative link in cheatsheet.md resolves to a file, and every table row in it has as many cells as
    the table's header (a `|` inside a cell, also inside backticks, is written `\|`);
  * no `set_option maxHeartbeats`/`maxRecDepth` in problem, solution or guide (Lean);
  * the guide verifies (Lean: compiles with no errors, warnings or `sorry`);
  * the guide uses none of the problem's BANNED names (same matching as ./check) and none of its
    forbidden constructs, and copies no line of the problem's spec regions (no spoilers: the guide
    teaches on other objects). Import/use lines are exempt: a guide must carry the problem's.

Lean: every inline code span containing `⊢` in a cheatsheet table row (cells such as
`i j : Fin 2 ⊢ M i j = N i j`) matches one goal Lean reaches in guide.lean: the text after `⊢`
equals that goal, and each hypothesis written before `⊢` is one of that goal's hypothesis lines.
Hypotheses are separated by `, ` followed by the next hypothesis's `names :`, so a hypothesis
may itself contain commas (`ih : ∀ (k : ℕ), P k, h : k ≤ n ⊢ …`); write a `|` inside a table
cell as `\|` (GFM renders it as `|`). Every non-blank line in a ```lean-goal block is a goal Lean
reaches. States are read without changing guide.lean: a temporary copy gets `trace_state` before
the first tactic of every multi-line `:= by` proof and after each top-level tactic, and is
compiled with `lake env lean --json`. Those are the states the infoview shows. A line at the
proof's indentation that starts with `|` or `<;>` continues the tactic above it (`induction n
with` and its alternatives, `cases h <;> simp`), so no `trace_state` goes in between.

Dafny/Verus: the guide is a set of experiments. A line ending in `// ◀ Rk` (or `// ◀ Wk`) is a
step: commenting it out must make the verifier fail, and the cheatsheet row
`| off Rk `<step code>` | ✗ <kind> `<clause>` · … |` must list exactly the failures it reports
(each failure's kind, and a clause that appears on a source line the failure points to; `✘ `<x>``
items must appear in Verus's --expand-errors tree). A line `// ? <code>` is a probe: uncommenting
it must give the result in the row `| probe `<code>` | ✓ known |` (or `✗ unknown`, or a list of
failures written as for a step: a probe may be a broken alternative such as an overflowing line). Every step and
probe needs a row. Each experiment runs on its own copy. Kinds: postcondition, precondition,
assertion, invariant on entry, invariant maintained, overflow, termination, calc step,
forall postcondition, index, out of resource.

    tools/guide_sync.py                     # every folder, every language
    tools/guide_sync.py lean M126 E003      # only these IDs (a language first is optional)
    tools/guide_sync.py -v dafny M020       # also print every experiment and its result
    tools/guide_sync.py -j 8                # parallel folders (default 4)
    tools/guide_sync.py --verify FILE       # verify one guide file as it stands (editor task)
    tools/guide_sync.py --folder PATH ...   # check folders anywhere (a scratch copy, a worktree)
Exit status 1 on any problem. Stdlib only.
"""
import concurrent.futures as cf
import importlib.util
import json
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LEAN = ROOT / "lean"
_spec = importlib.util.spec_from_file_location("fvcheck", ROOT / "tools" / "check.py")
check = importlib.util.module_from_spec(_spec)
sys.modules["fvcheck"] = check  # dataclasses look the module up while it loads
_spec.loader.exec_module(check)

GOAL_BLOCK = re.compile(r"^```lean-goal\n(.*?)^```", re.S | re.M)
CODE_SPAN = re.compile(r"`([^`]*⊢[^`]*)`")
DECL = re.compile(r"^(example|theorem|lemma)\b")
SPEC_THEOREM = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+)*(theorem|lemma)\s+([^\s:({\[]+)")
IMPORT = re.compile(r"^\s*import\s")
MIN_SPOILER_LEN = 30  # spec lines shorter than this (`| 0 => 0`, `end Foo`) are too generic to flag


def indent(line: str) -> int:
    return len(line) - len(line.lstrip())


def instrument(src: str) -> str:
    """Insert `trace_state` around each top-level tactic of every multi-line `:= by` proof."""
    lines = src.split("\n")
    out, i = [], 0
    while i < len(lines):
        out.append(lines[i])
        if not DECL.match(lines[i]):
            i += 1
            continue
        # the statement may span lines; the proof starts after the line ending in `:= by`
        while i < len(lines) and not lines[i].rstrip().endswith(":= by") and lines[i].strip():
            i += 1
            if i < len(lines):
                out.append(lines[i])
        i += 1
        if i >= len(lines) or not lines[i].strip() or indent(lines[i]) == 0:
            continue  # one-line proof such as `:= by norm_num`, or no proof here
        base = indent(lines[i])
        pad = " " * base
        out.append(pad + "trace_state")
        while i < len(lines) and lines[i].strip() and indent(lines[i]) >= base:
            out.append(lines[i])
            nxt = lines[i + 1] if i + 1 < len(lines) else ""
            continues = nxt.strip() and (indent(nxt) > base or nxt.lstrip().startswith(("|", "<;>")))
            if not continues:  # end of this tactic (and its nested block)
                out.append(pad + "trace_state")
            i += 1
    return "\n".join(out)


def lean_json(src: str) -> tuple[list[dict], int, str]:
    tmpdir = LEAN / ".lake" / "fvcheck"
    tmpdir.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile("w", suffix=".lean", dir=tmpdir, delete=False) as f:
        f.write(src)
        tmp = Path(f.name)
    try:
        r = subprocess.run([check.lake(), "env", "lean", "--json", str(tmp)], cwd=LEAN,
                           capture_output=True, text=True, timeout=1800)
    finally:
        tmp.unlink()
    msgs = [json.loads(l) for l in r.stdout.splitlines() if l.startswith("{")]
    return msgs, r.returncode, r.stderr


def goals_of(msgs: list[dict]) -> list[tuple[set[str], str]]:
    goals = []
    for m in msgs:
        if m["severity"] != "information":
            continue
        for g in re.split(r"\n\s*\n", m["data"].strip()):  # goals are separated by blank lines
            ls = [l.rstrip() for l in g.splitlines() if l.strip() and not l.startswith("case ")]
            k = next((j for j, l in enumerate(ls) if l.startswith("⊢")), None)
            if k is None:
                continue
            goal = " ".join([ls[k][1:].strip()] + [l.strip() for l in ls[k + 1:]])
            goals.append((set(ls[:k]), goal))
    return goals


HYP_START = re.compile(r"[^\s:,()\[\]{}⟨⟩]+(?: [^\s:,()\[\]{}⟨⟩]+)* : ")
OPEN, CLOSE = "([{⟨", ")]}⟩"


def split_hyps(left: str) -> list[str]:
    """Split `h : A, x y : B` into hypotheses: at `, ` outside brackets and before `names : `."""
    out, depth, start = [], 0, 0
    for k, ch in enumerate(left):
        depth += (ch in OPEN) - (ch in CLOSE)
        if depth == 0 and left.startswith(", ", k) and HYP_START.match(left, k + 2):
            out.append(left[start:k])
            start = k + 2
    out.append(left[start:])
    return [h.strip() for h in out if h.strip()]


def check_span(span: str, goals) -> bool:
    left, _, right = span.replace("\\|", "|").partition("⊢")
    want_hyps = split_hyps(left)
    goal = right.strip()
    return any(g == goal and all(h in hs for h in want_hyps) for hs, g in goals)


SKELETON_OPEN = re.compile(r"(?:/-|/\*)\s*SKELETON\b")


def skeleton_before(lines: list[str], begin: int, name: str) -> bool:
    """A `SKELETON · <name>` comment (`/- SKELETON · name` or `/* SKELETON · name`) opens between the
    previous spec region's `END SPEC` marker line and the `BEGIN SPEC` at `begin`. Prose that only
    mentions SKELETON or END SPEC (the GUIDE block, a skeleton's text) does not count."""
    ends = [j for j in range(begin) if check.SPEC_END_RE.match(lines[j])]
    lo = ends[-1] + 1 if ends else 0
    short = name.rsplit(".", 1)[-1]
    pat = re.compile(r"(?:/-|/\*)\s*SKELETON\s*·\s*`?(?:" + re.escape(name) + "|" + re.escape(short) + r")`?(?![\w'])")
    return any(pat.search(lines[j]) for j in range(lo, begin))


NOTE_LINE = re.compile(r"^\s*(?:--|//)?\s*NOTE:", re.M)
HEARTBEATS = re.compile(r"\bset_option\s+[\w.]*(?:maxHeartbeats|maxRecDepth)\b")
LINK = re.compile(r"\]\(([^)\s]+)\)")
LEAN_DECL = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+|noncomputable\s+)*"
                       r"(theorem|lemma|def|abbrev|instance)\s+([^\s:({\[]+)", re.M)


def relname(folder: Path) -> Path:
    try:
        return folder.resolve().relative_to(ROOT)
    except ValueError:
        return folder


def header_issues(fn: str, header: str) -> list[str]:
    out = []
    if not re.search(r"^GUIDE\s*$", header, re.M):
        out.append(f"{fn}: no GUIDE block in the header comment")
    if re.search(r"^REFERENCE\s*$", header, re.M):
        out.append(f"{fn}: still has a REFERENCE card")
    if NOTE_LINE.search(header):
        out.append(f"{fn}: has a NOTE: line (it belongs in cheatsheet.md's Traps)")
    return out


def link_issues(folder: Path) -> list[str]:
    text = (folder / "cheatsheet.md").read_text()
    out = []
    for target in LINK.findall(text):
        target = target.split("#", 1)[0]
        if not target or re.match(r"^[a-z][a-z0-9+.-]*:", target):
            continue
        if not (folder / target).exists():
            out.append(f"cheatsheet.md link does not resolve: {target}")
    return out


def guide_name_issues(pid: str, guide: str, lang_name: str) -> list[str]:
    if lang_name == "lean":
        names = re.findall(r"^\s*namespace\s+(\S+)", guide, re.M)
        want = f"{pid}Guide"
        if want not in names:
            return [f"guide.lean: no `namespace {want}` (found {names or 'none'})"]
        return [f"guide.lean: namespace {n} should be {want}" for n in names if n.endswith("Guide") and n != want]
    if lang_name == "dafny":
        names = re.findall(r"^\s*module\s+(\S+)", guide, re.M)
        want = f"{pid}Guide"
        return [] if names[:1] == [want] else [f"guide.dfy: the module should be `module {want}` (found {names or 'none'})"]
    first = guide.lstrip().split("\n", 1)[0]
    if not re.match(r"/\*\s*Guide for " + re.escape(pid) + r"\b", first):
        return [f"guide.rs: the first line should be `/* Guide for {pid} (<title>).` (found {first[:60]!r})"]
    return []


SMT_HOLE_DECL = {"dafny": re.compile(r"\b(?:method|lemma|function|predicate)\s+(?:\{[^}]*\}\s*)*(\w+)"),
                 "verus": re.compile(r"\bfn\s+(\w+)")}


def lean_shape_issues(folder: Path) -> list[str]:
    issues = [f"missing {n}" for n in ("problem.lean", "solution.lean", "guide.lean", "cheatsheet.md")
              if not (folder / n).exists()]
    if issues:
        return issues
    for fn in ("problem.lean", "solution.lean"):
        src = (folder / fn).read_text()
        issues += header_issues(fn, src.split("-/", 1)[0])
        issues += [f"{fn}: {m[0]} is not allowed (default heartbeats only)"
                   for m in HEARTBEATS.finditer(check.strip_comments(src, check.LANGS["lean"]))]
        lines = src.splitlines()
        for i, line in enumerate(lines):
            if not check.SPEC_BEGIN_RE.match(line):
                continue
            body = next((l for l in lines[i + 1:] if l.strip() and not l.strip().startswith("--")), "")
            m = SPEC_THEOREM.match(body)
            if m and not re.search(r":=\s*(?:by\s+)?\S", body):
                if not skeleton_before(lines, i, m[2]):
                    issues.append(f"{fn} line {i + 1}: no `SKELETON · {m[2]}` comment before this spec theorem")
                continue
            # a spec def/abbrev whose body is the hole after END SPEC
            end = next((j for j in range(i + 1, len(lines)) if check.SPEC_END_RE.match(lines[j])), None)
            if end is None:
                continue
            region = check.strip_comments("\n".join(lines[i + 1:end]), check.LANGS["lean"])
            decls = LEAN_DECL.findall(region)
            nxt = next((l for l in lines[end + 1:] if l.strip()), "")
            if (fn == "problem.lean" and decls and decls[-1][0] in ("def", "abbrev")
                    and re.match(r"\s*(?::=\s*)?sorry\b", nxt) and not skeleton_before(lines, i, decls[-1][1])):
                issues.append(f"{fn} line {i + 1}: no `SKELETON · {decls[-1][1]}` comment before this spec def")
    return issues


DECL_HEAD = re.compile(r"(?:theorem|lemma|def|abbrev|method|function|predicate|"
                       r"(?:pub\s+)?(?:open\s+|closed\s+)?(?:spec\s+|proof\s+)?fn)\s+\S+\s+(.*?)\s*(?::=)?$")
IMPORT_LINE = re.compile(r"^\s*(?:import|use|include)\s")


def table_issues(name: str, text: str) -> list[str]:
    """Rows that a Markdown renderer would cut or shift: it splits a row at every `|` without a backslash."""
    cells = lambda l: len(re.split(r"(?<!\\)\|", re.sub(r"(?<!\\)\|\s*$", "", l.strip().removeprefix("|"))))
    out, lines, fence, width = [], text.split("\n"), False, 0
    for i, l in enumerate(lines):
        if re.match(r"\s*(```|~~~)", l):
            fence = not fence
        if fence or not l.lstrip().startswith("|"):
            width = 0
            continue
        if not width and i + 1 < len(lines) and re.match(r"\s*\|[\s:|-]*-[\s:|-]*$", lines[i + 1]):
            width = cells(l)
        elif width and cells(l) != width:
            out.append(f"{name} line {i + 1}: {cells(l)} table cells, the header has {width} (write `\\|` for a bar in a cell)")
    return out


def spoiler_issues(problem: str, guide: str, lang=None) -> list[str]:
    lang = lang or check.LANGS["lean"]
    norm = lambda s: re.sub(r"\s+", " ", s).strip()
    code = norm(check.strip_comments(guide, lang))
    out = []
    for _, region in check.spec_regions(problem):
        for line in region.splitlines():
            if IMPORT.match(line) or IMPORT_LINE.match(line):
                continue
            n = norm(line)
            if len(n) >= MIN_SPOILER_LEN and n in code:
                out.append(f"guide copies a spec line of the problem: {n}")
                continue
            # the same statement restated as `example …` or under another name
            m = DECL_HEAD.match(n)
            if m and len(m[1]) >= MIN_SPOILER_LEN - 10 and m[1] in code:
                out.append(f"guide restates a spec declaration of the problem: {n}")
    return out


def check_lean_folder(folder: Path, frozen: dict) -> list[str]:
    rel_ = relname(folder)
    issues = lean_shape_issues(folder)
    if any(i.startswith("missing ") for i in issues):
        return [f"{rel_}: {i}" for i in issues]
    problem = (folder / "problem.lean").read_text()
    guide = (folder / "guide.lean").read_text()
    pid = re.match(r"([EMH]\d{2,3})_", folder.name)[1]
    issues += guide_name_issues(pid, guide, "lean")
    issues += link_issues(folder)
    issues += table_issues("cheatsheet.md", (folder / "cheatsheet.md").read_text())
    issues += [f"guide.lean uses a forbidden construct: {h}" for h in check.forbidden_hits(guide, check.LANGS["lean"])]
    issues += [f"guide.lean: {m[0]} is not allowed" for m in
               HEARTBEATS.finditer(check.strip_comments(guide, check.LANGS["lean"]))]
    banned = frozen.get(pid, {}).get("banned") or check.banned_names(problem)
    no_imports = "\n".join("" if IMPORT.match(l) else l for l in guide.split("\n"))
    issues += [f"guide.lean {h}" for h in check.banned_hits(no_imports, check.LANGS["lean"], banned)]
    issues += spoiler_issues(problem, guide)
    if re.search(r"(?<![\w.])sorry(?![\w'])", check.strip_comments(guide, check.LANGS["lean"])):
        issues.append("guide.lean contains sorry")
    msgs, code, stderr = lean_json(instrument(guide))
    for m in msgs:
        if m["severity"] in ("error", "warning"):
            issues.append(f"guide.lean {m['severity']} (instrumented line {m['pos']['line']}): "
                          f"{m['data'].strip()[:400]}")
    if code != 0 and not any(m["severity"] == "error" for m in msgs):
        issues.append(f"guide.lean: lean failed: {stderr.strip()[:400]}")
    goals = goals_of(msgs)
    goal_texts = {g for _, g in goals}
    text = (folder / "cheatsheet.md").read_text()
    rows = [l for l in GOAL_BLOCK.sub("", text).splitlines() if l.lstrip().startswith("|")]
    spans = [s for row in rows for s in CODE_SPAN.findall(row)]
    block_lines = [l.strip() for b in GOAL_BLOCK.findall(text) for l in b.splitlines() if l.strip()]
    issues += [f"cheatsheet.md state not reached in guide.lean: {s}" for s in spans if not check_span(s, goals)]
    issues += [f"cheatsheet.md goal line not reached in guide.lean: {l}" for l in block_lines
               if l.lstrip("⊢ ").strip() not in goal_texts]
    if not issues:
        return [f"OK {rel_}: {len(spans)} table states, {len(block_lines)} goal lines"]
    return [f"{rel_}: {i}" for i in issues]




# ---------------------------------------------------------------- Dafny / Verus

STEP = re.compile(r"//\s*◀\s*([RW]\d+)\s*$")
PROBE = re.compile(r"^(\s*)// \? (.+?)\s*$")
ROW_OFF = re.compile(r"^off\s+([RW]\d+)\s+`([^`]+)`")
ROW_PROBE = re.compile(r"^probe\s+`([^`]+)`")
KINDS = [  # (pattern in the verifier's message, kind written in the cheatsheet); first match wins
    (r"postcondition of forall statement", "forall postcondition"),
    (r"postcondition", "postcondition"),
    (r"precondition", "precondition"),
    (r"on entry|before loop", "invariant on entry"),
    (r"maintained by the loop|end of loop body", "invariant maintained"),
    (r"calculation step", "calc step"),
    (r"assertion", "assertion"),
    (r"overflow|underflow", "overflow"),
    (r"decrease|terminat", "termination"),
    (r"index out of (range|bounds)", "index"),
    (r"out of resource|rlimit|resource limit", "out of resource"),
]


def kind_of(msg: str) -> str:
    return next((k for p, k in KINDS if re.search(p, msg, re.I)), f"other: {msg}")


def norm_code(s: str) -> str:
    return re.sub(r"\s+", " ", s.replace("\\|", "|")).strip()


def smt_cmd(lang_name: str, path: str) -> list[str]:
    if lang_name == "dafny":
        return [check.tool("dafny"), "verify", "--resource-limit", str(check.DAFNY_RLIMIT["learner"]),
                # the resource limit decides; Dafny's default 30 s wall-clock limit fails on a busy machine
                "--verification-time-limit", "300",
                "--cores", "1", path]
    return [check.tool("verus"), "--crate-type=lib", "--no-cheating", "--rlimit",
            str(check.VERUS_RLIMIT["learner"]), "--num-threads", "1", "--expand-errors",
            "--triggers-mode", "silent", path]


def smt_run(lang_name: str, src: str, suffix: str) -> tuple[list[dict], str]:
    """Verify `src`; return its failures as {kind, msg, lines (1-based source lines it points to), tree}."""
    with tempfile.TemporaryDirectory() as d:
        f = Path(d) / f"guide{suffix}"
        f.write_text(src)
        r = subprocess.run(smt_cmd(lang_name, str(f)), cwd=ROOT, capture_output=True, text=True, timeout=1800)
    out = r.stdout + r.stderr
    errs: list[dict] = []
    if lang_name == "dafny":
        for line in out.splitlines():
            m = re.search(r"\((\d+),\d+\): Error: (.*)", line)
            if m:
                errs.append({"kind": kind_of(m[2]), "msg": m[2], "lines": {int(m[1])}, "tree": []})
                continue
            m = re.search(r"\((\d+),\d+\): Related location", line)
            if m and errs:
                errs[-1]["lines"].add(int(m[1]))
        ok = r.returncode == 0 and not errs
        if not ok and not errs:
            errs.append({"kind": "other: dafny failed", "msg": out.strip()[-400:], "lines": set(), "tree": []})
    else:
        blocks = re.split(r"^(?=error(?:\[\w+\])?: )", out, flags=re.M)
        for b in blocks[1:]:
            b = b.split("\nverification results::")[0]
            msg = re.match(r"error(?:\[\w+\])?: (.*)", b)[1]
            lines, here = set(), False
            for bl in b.splitlines():  # only locations in the guide itself, not in vstd's sources
                m = re.match(r"\s*-->\s+(\S+?):(\d+):\d+", bl)
                if m:
                    here = m[1] == str(f)
                    if here:
                        lines.add(int(m[2]))
                    continue
                m = re.match(r"\s*(\d+)\s+\|", bl)
                if m and here:
                    lines.add(int(m[1]))
            tree = [norm_code(l.replace("|", " ").replace("+---", "")) for l in b.splitlines() if "✘" in l]
            if msg.startswith("aborting due to"):
                continue
            errs.append({"kind": kind_of(msg), "msg": msg, "lines": lines, "tree": tree})
        m = re.search(r"verification results::\s*(\d+) verified,\s*(\d+) errors", out)
        if not m and not errs:
            errs.append({"kind": "other: verus failed", "msg": out.strip()[-400:], "lines": set(), "tree": []})
    return errs, out


def experiments(src: str) -> tuple[list[dict], list[str]]:
    """The guide's steps and probes, each with the source of its own experiment copy."""
    lines = src.split("\n")
    exps, issues = [], []
    for i, l in enumerate(lines):
        if l.lstrip().startswith("//"):
            m = PROBE.match(l)
            if m:
                alt = lines.copy()
                alt[i] = m[1] + m[2]
                exps.append({"type": "probe", "tag": "", "code": norm_code(m[2]), "line": i + 1,
                             "src": "\n".join(alt)})
            continue
        m = STEP.search(l)
        if m:
            alt = lines.copy()
            alt[i] = re.sub(r"^(\s*)", r"\1// ", l)
            exps.append({"type": "off", "tag": m[1], "code": norm_code(l[:m.start()]), "line": i + 1,
                         "src": "\n".join(alt)})
    seen = {}
    for e in exps:
        key = (e["type"], e["tag"], e["code"])
        if key in seen:
            issues.append(f"guide lines {seen[key]} and {e['line']}: two {e['type']} experiments "
                          f"{e['tag']} `{e['code']}`; make the code or the tag differ")
        seen[key] = e["line"]
    return exps, issues


def cheatsheet_rows(text: str) -> list[dict]:
    rows = []
    for l in text.splitlines():
        if not l.lstrip().startswith("|"):
            continue
        cells = [c.strip() for c in re.split(r"(?<!\\)\|", l.strip())[1:-1]]
        if len(cells) < 2:
            continue
        m = ROW_OFF.match(cells[0])
        if m:
            want = [(k.strip(), norm_code(c)) for k, c in re.findall(r"✗\s*([a-z][a-z ]*?)\s*`([^`]*)`", cells[1])]
            tree = [norm_code(t) for t in re.findall(r"✘\s*`([^`]*)`", cells[1])]
            rows.append({"type": "off", "tag": m[1], "code": norm_code(m[2]), "want": want, "tree": tree,
                         "raw": l.strip()})
            continue
        m = ROW_PROBE.match(cells[0])
        if m:
            known = "✓" in cells[1]
            if known == ("✗" in cells[1]):
                rows.append({"type": "bad", "raw": l.strip()})
                continue
            want = [(k.strip(), norm_code(c)) for k, c in re.findall(r"✗\s*([a-z][a-z ]*?)\s*`([^`]*)`", cells[1])]
            tree = [norm_code(t) for t in re.findall(r"✘\s*`([^`]*)`", cells[1])]
            rows.append({"type": "probe", "tag": "", "code": norm_code(m[1]), "known": known, "want": want,
                         "tree": tree, "raw": l.strip()})
    return rows


def match_off(row: dict, errs: list[dict], src_lines: list[str]) -> list[str]:
    def hits(item, e):
        kind, clause = item
        return kind == e["kind"] and any(clause in norm_code(src_lines[n - 1]) for n in e["lines"]
                                         if 0 < n <= len(src_lines))
    out = []
    for item in row["want"]:
        if not any(hits(item, e) for e in errs):
            out.append(f"no `{item[0]}` failure pointing at a line with `{item[1]}`")
    for e in errs:
        if not any(hits(item, e) for item in row["want"]):
            where = ", ".join(f"line {n}: {norm_code(src_lines[n - 1])}" for n in sorted(e["lines"])
                              if 0 < n <= len(src_lines))
            out.append(f"unlisted failure `{e['kind']}` ({e['msg']}) at {where}")
    all_tree = [t for e in errs for t in e["tree"]]
    for t in row["tree"]:
        if not any(t in x for x in all_tree):
            out.append(f"no ✘ `{t}` in the --expand-errors tree")
    return out


def describe(errs: list[dict], src_lines: list[str]) -> str:
    parts = []
    for e in errs:
        where = [norm_code(src_lines[n - 1]) for n in sorted(e["lines"]) if 0 < n <= len(src_lines)]
        parts.append(f"✗ {e['kind']} at " + " / ".join(f"`{w}`" for w in where))
        parts += [f"    ✘ {t}" for t in e["tree"]]
    return "\n      ".join(parts)


def header_of(src: str) -> str:
    out = []
    for l in src.splitlines():
        if not l.startswith("//"):
            break
        out.append(l[2:].strip())
    return "\n".join(out)


def smt_shape_issues(folder: Path, lang) -> list[str]:
    ext = lang.ext
    names = (f"problem{ext}", f"solution{ext}", f"guide{ext}", "cheatsheet.md")
    issues = [f"missing {n}" for n in names if not (folder / n).exists()]
    if issues:
        return issues
    for fn in (f"problem{ext}", f"solution{ext}"):
        src = (folder / fn).read_text()
        issues += header_issues(fn, header_of(src))
        lines = src.splitlines()
        for i, line in enumerate(lines):
            if not check.SPEC_END_RE.match(line):
                continue
            nxt = next((l for l in lines[i + 1:] if l.strip()), "")
            if not nxt.lstrip().startswith("{"):
                continue  # no hole after this spec region
            begin = max(j for j in range(i) if check.SPEC_BEGIN_RE.match(lines[j]))
            decls = SMT_HOLE_DECL[lang.name].findall(check.strip_comments("\n".join(lines[begin:i]), lang))
            name = decls[-1] if decls else "?"
            if not skeleton_before(lines, begin, name):
                issues.append(f"{fn} line {begin + 1}: no `SKELETON · {name}` comment before this spec region")
    return issues


def check_smt_folder(folder: Path, frozen: dict, lang, verbose: bool) -> list[str]:
    rel = relname(folder)
    issues = smt_shape_issues(folder, lang)
    if any(i.startswith("missing ") for i in issues):
        return [f"{rel}: {i}" for i in issues]
    problem = (folder / f"problem{lang.ext}").read_text()
    gfile = folder / f"guide{lang.ext}"
    guide = gfile.read_text()
    pid = re.match(r"([EMH]\d{2,3})_", folder.name)[1]
    issues += guide_name_issues(pid, guide, lang.name)
    issues += link_issues(folder)
    issues += table_issues("cheatsheet.md", (folder / "cheatsheet.md").read_text())
    banned = frozen.get(pid, {}).get("banned") or check.banned_names(problem)
    no_imports = "\n".join("" if IMPORT_LINE.match(l) else l for l in guide.split("\n"))
    issues += [f"guide {h}" for h in check.banned_hits(no_imports, lang, banned)]
    issues += [f"guide uses a forbidden construct: {h}" for h in check.forbidden_hits(guide, lang)]
    issues += spoiler_issues(problem, guide, lang)
    exps, exp_issues = experiments(guide)
    issues += exp_issues
    jobs = [guide] + [e["src"] for e in exps]
    with cf.ThreadPoolExecutor(max_workers=8) as ex:
        results = list(ex.map(lambda s: smt_run(lang.name, s, lang.ext), jobs))
    base_errs, base_out = results[0]
    report = []
    if base_errs:
        issues.append(f"guide does not verify: {describe(base_errs, guide.split(chr(10)))}")
    rows = cheatsheet_rows((folder / "cheatsheet.md").read_text())
    issues += [f"cheatsheet.md row needs exactly one of ✓ / ✗: {r['raw']}" for r in rows if r["type"] == "bad"]
    for e, (errs, _) in zip(exps, results[1:]):
        src_lines = e["src"].split("\n")
        name = (f"off {e['tag']} `{e['code']}`" if e["type"] == "off" else f"probe `{e['code']}`")
        if e["type"] == "off":
            report.append(f"  line {e['line']:>3}  {name}\n      " + (describe(errs, src_lines) or "verifies"))
        else:
            report.append(f"  line {e['line']:>3}  {name}\n      " + ("✓ known" if not errs else describe(errs, src_lines)))
        mine = [r for r in rows if r["type"] == e["type"] and r["code"] == e["code"]
                and (e["type"] == "probe" or r["tag"] == e["tag"])]
        if e["type"] == "off" and not errs:
            issues.append(f"guide line {e['line']}: step {e['tag']} is not needed (the guide still verifies "
                          f"without it), so toggling it teaches nothing")
        if not mine:
            issues.append(f"cheatsheet.md has no row for {name} (guide line {e['line']}); the verifier says: "
                          + (describe(errs, src_lines) if e["type"] == "off" else
                             ("✓ known" if not errs else "✗ unknown")))
            continue
        for r in mine:
            if e["type"] == "probe":
                if r["known"] != (not errs):
                    issues.append(f"cheatsheet.md says {'✓ known' if r['known'] else '✗ unknown'} for {name}, "
                                  f"the verifier says " + ("✓ known" if not errs else describe(errs, src_lines)))
                elif r["want"] or r["tree"]:
                    issues += [f"cheatsheet.md row for {name}: {x}" for x in match_off(r, errs, src_lines)]
            else:
                issues += [f"cheatsheet.md row for {name}: {x}" for x in match_off(r, errs, src_lines)]
    keys = {(e["type"], e["tag"], e["code"]) for e in exps}
    for r in rows:
        if r["type"] in ("off", "probe") and (r["type"], r["tag"], r["code"]) not in keys:
            issues.append(f"cheatsheet.md row matches no experiment in the guide: {r['raw']}")
    head = [f"{rel}: experiments"] + report if verbose else []
    if not issues:
        n_off = sum(e["type"] == "off" for e in exps)
        return head + [f"OK {rel}: {n_off} steps, {len(exps) - n_off} probes"]
    return head + [f"{rel}: {i}" for i in issues]


# ---------------------------------------------------------------- driver

def folders(langs: list, ids: set) -> list[tuple]:
    out = []
    for lang in langs:
        for p in check.problems(lang, solutions=False):
            if p.path.stem == "problem" and (not ids or check.id_key(p.pid) in ids):
                out.append((lang, p.path.parent))
    return out


def verify_file(path: str) -> int:
    lang = check.LANGS[Path(path).suffix.lstrip(".").replace("dfy", "dafny").replace("rs", "verus")]
    r = subprocess.run(smt_cmd(lang.name, path), cwd=ROOT)
    return r.returncode


def main() -> int:
    args = sys.argv[1:]
    if args[:1] == ["--verify"]:
        return verify_file(args[1])
    jobs, verbose = 4, False
    if "-j" in args:
        k = args.index("-j")
        jobs = int(args[k + 1])
        del args[k:k + 2]
    if "-v" in args:
        verbose = True
        args.remove("-v")
    if "--folder" in args:
        todo = []
        for a in args[args.index("--folder") + 1:]:
            f = Path(a).resolve()
            lang = next((l for l in check.LANGS.values() if (f / f"problem{l.ext}").exists()), None)
            if lang is None or not re.match(r"[EMH]\d{2,3}_", f.name):
                print(f"not a problem folder: {a}")
                return 1
            todo.append((lang, f))
    else:
        langs = [check.LANGS[a] for a in args if a in check.LANGS] or list(check.LANGS.values())
        ids = {check.id_key(a) for a in args if a not in check.LANGS}
        todo = folders(langs, ids)
    if not todo:
        print("no matching problem folders")
        return 1
    frozen = {lang.name: check.load_specs(lang) for lang in check.LANGS.values()}

    def one(item):
        lang, f = item
        if lang.name == "lean":
            return check_lean_folder(f, frozen["lean"])
        return check_smt_folder(f, frozen[lang.name], lang, verbose)

    bad = 0
    with cf.ThreadPoolExecutor(max_workers=max(1, jobs)) as ex:
        for lines in ex.map(one, todo):
            for l in lines:
                print(l)
            bad += not lines[-1].startswith("OK ")
    if len(todo) > 1:
        print(f"\n{len(todo) - bad}/{len(todo)} folders OK")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
