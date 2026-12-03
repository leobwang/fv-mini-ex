#!/usr/bin/env python3
"""Renumber or move problems of one language.

Usage: tools/renumber.py <lang> MAPPING.json [--apply]

MAPPING.json: {"OLD_ID": "tier/topic_folder/NEW_ID", ...}, topic "" for easy
(e.g. {"M13": "medium/02_arrays_search_sort_partition/M041", "E07": "easy//E007"}).

Moves, all applied simultaneously (an old ID may be another problem's new ID; moves go through
temporary names) and with `git mv`, so history follows:
  * a problem folder <lang>/<tier>/[<topic>/]OLD_name/ moves as a whole to
    <lang>/<tier>/[<topic>/]NEW_name/;
  * a single-file problem <lang>/<tier>/[<topic>/]OLD_name.<ext> plus its solution
    <lang>/solutions/<tier>/[<topic>/]OLD_name.<ext> becomes the folder NEW_name/ holding
    problem.<ext> and solution.<ext>.

Rewrites, in <lang>/**/*.<ext> and <lang>/**/*.md (skipping .lake/.toolchain), in one pass so a
new ID is never mapped again:
  * every OLD token, matched by (?<![A-Za-z0-9_])OLD(?![0-9]): `E01_name`, `M13Guide` and `E01,`
    match, `E010` does not;
  * repo-relative paths of moved problems (`dafny/medium/M13_prefix_sums/guide.dfy`), and relative
    Markdown links `](…)` whose target moved or whose file moved (the link depth is recomputed);
  * the keys of <lang>/specs.json.
Text inside BEGIN SPEC / END SPEC regions is never rewritten: each skipped hit is printed.
Old-ID hits in DESIGN.md, README.md, plan/ (not the catalog, which cites old IDs on purpose) and
tools/ are printed for fixing by hand.

Without --apply it prints the plan and changes nothing. --apply refuses to run unless
`git status --porcelain` is empty. To undo a bad run: git checkout -- . && git clean -fd <lang>/
"""
from __future__ import annotations

import json
import os
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
EXT = {"lean": ".lean", "dafny": ".dfy", "verus": ".rs"}
TIERS = ("easy", "medium", "hard")
SPEC_BEGIN_RE = re.compile(r"^\s*(?:--|//)\s*BEGIN SPEC\s*$")
SPEC_END_RE = re.compile(r"^\s*(?:--|//)\s*END SPEC\s*$")
ID_RE = re.compile(r"^[EMH]\d{2,3}$")
LINK_RE = re.compile(r"(\]\()([^)\s#]+)((?:#[^)\s]*)?\))")


def git(*args: str) -> str:
    return subprocess.run(["git", *args], cwd=ROOT, check=True, capture_output=True, text=True).stdout


def find_source(lang: str, old: str) -> tuple[str, Path, Path | None]:
    """('folder', dir, None) or ('file', stub, solution) for problem OLD."""
    base = ROOT / lang
    ext = EXT[lang]
    hits = []
    for t in TIERS:
        for pat in (f"{old}_*", f"*/{old}_*"):
            for p in (base / t).glob(pat):
                if p.is_dir() and (p / f"problem{ext}").exists():
                    hits.append(("folder", p, None))
                elif p.is_file() and p.suffix == ext:
                    rel = p.relative_to(base)
                    sol = base / "solutions" / rel
                    hits.append(("file", p, sol if sol.exists() else None))
    if len(hits) != 1:
        sys.exit(f"error: problem {old}: expected one source, found {[str(h[1]) for h in hits]}")
    return hits[0]


def plan_moves(lang: str, mapping: dict[str, str]):
    base = ROOT / lang
    moves = []  # (old_id, new_id, kind, src, sol, dest_folder)
    for old, dest in mapping.items():
        parts = dest.split("/")
        if len(parts) != 3 or parts[0] not in TIERS or not ID_RE.match(parts[2]) or not ID_RE.match(old):
            sys.exit(f"error: bad mapping {old!r}: {dest!r} (want 'tier/topic/NEW_ID', topic '' for easy)")
        tier, topic, new = parts
        if {"E": "easy", "M": "medium", "H": "hard"}[new[0]] != tier:
            sys.exit(f"error: {old} -> {dest}: ID letter does not match the tier")
        kind, src, sol = find_source(lang, old)
        stem = src.name if kind == "folder" else src.stem
        name = new + stem[len(old):]
        folder = base / tier / topic / name if topic else base / tier / name
        moves.append((old, new, kind, src, sol, folder))
    dests = [m[5] for m in moves]
    if len(set(dests)) != len(dests):
        sys.exit("error: two problems map to the same destination")
    news = [m[1] for m in moves]
    if len(set(news)) != len(news):
        sys.exit("error: two problems map to the same new ID")
    moving = {m[3].resolve() for m in moves}
    for d in dests:
        if d.exists() and d.resolve() not in moving:
            sys.exit(f"error: destination exists and is not being moved: {d.relative_to(ROOT)}")
    # a new ID must not collide with a problem that is not being moved
    ext = EXT[lang]
    staying = set()
    for t in TIERS:
        for p in list((base / t).glob("*")) + list((base / t).glob("*/*")):
            m = re.match(r"([EMH]\d{2,3})_", p.name)
            if m and (p.is_dir() and (p / f"problem{ext}").exists() or p.is_file() and p.suffix == ext):
                if m[1] not in mapping:
                    staying.add(m[1])
    clash = sorted(set(news) & staying)
    if clash:
        sys.exit(f"error: new IDs {clash} are already used by problems that do not move")
    return moves


def path_map(lang: str, moves) -> dict[Path, Path]:
    """Old absolute path -> new absolute path, for every file or folder that moves."""
    ext = EXT[lang]
    out: dict[Path, Path] = {}
    for old, new, kind, src, sol, folder in moves:
        if kind == "folder":
            out[src] = folder
        else:
            out[src] = folder / f"problem{ext}"
            if sol:
                out[sol] = folder / f"solution{ext}"
    return out


def map_path(p: Path, pm: dict[Path, Path]) -> Path | None:
    """The new location of p (a moved file, a moved folder, or something inside a moved folder)."""
    if p in pm:
        return pm[p]
    for a, b in pm.items():
        try:
            rest = p.relative_to(a)
        except ValueError:
            continue
        return b / rest
    return None


def spec_mask(src: str, is_code: bool) -> list[bool]:
    """Per line: True if the line is inside (or is a marker of) a spec region."""
    lines = src.split("\n")
    mask, inside = [], False
    for l in lines:
        if is_code and SPEC_BEGIN_RE.match(l):
            inside = True
            mask.append(True)
        elif is_code and SPEC_END_RE.match(l):
            inside = False
            mask.append(True)
        else:
            mask.append(inside)
    return mask


def main() -> None:
    args = [a for a in sys.argv[1:] if a != "--apply"]
    apply = "--apply" in sys.argv
    if len(args) != 2 or args[0] not in EXT:
        sys.exit(__doc__)
    lang, mapfile = args
    mapping = json.loads(Path(mapfile).read_text())
    if not mapping:
        sys.exit("empty mapping")
    base = ROOT / lang
    ext = EXT[lang]
    moves = plan_moves(lang, mapping)
    pm = path_map(lang, moves)
    ids = {m[0]: m[1] for m in moves}

    for old, new, kind, src, sol, folder in moves:
        what = f"{src.relative_to(ROOT)}" + (f" + {sol.relative_to(ROOT)}" if sol else "")
        print(f"{what} -> {folder.relative_to(ROOT)}/")
        if kind == "file" and not sol:
            print(f"  warning: {old} has no solution file")

    tok = re.compile(r"(?<![A-Za-z0-9_])(" + "|".join(map(re.escape, sorted(ids, key=len, reverse=True)))
                     + r")(?![0-9])")
    # repo-relative paths of moved problems, longest first
    rel_pairs = []
    for a, b in pm.items():
        ra, rb = str(a.relative_to(ROOT)), str(b.relative_to(ROOT))
        rel_pairs.append((ra, rb))
    rel_pairs.sort(key=lambda x: len(x[0]), reverse=True)
    rel_re = re.compile("|".join(re.escape(a) + (r"(?=[/\s`'\")\]:,.]|$)") for a, _ in rel_pairs)) if rel_pairs else None
    rel_new = dict(rel_pairs)

    files = [f for f in list(base.rglob(f"*{ext}")) + list(base.rglob("*.md"))
             if ".lake" not in f.parts and ".toolchain" not in f.parts]
    new_text: dict[Path, str] = {}
    skipped = []
    for f in files:
        s = f.read_text()
        is_code = f.suffix == ext
        mask = spec_mask(s, is_code)
        fnew = map_path(f, pm) or f
        out_lines = []
        for ln, (line, in_spec) in enumerate(zip(s.split("\n"), mask), 1):
            if in_spec:
                for m in tok.finditer(line):
                    skipped.append(f"{f.relative_to(ROOT)}:{ln}: {m[1]} (inside a spec region, not rewritten)")
                out_lines.append(line)
                continue
            holds: list[str] = []

            def hold(text: str) -> str:
                holds.append(text)
                return f"\x00{len(holds) - 1}\x00"

            def fix_link(m: re.Match) -> str:
                target = m[2]
                if re.match(r"^[a-z]+:", target) or target.startswith("/"):
                    return m[0]
                old_abs = Path(os.path.normpath(f.parent / target))
                new_abs = map_path(old_abs, pm) or old_abs
                if new_abs == old_abs and fnew == f:
                    return hold(m[0])
                new_rel = os.path.relpath(new_abs, fnew.parent)
                return hold(m[1] + new_rel + m[3])

            line = LINK_RE.sub(fix_link, line)
            if rel_re:
                line = rel_re.sub(lambda m: hold(rel_new[m[0]]), line)
            line = tok.sub(lambda m: ids[m[1]], line)
            line = re.sub(r"\x00(\d+)\x00", lambda m: holds[int(m[1])], line)
            out_lines.append(line)
        t = "\n".join(out_lines)
        if t != s:
            new_text[f] = t

    specs_path = base / "specs.json"
    specs = json.loads(specs_path.read_text()) if specs_path.exists() else {}
    new_specs = {ids.get(k, k): v for k, v in specs.items()}
    if len(new_specs) != len(specs):
        sys.exit("error: renaming specs.json keys would merge two entries")

    print(f"\nwould rewrite {len(new_text)} files in {lang}/; specs.json keys renamed: "
          f"{sum(k in ids for k in specs)}")
    for s in skipped:
        print("skipped:", s)
    outside = [ROOT / "DESIGN.md", ROOT / "README.md"] + sorted((ROOT / "plan").rglob("*")) + \
        sorted((ROOT / "tools").glob("*"))
    for f in outside:
        if not f.is_file() or f.suffix not in (".md", ".py", ".json", ".sh", "") or "__pycache__" in f.parts:
            continue
        if f.name.startswith("migrate-") or "catalog" in f.parts or f.name == "renumber.py":
            continue  # the catalog cites old IDs on purpose ("was M19")
        try:
            lines = f.read_text().split("\n")
        except UnicodeDecodeError:
            continue
        for ln, line in enumerate(lines, 1):
            if tok.search(line):
                print(f"outside {lang}/: {f.relative_to(ROOT)}:{ln}: {line.strip()[:160]}")
    if not apply:
        print("\n(dry run: nothing changed; add --apply)")
        return

    if git("status", "--porcelain").strip():
        sys.exit("error: --apply needs a clean working tree (git status --porcelain is not empty)")
    # 1. move everything to temporary names, 2. to the final names
    tmps = []
    for k, (old, new, kind, src, sol, folder) in enumerate(moves):
        tmp = base / f".renumber-tmp-{k}"
        if kind == "folder":
            git("mv", str(src), str(tmp))
        else:
            tmp.mkdir()
            git("mv", str(src), str(tmp / f"problem{ext}"))
            if sol:
                git("mv", str(sol), str(tmp / f"solution{ext}"))
        tmps.append((tmp, folder))
    for tmp, folder in tmps:
        folder.parent.mkdir(parents=True, exist_ok=True)
        git("mv", str(tmp), str(folder))
        if tmp.exists():
            tmp.rmdir()
    for f, t in new_text.items():
        (map_path(f, pm) or f).write_text(t)
    if specs:
        specs_path.write_text(json.dumps(new_specs, indent=1, sort_keys=True) + "\n")
    # remove tier/topic folders left empty
    for d in sorted([p for p in base.rglob("*") if p.is_dir()], key=lambda p: -len(p.parts)):
        if ".lake" in d.parts or ".toolchain" in d.parts:
            continue
        if not any(d.iterdir()):
            d.rmdir()
    print(f"moved {len(moves)} problems, rewrote {len(new_text)} files")


if __name__ == "__main__":
    main()
