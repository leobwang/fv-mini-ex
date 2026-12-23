"""One-shot (used 2026-12-22): its SYLLABUS rows have the old five columns; adapt step 3 before using it again.
add_entries.py <entries.json> : insert drafted catalog entries (shared-row NEW problems) everywhere they belong.
entries.json: [{"set": "<lang>-x", "entries": [{row, id, topic (two digits), title, slug, tier, time, body}]}].
Writes the topic file (table row + entry), shared.md (the NEW cell), <lang>/SYLLABUS.md and the change log."""
import json, re, sys
from datetime import date
from pathlib import Path
R = Path(__file__).resolve().parents[2]
D = date.today().isoformat()
esc = lambda s: re.sub(r"(?<!\\)\|", r"\\|", s)
shared = (R / "plan/catalog/shared.md").read_text().split("\n")
for st in json.loads(Path(sys.argv[1]).read_text()):
    lang = st["set"].split("-")[0]
    for e in st["entries"]:
        pid, tier, key = e["id"], e["tier"], f"{e['topic']}/{e['slug']}"
        # 1. topic file
        hits = list((R / f"plan/catalog/{lang}").glob(f"{e['topic']}_*.md"))
        if len(hits) != 1: sys.exit(f"{lang} {pid}: topic files {hits}")
        f = hits[0]; t = f.read_text(); topic = f.stem
        if f"#### {pid} " in t: print("already there", lang, pid); continue
        L = t.split("\n")
        rows = [i for i, l in enumerate(L) if re.match(r"\| [EMH]\d{3} \|", l)]
        same = [i for i in rows if L[i][2] == pid[0]] or rows
        head = next(i for i, l in enumerate(L) if l.startswith("| ID | Title |"))
        L.insert((same[-1] if same else head + 1) + 1, f"| {pid} | {esc(e['title'])} | {tier} | {e['time']} |  |")
        ents = [i for i, l in enumerate(L) if re.match(r"#### [EMH]\d{3} ", l)]
        same = [i for i in ents if L[i][5] == pid[0]] or ents
        block = [f"#### {pid} · {e['title']}", "", f"`{e['slug']}` · {tier} · {e['time']}", "", e["body"].strip(), ""]
        if same:   # after the last entry of the same tier: the next line that starts something new
            j = next((i for i in range(same[-1] + 1, len(L)) if re.match(r"#{2,4} |\*\*[A-Z]", L[i])), len(L))
            L[j:j] = block
        else: L += [""] + block
        f.write_text("\n".join(L))
        # 2. shared.md
        col = {"lean": 5, "dafny": 6, "verus": 7}[lang]; n = 0
        for i, l in enumerate(shared):
            if l.startswith(f"| {e['row']} |"):
                c = re.split(r"(?<!\\)\|", l)
                if not c[col].strip().startswith("NEW"): sys.exit(f"{lang} {pid}: {e['row']} is not NEW: {c[col]}")
                c[col] = f" {pid} `{key}` "; shared[i] = "|".join(c); n += 1
        if n != 1: sys.exit(f"{e['row']}: {n} rows")
        # 3. syllabus
        p = R / lang / "SYLLABUS.md"; s = p.read_text().split("\n")
        cons = re.search(r"^- \*\*Constructs:\*\*\s*(.+)$", e["body"], re.M)
        cons = re.sub(r"\s*`?\[R\d\d\]`?\.?", "", cons[1]).strip() if cons else ""
        row = f"| {pid} | {esc(e['title'])} | {esc(cons)} | {e['row']} | - |"
        a = 0 if lang == "lean" else s.index(f"## {tier.capitalize()}")
        title = f"### {topic}" if any(l == f"### {topic}" for l in s) else f"### {topic} (additions)"
        if title not in s[a:]:
            k = s.index("### 07_numerical_analysis (additions)")
            s[k:k] = [title, "", "| ID | Title | New construct(s) | R | Status |", "|---|---|---|---|---|", ""]
        k = s.index(title, a)
        j = next(i for i in range(k + 1, len(s)) if s[i].startswith("|---"))
        while j + 1 < len(s) and s[j + 1].startswith("|"): j += 1
        s.insert(j + 1, row); p.write_text("\n".join(s))
        # 4. change log
        p = R / f"plan/catalog/{lang}.md"; s = p.read_text().split("\n")
        i = max(k for k, l in enumerate(s) if l.startswith("| 20"))
        s.insert(i + 1, f"| {D} | {pid} | added | Shared row {e['row']} (`NEW:` in shared.md): `{topic}/{e['slug']}`. Supersedes any earlier note that dropped this problem or put it out of scope. |")
        p.write_text("\n".join(s))
        print("added", lang, pid, topic, e["slug"])
(R / "plan/catalog/shared.md").write_text("\n".join(shared))
