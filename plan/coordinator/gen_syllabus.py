"""Generate the per-problem SYLLABUS tables from plan/catalog (BUILD_SPEC §5 B2)."""
import json, re, sys
from pathlib import Path
ROOT = Path(__file__).resolve().parents[2]
CAT = ROOT / "plan/catalog"

def entries(text):
    """{ID: {title, constructs, R}} from '#### ID · Title' blocks."""
    out = {}
    blocks = re.split(r"^#### ", text, flags=re.M)[1:]
    for b in blocks:
        head, _, body = b.partition("\n")
        m = re.match(r"([EMH]\d{3})\s*·\s*(.+)", head.strip())
        if not m: continue
        cons = re.search(r"^- \*\*Constructs:\*\*\s*(.+)$", body, re.M)
        cons = cons[1].strip() if cons else ""
        r = re.search(r"\[(R\d\d)\]", body)
        cons = re.sub(r"\s*\[R\d\d\]", "", cons).replace("|", "\\|")
        out[m[1]] = {"title": re.sub(r"(?<!\\)\|", r"\\|", m[2].strip()), "cons": cons, "R": r[1] if r else ""}
    return out

def topic_table(text):
    rows = []
    for line in text.splitlines():
        c = [x.strip() for x in re.split(r"(?<!\\)\|", line.strip().strip("|"))]
        if len(c) >= 4 and re.match(r"^[EMH]\d{3}$", c[0]) and c[2] in ("easy", "medium", "hard"):
            rows.append((c[0], c[1], c[2]))
    return rows

def old_rows(lang):
    rows = {}
    for line in (ROOT / lang / "SYLLABUS.md").read_text().splitlines():
        c = [x.strip() for x in line.strip().strip("|").split("|")]
        if len(c) >= 5 and re.match(r"^[EMH]\d\d$", c[0]):
            rows[c[0]] = {"title": c[1], "cons": c[2], "R": c[3]}
    return rows

def smt(lang):
    mig = json.loads((ROOT / f"plan/migrate-{lang}.json").read_text())
    old = old_rows(lang)
    o2n = {o: d.split("/")[2] for o, d in mig.items()}
    pilots = {"dafny": "M13", "verus": "M15"}
    status = {o2n[o]: ("OK" if o == pilots[lang] else "S") for o in mig}
    info = {o2n[o]: old[o] for o in mig if o in old}
    idx = (CAT / f"{lang}.md").read_text()
    tour = entries(idx.split("## Easy: tour", 1)[1].split("\n## Topics", 1)[0])
    info.update({k: v for k, v in tour.items() if k not in info})
    topics = []
    for f in sorted((CAT / lang).glob("*.md")):
        t = f.read_text()
        es = entries(t)
        for k, v in es.items():
            if k in info and k in status:   # absorbed: keep the catalog's constructs if richer
                info[k] = {**info[k], "cons": v["cons"] or info[k]["cons"], "R": info[k]["R"] or v["R"]}
            else:
                info.setdefault(k, v)
        topics.append((f.stem, topic_table(t)))
    for k in info:
        status.setdefault(k, "-")
    def row(k):
        i = info[k]
        return f"| {k} | {i['title']} | {i['cons']} | {i['R']} | {status[k]} |"
    H = "| ID | Title | New construct(s) | R | Status |\n|---|---|---|---|---|"
    md = []
    tour_ids = sorted([k for k in info if k[0] == "E" and int(k[1:]) <= max(int(x[1:]) for x in tour)], key=lambda k: int(k[1:]))
    md += [f"## Easy", "", f"### Tour ({tour_ids[0]}–{tour_ids[-1]})", "", H] + [row(k) for k in tour_ids] + [""]
    md += ["### Topic warm-ups", ""]
    for stem, rows in topics:
        ids = [r[0] for r in rows if r[2] == "easy" and r[0] not in tour_ids]
        if ids:
            md += [f"#### {stem}", "", H] + [row(k) for k in ids] + [""]
    for tier in ("medium", "hard"):
        md += [f"## {tier.capitalize()}", ""]
        for stem, rows in topics:
            ids = [r[0] for r in rows if r[2] == tier]
            if ids:
                md += [f"### {stem}", "", H] + [row(k) for k in ids] + [""]
    allids = [k for k in info]
    counts = {t: sum(1 for k in allids if k[0] == t) for t in "EMH"}
    return md, counts, status

def write_smt(lang):
    md, counts, status = smt(lang)
    cur = (ROOT / lang / "SYLLABUS.md").read_text()
    ver = {"dafny": "Dafny 4.11.0", "verus": "Verus 0.2026.09.27.3cf1832"}[lang]
    intro = [f"# {lang.capitalize()} syllabus (author plan + progress tracker)", "",
             f"{ver}. One row per problem, from the v3 catalog (`plan/catalog/{lang}.md`, BUILD_SPEC §5 B2).",
             f"Planned: {counts['E']} easy, {counts['M']} medium, {counts['H']} hard. Each easy problem introduces about one construct, in order;",
             "medium and hard problems are grouped by topic folder. `[Rnn]` = shared problem (DESIGN.md §7).",
             "Status: `-` planned, `S` stub+solution written, `G` guide and cheatsheet written, `OK` everything in",
             "BUILD_SPEC §12 passes.", ""]
    keep = []
    for sec in ("## Conventions (all problems)",):
        if sec in cur:
            keep += [sec + cur.split(sec, 1)[1].split("\n## ", 1)[0].rstrip(), ""]
    tail = []
    m = re.search(r"^## Coverage.*", cur, re.M | re.S)
    if m:
        tail = ["", "<!-- The coverage table below predates v3 and uses the old two-digit IDs (see plan/migrate-%s.json). -->" % lang, m[0].rstrip()]
    (ROOT / lang / "SYLLABUS.md").write_text("\n".join(intro + keep + md + tail) + "\n")
    print(lang, counts, sum(v != "-" for v in status.values()), "built")

def lean():
    cur = (ROOT / "lean/SYLLABUS.md").read_text()
    marker = "\n## v3 topics 11–28: per-problem plan"
    cur = cur.split(marker)[0].rstrip()
    idx = (CAT / "lean.md").read_text()
    add07 = entries(idx.split("## Topic 07 additions", 1)[1].split("\n## Topics", 1)[0])
    H = "| ID | Title | New construct(s) | R | Status |\n|---|---|---|---|---|"
    md = [marker.strip(), "",
          "From the v3 catalog (`plan/catalog/lean.md`, BUILD_SPEC §5 B2). Status: `-` planned, `S` stub+solution",
          "written, `G` guide and cheatsheet written, `OK` everything in BUILD_SPEC §12 passes.", ""]
    md += ["### 07_numerical_analysis (additions)", "", H] + [f"| {k} | {v['title']} | {v['cons'].replace('|','\\|')} | {v['R']} | - |" for k, v in add07.items()] + [""]
    n = len(add07)
    for f in sorted((CAT / "lean").glob("*.md")):
        t = f.read_text(); es = entries(t); rows = topic_table(t)
        md += [f"### {f.stem}", "", H]
        for tier in ("easy", "medium", "hard"):
            for r in rows:
                if r[2] == tier:
                    e = es.get(r[0], {"title": r[1], "cons": "", "R": ""})
                    md.append(f"| {r[0]} | {e['title']} | {e['cons']} | {e['R']} | - |"); n += 1
        md.append("")
    (ROOT / "lean/SYLLABUS.md").write_text(cur + "\n\n" + "\n".join(md))
    print("lean rows", n)

for L in sys.argv[1:]:
    write_smt(L) if L != "lean" else lean()
