"""densify_docs.py <lang> <dropped easy ID> <mapping.json>: after tools/renumber.py closed the gap left by a
dropped problem, bring the catalog in line: remove the dropped entry from its topic file, shift the IDs in
plan/catalog/<lang>/*.md and in that language's column of shared.md, and log it. The change log and the
integration notes in plan/catalog/<lang>.md keep the IDs of their day."""
import json, re, sys
from datetime import date
from pathlib import Path
R = Path(__file__).resolve().parents[2]
lang, gone, mapf = sys.argv[1:4]
ids = {o: d.split("/")[2] for o, d in json.loads(Path(mapf).read_text()).items()}
tok = re.compile(r"(?<![A-Za-z0-9_])(" + "|".join(ids) + r")(?![0-9])")
sub = lambda s: tok.sub(lambda m: ids[m[1]], s)
for f in sorted((R / f"plan/catalog/{lang}").glob("*.md")):
    s = f.read_text(); n = s
    n = re.sub(rf"^\| {gone} \|.*\n", "", n, flags=re.M)
    n = re.sub(rf"^#### {gone} · .*?(?=^#{{2,4}} |^\*\*[A-Z]|\Z)", "", n, flags=re.M | re.S)
    for l in n.split("\n"):
        if re.search(rf"\b{gone}\b", l): print("LEFT:", f.name, l[:200])
    n = sub(n)
    if n != s: f.write_text(n); print("rewrote", f.name, len(tok.findall(s)))
p = R / "plan/catalog/shared.md"; L = p.read_text().split("\n"); col = {"lean": 5, "dafny": 6, "verus": 7}[lang]
for i, l in enumerate(L):
    if re.match(r"\| R\d+ \|", l):
        c = re.split(r"(?<!\\)\|", l); c[col] = sub(c[col]); L[i] = "|".join(c)
p.write_text("\n".join(L))
p = R / f"plan/catalog/{lang}.md"; t = p.read_text()
i = t.find("\n## Easy: tour"); j = t.find("\n## ", i + 5) if i >= 0 else -1
if i >= 0 and gone in re.findall(r"^#### (\w+) ·", t[i:j], re.M):  # the gap is in the tour: its entries live here
    n = re.sub(rf"^\| {gone} \|.*\n", "", t[i:j], flags=re.M)
    n = re.sub(rf"^#### {gone} · .*?(?=^#{{2,4}} |\Z)", "", n, flags=re.M | re.S)
    for l in n.split("\n"):
        if re.search(rf"\b{gone}\b", l): print("LEFT:", p.name, l[:300])
    p.write_text(t[:i] + sub(n) + t[j:])
L = p.read_text().split("\n")
i = max(k for k, l in enumerate(L) if l.startswith("| 20")); a, b = min(ids), max(ids)
L.insert(i + 1, f"| {date.today().isoformat()} | {a}–{b} | renumbered | Densify pass (BUILD_SPEC §3.2): {gone} was dropped, so {a}–{b} became {ids[a]}–{ids[b]}. Log rows above and the integration notes use the old numbers. |")
p.write_text("\n".join(L))
