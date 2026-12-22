"""Print the build-topic workflow args for one catalog topic file: entries with id, tier, title, slug, time."""
import json, re, sys
from pathlib import Path
ROOT = Path(__file__).resolve().parents[2]
lang, stem = sys.argv[1], sys.argv[2]
f = ROOT / f"plan/catalog/{lang}/{stem}.md"
if f.exists(): t = f.read_text()
else:  # Lean topic 07 predates v3: its two additions are a section of the index file
    f = ROOT / f"plan/catalog/{lang}.md"
    t = f.read_text().split(f"## Topic {stem[:2]} additions", 1)[1].split("\n## ", 1)[0]
ents = []
for b in re.split(r"^#### ", t, flags=re.M)[1:]:
    head, _, body = b.partition("\n")
    m = re.match(r"([EMH]\d{3})\s*·\s*(.+)", head.strip())
    if not m: continue
    m2 = re.search(r"^`([a-z0-9_]+)`\s*·\s*(easy|medium|hard)\s*·\s*([^,\n]+)(?:,\s*was\s+(\S+))?", body.strip(), re.M)
    if not m2: print("no slug line for", m[1], file=sys.stderr); continue
    ents.append({"id": m[1], "title": m[2].strip(), "slug": m2[1], "tier": m2[2], "time": m2[3].strip(), "was": m2[4] or ""})
conv = "Topic conventions" in t.split("**Scope:**")[0] and "<!-- Topic conventions: written by the topic pilot" not in t.split("**Scope:**")[0]
exists = []
ext = {"lean": ".lean", "dafny": ".dfy", "verus": ".rs"}[lang]
for e in ents:
    hits = list((ROOT / lang).glob(f"*/{e['id']}_*/problem{ext}")) + list((ROOT / lang).glob(f"*/*/{e['id']}_*/problem{ext}"))
    e["exists"] = bool(hits)
out = {"lang": lang, "topic": stem, "catalog": str(f.relative_to(ROOT)), "has_conventions": conv, "entries": ents}
print(json.dumps(out))
print(len(ents), sum(e['exists'] for e in ents), file=sys.stderr)
