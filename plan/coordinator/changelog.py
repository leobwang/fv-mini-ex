"""changelog.py <lang> 'ENTRY|CHANGE|REASON' ... : append rows to plan/catalog/<lang>.md's change log."""
import sys
from pathlib import Path
lang, *rows = sys.argv[1:]
p = Path(__file__).resolve().parents[2] / Path(f"plan/catalog/{lang}.md")
s = p.read_text().rstrip("\n").split("\n")
add = [f"| 2026-12-02 | {r.split('|')[0]} | {r.split('|')[1]} | {r.split('|')[2]} |" for r in rows]
# rows go at the end of the change-log table (the file ends with it)
i = max(k for k, l in enumerate(s) if l.startswith("| 20"))
s[i + 1:i + 1] = add
p.write_text("\n".join(s) + "\n")
print(f"added {len(add)} rows to {p.name}")
