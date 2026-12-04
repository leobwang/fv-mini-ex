"""set_status.py <lang> <STATUS> ID... : set the Status column of SYLLABUS rows."""
import re, sys
from pathlib import Path
lang, st, *ids = sys.argv[1:]
p = Path(__file__).resolve().parents[2] / Path(f"{lang}/SYLLABUS.md")
lines = p.read_text().split("\n"); hit = set()
for i, l in enumerate(lines):
    m = re.match(r"^\| ([EMH]\d{3}) \|", l)
    if m and m[1] in ids:
        cells = re.split(r"(?<!\\)\|", l)
        cells[-2] = f" {st} "
        lines[i] = "|".join(cells); hit.add(m[1])
p.write_text("\n".join(lines))
missing = set(ids) - hit
print(f"{lang}: set {len(hit)} to {st}" + (f"; not found: {sorted(missing)}" if missing else ""))
