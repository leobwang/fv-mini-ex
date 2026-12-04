"""put_conventions.py <catalog topic file> <conventions.md> : replace the placeholder comment with a Topic conventions section."""
import sys
from pathlib import Path
p = Path(sys.argv[1]); conv = Path(sys.argv[2]).read_text().strip()
import re
conv = re.sub(r"^#+\s*Topic conventions\s*\n+", "", conv)
s = p.read_text()
ph = "<!-- Topic conventions: written by the topic pilot (BUILD_SPEC §8.1) -->"
if not conv.lstrip("*# ").lower().startswith("topic conventions"):
    conv = "**Topic conventions** (written by the topic pilot, BUILD_SPEC §8.1)\n\n" + conv
block = "## Topic conventions\n\n" + conv + "\n"
assert ph in s, "placeholder missing"
p.write_text(s.replace(ph, block, 1))
print("conventions written to", p)
