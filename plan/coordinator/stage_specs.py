from pathlib import Path
"""stage_specs.py <lang> ID... : stage <lang>/specs.json = HEAD's version + the working-tree entries of these IDs
(and removal of IDs given as -ID). Leaves the working-tree file untouched."""
import json, subprocess, sys
lang, *ids = sys.argv[1:]
R = str(Path(__file__).resolve().parents[2])
path = f"{lang}/specs.json"
head = json.loads(subprocess.run(["git", "show", f"HEAD:{path}"], cwd=R, capture_output=True, text=True, check=True).stdout)
work = json.load(open(f"{R}/{path}"))
for i in ids:
    if i.startswith("-"):
        head.pop(i[1:], None)
    else:
        head[i] = work[i]
blob = json.dumps(head, indent=1, sort_keys=True) + "\n"
h = subprocess.run(["git", "hash-object", "-w", "--stdin"], cwd=R, input=blob, capture_output=True, text=True, check=True).stdout.strip()
subprocess.run(["git", "update-index", "--cacheinfo", f"100644,{h},{path}"], cwd=R, check=True)
print(f"staged {path}: {len(ids)} entries updated ({len(head)} total)")
