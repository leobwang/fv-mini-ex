"""process_topic.py <merged output from topic_state.py --output> [--commit] [--only ID[,ID...] [ID...]]
Summarize a build-topic workflow result, rerun the §12 checks for every built ID, and (with --commit,
only if every check passes) write the topic conventions and change-log rows, check that SYLLABUS.md has a row per ID, stage the
folders + only these specs.json keys, and commit."""
import json, os, re, subprocess, sys
from datetime import date
from pathlib import Path
R = Path(__file__).resolve().parents[2]
S = Path(__file__).resolve().parent  # the other coordinator scripts
out = json.load(open(sys.argv[1]))
res = out["result"]; commit = "--commit" in sys.argv
only = None
if "--only" in sys.argv:
    k = sys.argv.index("--only") + 1
    only = set()
    while k < len(sys.argv) and re.fullmatch(r"[EMH]\d{3}(,[EMH]\d{3})*", sys.argv[k]):
        only |= set(sys.argv[k].split(",")); k += 1
    if not only:
        sys.exit("--only needs IDs (comma- or space-separated)")
# args are not in the output: infer lang/topic from the folders of the WHOLE run (an --only subset
# may hold only easy problems, which sit outside the topic folder)
allrows = res["results"]
rows = allrows if only is None else [r for r in allrows if r["id"] in only]
if only is not None and len(rows) != len(only):
    sys.exit(f"--only IDs not in this run: {sorted(only - {r['id'] for r in rows})}")
lang = allrows[0]["folder"].split("/")[0]
topics = {r["folder"].split("/")[2] for r in allrows if r["tier"] != "easy"}
topic = sorted(topics)[0] if topics else "00_tour"
built = [r for r in rows if r["status"] != "drop" and (R / r["folder"] / "problem.dfy").exists() | (R / r["folder"] / "problem.rs").exists() | (R / r["folder"] / "problem.lean").exists()]
dropped = [r for r in rows if r["status"] == "drop"]
missing = [r for r in rows if r["status"] != "drop" and r not in built]
print(f"{lang} {topic}: built {len(built)}, dropped {[r['id'] for r in dropped]}, missing {[r['id'] for r in missing]}")
for r in rows:
    rv = r.get("review") or []; sev = {}
    for f in rv: sev[f["severity"]] = sev.get(f["severity"], 0) + 1
    ln = r.get("learner") or {}
    print(f"  {r['id']} {r['status']:9} pass={r['all_pass']} review={sev} learner={ln.get('solved')},{ln.get('verifier_runs')}")
ids = [r["id"] for r in built]
def run(*a, **k): return subprocess.run(a, cwd=R, capture_output=True, text=True, **k)
# The four checks do not depend on each other: run them at the same time, sharing the cores.
from concurrent.futures import ThreadPoolExecutor
def roomy():  # enough free memory and cores for a second Lean process per check?
    avail = int(re.search(r"MemAvailable:\s+(\d+)", Path("/proc/meminfo").read_text())[1]) / 2**20
    return avail >= 60 and os.getloadavg()[0] < os.cpu_count()
# x4 checks; agents and other jobs share the machine
jobs = "4" if lang != "lean" else "2" if roomy() else "1"
print(f"checks: 4 at a time, -j {jobs} each")
with ThreadPoolExecutor(4) as ex:
    fs = [ex.submit(run, "./check", *f, "-j", jobs, lang, *ids) for f in ((), ("--stubs",), ("--solutions",))]
    fs.append(ex.submit(run, "python3", "tools/guide_sync.py", "-j", jobs, lang, *ids))
    t, st, so, gs = (f.result().stdout for f in fs)
bad = []
for r in built:
    f = r["folder"]
    ok = (f"TODO  {f}/problem" in t, f"PASS  {f}/problem" in st, f"PASS  {f}/solution" in so, f"OK {f}:" in gs or f"OK {f}\n" in gs)
    if not all(ok): bad.append((r["id"], ok))
print("§12 failures:", bad)
if bad:
    print(gs[-3000:] if any(not o[3] for _, o in bad) else "")
if not commit or bad:
    sys.exit(1 if bad else 0)
cat = R / f"plan/catalog/{lang}/{topic}.md"
if res.get("conventions") and cat.exists() and "<!-- Topic conventions" in cat.read_text():
    (S / "conv.md").write_text(res["conventions"])
    run("python3", str(S / "put_conventions.py"), str(cat), str(S / "conv.md"), check=True)
    (S / "conv.md").unlink()  # temporary; never commit it
def cell(x): return re.sub(r"\s+", " ", x).replace("|", "\\|")[:260]
cl = []
for r in rows:
    if r["status"] in ("drop", "reshaped") and r.get("changes"):
        cl.append(f"{r['id']}|{'dropped' if r['status']=='drop' else 'reshaped'}|{cell(r['changes'][0])}")
if cl:
    p = R / f"plan/catalog/{lang}.md"; s = p.read_text().rstrip("\n").split("\n")
    i = max(k for k, l in enumerate(s) if l.startswith("| 20"))
    existing = "\n".join(s)
    add = [f"| {date.today().isoformat()} | {c.split('|',2)[0]} | {c.split('|',2)[1]} | {c.split('|',2)[2]} |" for c in cl]
    add = [a for a in add if a.split(" | ", 1)[1] not in existing]  # skip rows already logged (same ID and text)
    s[i + 1:i + 1] = add
    p.write_text("\n".join(s) + "\n")
syl = R / f"{lang}/SYLLABUS.md"; s = syl.read_text()
s = "\n".join(l for l in s.split("\n") if not any(l.startswith(f"| {d['id']} |") for d in dropped))
syl.write_text(s)
noted = set(re.findall(r"^\| ([EMH]\d{3}) \|", s, re.M))
if set(ids) - noted: sys.exit(f"add a row to {lang}/SYLLABUS.md first: {sorted(set(ids) - noted)}")
run("git", "add", *[r["folder"] for r in built], str(syl.relative_to(R)), f"plan/catalog/{lang}.md", f"plan/catalog/{lang}/{topic}.md" if cat.exists() else f"plan/catalog/{lang}.md", check=True)
run("python3", str(S / "stage_specs.py"), lang, *ids, check=True)
learn = [f"{r['id']} {r['learner']['verifier_runs']}" for r in rows if r.get("learner")]
msg = (f"{lang} {topic}: {', '.join(ids)} (new{', part of the topic' if only is not None else ''})\n\n"
       f"Built by writer agents; every medium/hard had an adversarial worktree review and a fix pass,"
       f" every hard a learner run (verifier runs: {', '.join(learn) or 'n/a'}).\n"
       + (f"Dropped: {', '.join(d['id'] for d in dropped)} (see the catalog change log).\n" if dropped else "")
       + "All §12 checks rerun by the coordinator.\n\nCo-Authored-By: Claude Opus 5.6 <noreply@anthropic.com>")
c = run("git", "commit", "-q", "-m", msg)
print(c.stdout, c.stderr, run("git", "log", "--oneline", "-1").stdout)
