"""topic_state.py <lang> <NN_topic> <scratch dir> <runId>[,<runId>...] [--limit N] [--output FILE] [--ids ID,ID...]
Rebuild every problem's build state from the workflow journals of all runs of one topic, so a run that
stopped (usage limit, restart) continues at the first unfinished stage instead of redoing finished ones.
(resumeFromRunId replays only the calls before the first unfinished one and reruns everything after it.)
Prints the build-topic args: unfinished entries only, each with `have` = its finished stages; review and
learner reports go to files in the scratch dir. With --output, also writes a merged result in the shape
process_topic.py reads. --ids keeps
only these problems (shared-row problems added to a topic that is already done; their run may span topics).
Exit code 0: every problem finished; 3: some are not (the args list them)."""
import glob, json, re, subprocess, sys
from pathlib import Path
S = Path(__file__).resolve().parent
lang, topic, scratch, runs = sys.argv[1:5]
opt = lambda n, d: sys.argv[sys.argv.index(n) + 1] if n in sys.argv else d
scratch = Path(scratch) / f"state-{lang}-{topic}"; scratch.mkdir(parents=True, exist_ok=True)
info = json.loads(subprocess.check_output(["python3", str(S / "topic_entries.py"), lang, topic], text=True))
if "--ids" in sys.argv:
    only = set(opt("--ids", "").split(","))
    info["entries"] = [e for e in info["entries"] if e["id"] in only]
    if len(info["entries"]) != len(only): sys.exit(f"not in the catalog file: {sorted(only - {e['id'] for e in info['entries']})}")
ev, conventions = {}, None
for r in [x for x in runs.split(",") if x]:
    js = glob.glob(str(Path.home() / f".claude/projects/*/*/subagents/workflows/{r}/journal.jsonl"))
    if len(js) != 1: sys.exit(f"journal of {r}: found {len(js)}")
    lines = [json.loads(l) for l in open(js[0])]
    res = {l["agentId"]: l["result"] for l in lines if l["type"] == "result"}
    for l in lines:
        if l["type"] != "started" or not res.get(l["agentId"]): continue
        if l["label"] == "conventions": conventions = res[l["agentId"]]; continue
        kind, pid = l["label"].split(" ")
        ev.setdefault(pid, []).append((kind, res[l["agentId"]]))
def issues(v): return "\n".join(f"{i + 1}. [{f['severity']}] {f['text']}" for i, f in enumerate(v["findings"]))
def report(v): return (f"solved={v['solved']}, verifier runs={v['verifier_runs']}, hints used: {v['hints_used']}\nMisleading or wrong:"
                       + "".join(f"\n{i + 1}. {m}" for i, m in enumerate(v["misleading"])) + f"\nMissing: {v['missing']}\n")
todo, rows, summary = [], [], []
for e in info["entries"]:
    E, tier = ev.get(e["id"], []), e["tier"]
    last = lambda k, after=-1: max((i for i, (x, _) in enumerate(E) if x == k and i > after), default=-1)
    w = last("write"); rv = last("review"); fx = last("fix", rv)
    ln = last("learner", max(rv, last("fix"))); fl = last("fix-learner", ln)
    W = [v for k, v in E if k in ("write", "fix", "fix-learner")]
    dropped = bool(W) and W[-1]["status"] == "drop"
    pilot_med = tier == "medium" and any(k == "learner" for k, _ in E)
    L = E[ln][1] if ln >= 0 else None
    need_fl = bool(L) and bool(L["misleading"] or not L["solved"] or L["verifier_runs"] > 40)
    have = {"write": w >= 0}
    if tier != "easy" and rv >= 0:
        p = scratch / f"{e['id']}-review.txt"; p.write_text(issues(E[rv][1]) + "\n")
        have |= {"review": str(p), "findings": len(E[rv][1]["findings"]), "fix": fx >= 0}
    if L:
        p = scratch / f"{e['id']}-learner.txt"; p.write_text(report(L))
        have |= {"learner": str(p), "needFix": need_fl, "learnerFix": fl >= 0}
    # The last writer pass did not finish its own checks: redo that stage, with its notes as the task.
    if W and not dropped and not W[-1]["all_pass"]:
        k = [k for k, _ in E if k in ("write", "fix", "fix-learner")][-1]
        if k == "write": have = {"write": False}; w = -1
        else:
            stage, file = ("fix", "review") if k == "fix" else ("learnerFix", "learner")
            have[stage] = False
            if k == "fix-learner": have["needFix"] = need_fl = True
            with open(have[file], "a") as f: f.write("\nAn earlier fix pass addressed the points above but stopped before it finished. Check what it did, then do what is pending. Its notes:\n" + W[-1]["notes"] + "\n")
    rev_ok = tier == "easy" or (rv >= 0 and (fx >= 0 or not E[rv][1]["findings"]))
    lrn_ok = (tier != "hard" and not pilot_med) or (bool(L) and (fl >= 0 or not need_fl))
    done = dropped or (w >= 0 and W[-1]["all_pass"] and rev_ok and lrn_ok)
    item = {k: e[k] for k in ("id", "title", "slug", "tier", "time")}
    if not done: todo.append(item | {"have": have} if have["write"] else item)
    summary.append(f"{e['id']}:{'done' if done else ','.join(k for k in ('write', 'fix', 'learnerFix') if have.get(k)) or 'none'}")
    if W:
        rows.append({"id": e["id"], "tier": tier, "folder": f"{lang}/easy/{e['id']}_{e['slug']}" if tier == "easy" else f"{lang}/{tier}/{topic}/{e['id']}_{e['slug']}",
                     "status": "drop" if dropped else "reshaped" if any(v["status"] == "reshaped" for v in W) else W[-1]["status"],
                     "all_pass": W[-1]["all_pass"], "shared_tag": next((v.get("shared_tag") for v in W if v.get("shared_tag")), ""),
                     "changes": list(dict.fromkeys(c for v in W for c in v["changes"])), "effects": list(dict.fromkeys(c for v in W for c in v["effects_needed"])),
                     "review": E[rv][1]["findings"] if rv >= 0 else None, "learner": L, "notes": " | ".join(v["notes"] for v in W if v["notes"])})
print(" ".join(summary), file=sys.stderr)
args = {"lang": lang, "topic": topic, "catalog": info["catalog"], "limit": int(opt("--limit", 6 if lang == "lean" else 8)), "scratch": str(scratch.parent), "entries": todo}
if conventions:
    p = scratch / "conventions.md"; p.write_text(conventions); args["conventionsFile"] = str(p)
if "--output" in sys.argv: Path(opt("--output", "")).write_text(json.dumps({"result": {"conventions": conventions, "results": rows}}))
print(json.dumps(args, separators=(",", ":"), ensure_ascii=False))
sys.exit(3 if todo else 0)
