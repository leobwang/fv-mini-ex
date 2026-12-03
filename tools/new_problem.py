#!/usr/bin/env python3
"""Create an empty problem folder in the DESIGN §12/§13 format.

Usage: tools/new_problem.py <lang> <tier> <topic> <ID> <snake_name> [--title "Title"]
  topic is "" (or "-") for easy problems, which sit flat in <lang>/easy/.

Writes problem.<ext>, solution.<ext>, guide.<ext> and cheatsheet.md with the format of the pilots
(dafny M020, verus M037) and the Lean example (M126): the header layout, the GUIDE block, the guide's
HOW TO USE header and the cheatsheet's section headings, with no content. Refuses to overwrite.
"""
from __future__ import annotations

import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
EXT = {"lean": ".lean", "dafny": ".dfy", "verus": ".rs"}

SMT_HEADER = """// {id} | {title} | TIME | TAGS
// GOAL
//   …
//
// GUIDE
//   Entries R1–Rn: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     {guide:<14} {run}
//   The {what} below has a SKELETON: the order in which those entries are used.
"""
SMT_BODY = {
    "dafny": """
/* SKELETON · NAME
  1. …                                                                                        R1
  Checkpoints. Without the R1 step: "…" (measure on the solution; never guess).
*/

// BEGIN SPEC
method NAME()
// END SPEC
{
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. …
H2. …
H3. …
*/
""",
    "verus": """
use vstd::prelude::*;

verus! {

/* SKELETON · NAME
  1. …                                                                                        R1
  Checkpoints. Without the R1 step: "…" (measure on the solution; never guess).
*/
// BEGIN SPEC
fn NAME()
// END SPEC
{
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. …
H2. …
H3. …
*/
""",
}
SMT_GUIDE = {
    "dafny": """/* Guide for {id} ({title}).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file {path}/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny {id}` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's.
Assumed: Dafny basics (methods, `requires`/`ensures`, `while` loops, arrays, sequences and slices).
*/
module {id}Guide {{

  // ---- the guide's own objects -------------------------------------------------------------

  // ==== Part R ===============================================================================

  // ==== Part W ===============================================================================
}}
""",
    "verus": """/* Guide for {id} ({title}).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment. Verus checks saved files: keep the
  "Watch Verus" task running (or press Cmd+Shift+B) and errors show in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/) and save:
    the error that the step fixes appears. cheatsheet.md lists, for every step, the error you
    should see.
  - A line starting `// ? ` is a probe: uncomment it and save. A probe `assert(F);` asks "do you know
    F here?" (it verifies: yes; it fails: not yet). Other probes are broken alternatives that show
    an error on purpose.
  - When a postcondition or overflow check fails, the ✔/✘ tree under the error (--expand-errors)
    shows which part the verifier could not prove.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file {path}/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus {id}` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's.
Assumed: Verus basics (fn, requires/ensures, while loops with invariants, u32/u64, Vec and v@,
spec fn, proof fn).
*/
use vstd::prelude::*;

verus! {{

// ---- the guide's own objects ---------------------------------------------------------------

// ==== Part R ==================================================================================

// ==== Part W ==================================================================================

}} // verus!
""",
}
LEAN_PROBLEM = """/- {id} | {title} | TIME | TAGS
GOAL
  …

GUIDE
  Entries R1–Rn: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/

namespace {id}

/- SKELETON · NAME
  1. …                                                                                        R1
-/
-- BEGIN SPEC
theorem NAME : True :=
-- END SPEC
  sorry

end {id}

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. …
H2. …
H3. …
-/
"""
LEAN_GUIDE = """/- Guide for {id} ({title}).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's.
Assumed: Lean basics.
-/

namespace {id}Guide

/-! # Part R · Reference entries -/

/-! # Part W · Worked combinations -/

end {id}Guide
"""
CHEAT_HEAD = {
    "lean": ("Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is\nexample **Rn** there. "
             "Put the cursor after each tactic to see the same before and after states in the\ninfoview. "
             "Generic tactics are in [`TACTIC_STATES.md`]({up}TACTIC_STATES.md).",
             "## Reading the goals\n\n| You see | It means |\n|---|---|\n"),
    "dafny": ("Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its\n"
              "step and watch the same errors appear. Generic annotations are in\n"
              "[`ANNOTATION_EFFECTS.md`]({up}ANNOTATION_EFFECTS.md).",
              "## Reading the verifier output\n\n| Dafny says | It means | Usual fix |\n|---|---|---|\n"),
    "verus": ("Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its\n"
              "step, save, and watch the same errors appear. Generic annotations are in\n"
              "[`ANNOTATION_EFFECTS.md`]({up}ANNOTATION_EFFECTS.md).",
              "## Reading the verifier output\n\n| Verus says | It means | Usual fix |\n|---|---|---|\n"),
}
CHEAT = """# {id} · {title}: cheatsheet

Exercise: [`problem{ext}`](problem{ext}).
{head}

**Assumed:** … **New here:** …

## How to read an entry

…

{goals}
---

## Part 1 · `NAME`

Statement: …

## Traps

- …

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
"""


def main() -> None:
    args = sys.argv[1:]
    title = None
    if "--title" in args:
        k = args.index("--title")
        title = args[k + 1]
        del args[k:k + 2]
    if len(args) != 5 or args[0] not in EXT or args[1] not in ("easy", "medium", "hard"):
        sys.exit(__doc__)
    lang, tier, topic, pid, name = args
    topic = "" if topic in ("", "-") else topic
    if not re.fullmatch(r"[EMH]\d{3}", pid) or pid[0] != tier[0].upper():
        sys.exit(f"error: bad ID {pid} for tier {tier} (want e.g. M041)")
    if tier == "easy" and topic:
        sys.exit("error: easy problems sit flat in <lang>/easy/ (topic must be empty)")
    if tier != "easy" and not re.fullmatch(r"\d\d_[a-z0-9_A-Z]+", topic):
        sys.exit("error: medium/hard problems need a topic folder such as 02_arrays_search_sort_partition")
    title = title or name.replace("_", " ").capitalize()
    ext = EXT[lang]
    folder = ROOT / lang / tier / topic / f"{pid}_{name}" if topic else ROOT / lang / tier / f"{pid}_{name}"
    if folder.exists():
        sys.exit(f"error: {folder.relative_to(ROOT)} exists")
    path = str(folder.relative_to(ROOT))
    up = "../" * (len(folder.relative_to(ROOT / lang).parts))
    fmt = {"id": pid, "title": title, "path": path, "ext": ext}
    if lang == "lean":
        problem = LEAN_PROBLEM.format(**fmt)
        guide = LEAN_GUIDE.format(**fmt)
    else:
        what = "method" if lang == "dafny" else "function"
        run = ("run the experiments; Dafny re-verifies as you type" if lang == "dafny"
               else 'run the experiments; save to re-verify ("Watch Verus" task)')
        problem = SMT_HEADER.format(id=pid, title=title, guide=f"guide{ext}", run=run, what=what) + SMT_BODY[lang]
        guide = SMT_GUIDE[lang].format(**fmt)
    head, goals = CHEAT_HEAD[lang]
    cheat = CHEAT.format(head=head.format(up=up), goals=goals, **fmt)
    folder.mkdir(parents=True)
    (folder / f"problem{ext}").write_text(problem)
    (folder / f"solution{ext}").write_text(problem)
    (folder / f"guide{ext}").write_text(guide)
    (folder / "cheatsheet.md").write_text(cheat)
    print(f"created {path}/ (problem{ext}, solution{ext}, guide{ext}, cheatsheet.md)")


if __name__ == "__main__":
    main()
