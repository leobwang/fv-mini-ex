# fv-mini-ex

Short hands-on exercises for writing proofs and verified programs in **Lean 4**, **Dafny** and **Verus**,
every one machine-checked:

| Track | Easy | Medium | Hard | Libraries |
|---|---|---|---|---|
| Lean 4 | 127 | 192 | 115 | core, Mathlib, physlib (PhysLean + QuantumInfo) |
| Dafny | 45 | 45 | 10 | standard library |
| Verus | 45 | 45 | 10 | vstd |

| Tier | Budget | Feels like |
|---|---|---|
| easy | 1–3 min | one new construct or tactic; a guided tour of the syntax, in order |
| medium | 5–20 min | a loop invariant, an induction with a helper lemma, a data-structure invariant |
| hard | 30 min–2 h | a classic verified algorithm or a real theorem, with optional milestones |

IDs have three digits in every language (`E007`, `M041`).

**Lean topics.** Medium and hard Lean problems are grouped in topic folders
(`lean/medium/06_probability_and_statistics/`, …):

| # | Topic | Medium | Hard | Main libraries |
|---|---|---|---|---|
| 01 | Logic and types | 14 | 9 | core |
| 02 | Verified programs | 23 | 9 | core (`Std.Do`/`mvcgen` in two) |
| 03 | Semantics (IMP, STLC, Hoare logic, abstract interpretation) | 13 | 10 | core |
| 04 | Algebra and number theory | 15 | 10 | Mathlib |
| 05 | Analysis and sets | 13 | 11 | Mathlib |
| 06 | Probability and statistics | 23 | 12 | Mathlib `ProbabilityTheory`, `MeasureTheory`, `PMF` |
| 07 | Numerical analysis | 24 | 14 | Mathlib analysis, linear algebra, polynomials |
| 08 | Quantum computing | 24 | 13 | Mathlib matrices + physlib `QuantumInfo` |
| 09 | Condensed matter and stat mech | 24 | 14 | physlib `StatisticalMechanics`, `CondensedMatter` + Mathlib |
| 10 | Physics with PhysLean | 19 | 13 | physlib (relativity, EM, oscillators, units, anomaly cancellation) |

Easy Lean problems E001–E094 are the syntax/tactics tour; E095–E127 are warm-ups for the five domain
libraries (probability, numerics, quantum, condensed matter, PhysLean).

About 20 problems tagged `[Rnn]` appear in all three languages (abs, binary search, insertion sort,
merge sort…), so you can compare how each language handles the same problem.

## Setup

```sh
tools/setup.sh          # Linux x86-64 or macOS (Apple Silicon / Intel); idempotent
tools/setup.sh --check  # show what's installed
```

Pins (see `VERSIONS.md`): Lean 4.32.0 + Mathlib v4.32.0 + physlib (commit `ba2a946`), Dafny 4.11.0,
Verus 0.2026.09.27.3cf1832.
You need `elan` (Lean), `rustup` (Verus needs Rust 1.98.1, which setup installs), `python3`, `curl` and `unzip`.
On a fresh Mac the first Lean setup downloads the Mathlib cache (a few GB) and compiles the physlib
modules the exercises use (physlib has no prebuilt cache; about 10–20 minutes, once).

**Editors.**
- Lean: VS Code + the `lean4` extension, opening the `lean/` folder (it holds the Lake project).
- Dafny: the Dafny VS Code extension, with "Dafny: Cli Path" set to `.toolchain/dafny/dafny`.
- Verus: `./check` gives the errors; verus-analyzer is optional.

## Workflow

1. Open a problem, e.g. `dafny/easy/E007_…/problem.dfy` or `lean/medium/08_quantum_computing/M126_hadamard_gate/problem.lean`.
   Lean: each problem is a folder. `problem.lean` states the **GOAL** and puts a **SKELETON** before
   each theorem (the proof's steps, naming guide entries R1, R2, …); `cheatsheet.md` explains each
   entry with the proof state before and after, and `guide.lean` has the same entries as small
   examples to step through in the infoview. Dafny and Verus have no infoview, so their guides are
   **experiments**: toggle a line marked `// ◀ Rk` and watch the error it fixes, or uncomment a
   `// ? assert …` probe to ask the verifier what it knows. Every problem is a folder
   (`problem`, `solution`, `guide`, `cheatsheet.md`). Dafny M020 and Verus M037 are complete examples;
   Dafny/Verus problems not yet converted to the guide format still carry a **REFERENCE** card in
   their top comment instead of a guide.
2. Fill the holes (`sorry` in Lean; `{ }` bodies or `0 // TODO` placeholders in Dafny/Verus). Add any
   helper lemmas you like.
3. Run `./check dafny E007`. Stuck? Hints are at the bottom of the file under `HINTS`, in three
   levels: a nudge, the strategy, the key line.
4. Compare with `solution.<ext>` in the problem's folder.

```sh
./check lean E05 E06       # check specific problems
./check verus              # a whole track, with a pass/todo/fail summary
./check                    # everything
./check -v dafny M020      # show the full verifier output
./check --scratch try.dfy  # any .dfy/.rs file (a copy of problem.<ext> for an experiment):
                           #   the verifier with the same settings, no spec check
```

Status: **PASS** (verified, nothing forbidden, spec untouched), **TODO** (holes or verification
errors remain; Lean also reports how many spec theorems are sorry-free), **FAIL** (doesn't compile,
spec edited, or a forbidden construct).

## Rules the checker enforces

- Code between `BEGIN SPEC` and `END SPEC` is frozen: signatures, contracts, theorem statements. Editing
  it fails the check, so you can't solve a problem by weakening the spec. In Lean the checker also
  freezes the *elaborated* statement, so a `variable`, `open`, instance or notation added elsewhere that
  changes its meaning fails too.
- No cheating constructs. Lean: no `axiom`/`native_decide`, and spec theorems may depend only on
  `propext`, `Classical.choice`, `Quot.sound` (checked with `#print axioms`). Dafny: no `assume`,
  `expect`, `{:axiom}`, `{:verify false}`. Verus: runs with `--no-cheating`; no `verifier::external*`.
  In Dafny and Verus the frozen text must also stay where it is: not in a comment, string or macro, not
  inside a new trait or module, and with no name in it redefined.
- Some problems ban a library lemma or an automation tactic that would solve them in one line (listed
  under `BANNED:`); a few constructive Lean problems restrict axioms (`AXIOMS:`).
- Resource limits are deterministic counters (Dafny `--resource-limit`, Verus `--rlimit`), so a pass
  means the same thing on every machine. Reference solutions pass at half the limit.

## Map

- `<lang>/INDEX.md`: every problem with time and tags
- `<lang>/REFERENCE.md`: a cumulative cheat sheet per language, ending in a one-screen `Cheatsheet`
- `<lang>/SYLLABUS.md`: the order constructs are introduced in
- `DESIGN.md`: how the problems are built (for adding your own)
