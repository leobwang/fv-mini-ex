# v3 build progress

The running log a new session resumes from (BUILD_SPEC §15). Update after every batch.

**Starting a session:** read this file, then `git log -10`; `git fetch && git status`, and
`git pull --rebase` if `main` is behind.

## Baseline

Machine: Linux x86-64 workstation (32 cores, 123 GB RAM), 2026-12-02, commit `71d698c`.

| Command | Result |
|---|---|
| `./check --solutions dafny` | 100/100 PASS (E04 passes at 5M here; it ran out of resources on macOS) |
| `./check --solutions verus` | 100/100 PASS |
| `./check --stubs dafny` | 100/100 PASS |
| `./check --stubs verus` | 100/100 PASS |
| `./check --solutions lean` | 434/434 PASS |
| `./check --stubs lean` | 434/434 PASS |
| `python3 tools/guide_sync.py` | 436/436 OK (434 Lean + the two pilots; run with the Phase 0 guide_sync, so also the T6 checks) |

Lines that are not a pass: none.

## Status: the build is complete (2026-12-23)

**State.** Everything on `main` is complete and checked (every committed problem passes all four
§12 checks; rerun by the coordinator before each commit).

**Done on `main`:**
- Phase 0 (tooling), Phase 1 (all 198 existing Dafny/Verus problems in the folder format; the
  user-approved spec fixes to 24 of them; ANNOTATION_EFFECTS rows), Phase 2 (tours: Dafny
  E046–E075 without E056, Verus E046–E076).
- Phase 3 new entries: Dafny topics 01–23 (all) plus the shared rows, renumbered (E056–E144) and complete at 599; Verus topics 01–23 (all) plus the shared rows; Verus is renumbered (E080–E151) and complete at 604.
- Phase 4: Lean topics 11–28 and the additions to 02 and 07: all 851 problems.

**Phase 5** (shared problems R21–R69) and **Phase 6** (docs) are done. The full §12 checks of all three tracks passed on
2026-12-23: Lean 851, Dafny 599, Verus 604 (VERSIONS.md). Nothing is running and nothing is left to build.

**Open points for the user** (older problems, left as they are):
- Time estimates outside the tier band: Lean E048, E089, E092 (3–5 min; easy is 1–3), M143, M145 (20–25 min; medium is 5–20).
- Lean hards outside the 2–5 milestones rule: H021 and H039 have none, H029 one, H030 one in another form, H012 and H199 six.
- macOS is not verified (VERSIONS.md).

**Adding problems later:** `plan/coordinator/README.md`. Continue a stopped run with `topic_state.py`, not `resumeFromRunId`.
Queue heavy checks with `srun -n 1 -c 8 --mem=14G`; a plain command gets at most 8 GB on this machine.

## Audit of revision `3abcee0` (applied 2026-12-24)

An outside audit (`AUDIT.md`, `audit/`) reviewed all 2,054 problems. Each finding was checked first; the sound ones are applied:
- **Frozen specs** of 44 problems changed, none weaker: Verus E067 E071 E078 E101 H089 M001 M207 M212;
  Dafny E004 E005 E007 E010 E032 E039 E040 E044 E062 E063 E082 E084 E116 E123 E124 M005 M043 M052
  M106 M139 H042 H064 H114 H149 H150 H154; Lean E001 E078 E139 M013 M148 M317 H021 H030 H049 H229.
- **`BANNED` lists** changed in Lean M010 M057 M069 M070 H049, Dafny E022 M004 and Verus E048 E062 E063.
- **Text** (headers, skeletons, hints, cheatsheets, titles, tags) corrected in several hundred problems. A
  milestone a learner may drop is now marked `MILESTONE (optional: change or delete; X uses Y)` (DESIGN §9).
- **Syllabuses** have a study plan for each track.
- **Checker**: stricter rules on what may surround a frozen spec, attributes, and Lean macros (DESIGN §5);
  `tools/test_check.py` tests them. Run it after every change of the checker.
- **Solver stability**: 19 proofs that depended on the solver's random seed were reworked.

Full checks after the repairs, 2026-12-24: all four checks pass for Lean 851, Dafny 599 and Verus 604, and
`tools/test_check.py` ends with OK.

Not applied: advice that needs new problems or a larger scope, and timing with real students.

## Phase status

### Phase 0: tooling and bookkeeping

- T1 `tools/renumber.py` (+ `lean_renumber.py` wrapper): done. Tested on full Dafny/Verus migrations
  and an ID swap in a scratch worktree: all stubs/solutions still pass, frozen spec/banned lists
  unchanged.
- T2 per-ID freeze: confirmed for Dafny (merges into specs.json, other entries untouched).
- T3: done after both moves (check.py refuses single-file problems, a solutions/ tree and four-digit
  IDs; check-file lost its flat-file branch; `.vscode` lost `**/solutions`).
- T4 `--index` topic headings: confirmed for Dafny after the move.
- T5 `guide_sync.py --folder PATH`: done.
- T6 guide_sync additions (NOTE: line, Lean def-hole SKELETON, Lean forbidden constructs in guides,
  no maxHeartbeats/maxRecDepth, guide named `<ID>Guide`, cheatsheet links resolve; Lean solution
  headers checked like problem headers): done. Negative tests: 23/23 mutations reported.
  Found and fixed on the way: M126's `solution.lean` still had the old REFERENCE card and NOTE line
  (proofs unchanged; problem.lean untouched).
- T7 `tools/new_problem.py`: done.
- B1 this file; B2 SYLLABUS tables (Dafny 592 rows, Verus 596, Lean 403 new rows): done.

### Phase 1: migrate Dafny and Verus

- Steps 1–2: both languages moved (commits `dafny: problem folders…`, `verus: problem folders…`).
  Frozen spec and banned lists equal for every old ID; full --stubs/--solutions pass; INDEX by topic.
  Pilots: Dafny M020 (was M13), Verus M037 (was M15).
- Step 3 (Dafny E004): not needed; E04's solution passes at 5M on this machine.
- Step 4 cross-references (a problem citing a later medium/hard ID after the renumber): one,
  Dafny M012 (was M32) H1 "same shape as M06 / E07" → M054. Fix in its conversion batch.

- Step 5 (conversion to the §13 format): done. All 198 converted (writer → worktree audit → fix),
  every one rerun by the coordinator (TODO / --stubs PASS / --solutions PASS / guide_sync OK) and
  committed by topic. Quality-bar and tier-honesty findings: `plan/phase1-findings.md`.
- End-of-phase question asked 2026-12-03; the user approved (a) the two real spec bugs (Dafny M034,
  Verus M086), (b) the catalog's planned hardening (ghost spec functions in Dafny M016, M020, M021,
  M054, M056, H019; BANNED in Dafny M023, M026, M059, Verus E077 and topic-01 `rlimit`; reshapes of
  Verus M001, M003, M006 and Dafny M058) and (c) the stale-ID refresh in Verus E007/E018. Applied and
  committed (fixer → worktree review → refix; per-ID refreeze; shortcuts re-run and failing).
- Step 6 ANNOTATION_EFFECTS rows: done (Dafny +148 lines incl. `{:induction false}`, Verus +185;
  every row re-measured by an independent verifier).
- **Phase 1 is complete.**
- Step 7 (T3, DESIGN §3): done. Step 8: notes below.

### Phase 2: easy tours

- Dafny tour E046–E075: done (29 built, all §12 checks rerun; E056 dropped as a duplicate of E035;
  E047, E052, E062, E067, E070 reshaped so the checker forces the construct; change log updated).
  Follow-up: E035's guide needs an R entry for the partial lambda `i requires P => e` in
  `seq(n, f)` (the dropped E056's construct), with the measured `✗ index` row for the total lambda.
- Verus tour E046–E076: building.

### Phase 4: Lean topics

- 16 security: done (23 problems). Note: hard learners reported 1–2 runs each (likely only
  ./check counted); the learner prompt now counts every verifier call. Re-run learners on 16's
  hards at the end of Phase 4 if the later counts look different.
- 17 ML theory and LLM math: done (24 problems).
- 23 GPU kernels: paused mid-build (see Resume here).
- Learner run counts for Lean hards stay at 1–5 even with every verifier call counted: Lean
  learners check proofs through the LSP tools, which they do not count, so the count says little
  about Lean difficulty. Use the learner's time estimate and the reviewer's tier judgement instead.

### Phase 3: new topics in Dafny and Verus

- Done (new entries built, reviewed, rerun, committed): Dafny 01, 02, 03, 04, 05; Verus 01, 02, 03,
  04, 05, 06. Conventions blocks are at the top of each catalog topic file.
- Verus 07: done (22 problems). Paused mid-build: Dafny 06, 07; Verus 09 (see Resume here).
- 2026-12-03: a spec-fix agent changed tools/check.py (strip_comments skips char literals and raw
  strings); reviewed, regression-tested on every committed problem, kept (commit 72bf767).

### Phase 5, 6

Not started.

## IDs by status

All 2,054 problems are built (the SYLLABUS.md files no longer have a Status column).

## Tooling notes

- guide_sync's SMT_HOLE_DECL does not match a Dafny `constructor`, so a constructor body cannot be
  a hole with a SKELETON (E067 froze its constructor body instead).
- 2026-12-03: `./check --scratch FILE` (and `tools/check-file` on any .dfy/.rs) verifies a copy with
  the learner settings. 141 Dafny/Verus files written before this still tell the learner to run a
  raw `dafny verify --resource-limit …` line or to edit problem.<ext> in place and restore it. Both
  still work; switch them to `tools/check-file <copy>` in the Phase 6 docs pass
  (`grep -rlE 'dafny verify --resource-limit|edit problem\.(rs|dfy) in place' dafny verus`).
- 2026-12-03: `./check`'s 25-line failure tail now hides Verus trigger-selection notes and lists
  errors cut off by long ✔/✘ trees (a learner lost 6 runs to this on verus H067).

## Known stale references

- Verus E07 (→ E007) mentions E16 and Verus E18 (→ E018) mentions E10, both in comments inside spec
  regions. `renumber.py` does not rewrite spec regions, so they keep the old IDs (now E016, E010).

## Questions for the user

(collected; asked together at the end of a phase)

End of Phase 1 (spec, BANNED or tier changes to existing problems; BUILD_SPEC §0 says ask):
1. Verus E077 (fuel): `BANNED: compute` does not catch `by (compute_only)` (the checker matches
   whole words), so the third hole can be dodged with `assert(pow2(12) == 4096) by (compute_only);`.
   The catalog wanted `BANNED: compute, compute_only, rlimit`. Add `compute_only` (refreeze E077)?
2. Dafny M012 (function by method): the spec cannot force a loop: a naive recursive by-method body
   verifies (exponential at run time). It also overlaps M054 (same Fib loop). Differentiate one of
   them, or accept?
3. Dafny M020 (pilot): the catalog notes that with a compiled `function Sum`, a one-line array
   initializer solves it; it suggests making `Sum` a `ghost function` (spec change + refreeze).

## Learner and review results

| Problem | Learner | Verifier runs | Notes |
|---|---|---|---|
| lean M250 (16 pilot) | solved | 1 | the final Cheatsheet table spelled out the proof; conventions now keep it at shape level |
| verus M008 (01 pilot) | solved, no hints | 7 | unclear which nonlinear_arith form to state; SKELETON fixed |
| verus H001–H007 | solved | 6, 8, 8, 14, 4, 4, 8 | H005 review found 2 spec findings, fixed in its fix pass |
- Lean M313 (21_memory_hierarchy): learner measured 25–35 min against the 15–20 header; the fixer
  then shortened the proof (≈33 → 29 lines) and spelled out the SKELETON gaps, keeping 15–20 min.
  Re-time it in the Lean densify pass; if it is still over 20 min, it is a hard (§12 item 5).

## Notes for the user's branch

`leobwang-1026` holds your own solutions in these stub files (compared with the merge base
`52aa669`; nothing on that branch was touched). Phase 1 renamed the Dafny/Verus ones; on `main`
they are now:

| On `leobwang-1026` | On `main` (v3) |
|---|---|
| `dafny/easy/E01_abs.dfy` | `dafny/easy/E001_abs/problem.dfy` |
| `dafny/easy/E02_max_of_two.dfy` | `dafny/easy/E002_max_of_two/problem.dfy` |
| `dafny/easy/E03_min_function.dfy` | `dafny/easy/E003_min_function/problem.dfy` |
| `dafny/easy/E04_leap_year.dfy` | `dafny/easy/E004_leap_year/problem.dfy` |
| `dafny/easy/E05_sum_of_a_range.dfy` | `dafny/easy/E005_sum_of_a_range/problem.dfy` |
| `dafny/easy/E06_sum_to_n.dfy` | `dafny/easy/E006_sum_to_n/problem.dfy` |
| `dafny/easy/E07_factorial_for_loop.dfy` | `dafny/easy/E007_factorial_for_loop/problem.dfy` |
| `dafny/easy/E08_all_positive.dfy` | `dafny/easy/E008_all_positive/problem.dfy` |
| `verus/easy/E01_abs.rs` | `verus/easy/E001_abs/problem.rs` |
| `verus/easy/E02_max_of_two.rs` | `verus/easy/E002_max_of_two/problem.rs` |

Their headers on `main` also changed (the REFERENCE card became a GUIDE block, with a SKELETON
and new HINTS), so copy only your method bodies into the new `problem.*` files. The spec regions
are byte-identical, except in three problems the audit of 2026-12-24 changed: E004 and E005 have more
test lemmas, and `Fact` in E007 is a `ghost function`. Your three bodies verify in the new files
(tried on copies; in E005 the `decreases` line goes below `// END SPEC`). Lean paths are unchanged: E034, E035, M001, M051 and M126 keep their folders
(M126's `solution.lean` on `main` gained the GUIDE header; `problem.lean` is unchanged).
