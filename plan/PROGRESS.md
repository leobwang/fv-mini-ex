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

## Resume here (resumed 2026-12-04 11:40; build running)

**State.** Everything on `main` is complete and checked (every committed problem passes all four
§12 checks; rerun by the coordinator before each commit). `wip/v3-partial` is obsolete: the five
topics the weekly limit interrupted were resumed and finished in full.

**Done on `main`:**
- Phase 0 (tooling), Phase 1 (all 198 existing Dafny/Verus problems in the folder format; the
  user-approved spec fixes to 24 of them; ANNOTATION_EFFECTS rows), Phase 2 (tours: Dafny
  E046–E075 without E056, Verus E046–E076).
- Phase 3 new entries: Dafny topics 01–09, 11, 13, 15; Verus topics 01–07, 09, 10, 12, 15, 16, 21.
- Phase 4: Lean topics 16, 17, 21, 23.

**Paused 2026-12-04 01:30 by the user; resumed 11:40 in the same session** (`resumeFromRunId`, runs below). Five topics were stopped mid-build. Their folders are in the
working tree (not on `main`; `dafny|verus|lean/specs.json` and `INDEX.md` also carry their
uncommitted freezes) and snapshotted, unchecked, on the branch `wip/v3-paused-2026-12-04`
(`005db48`). Stage of each problem, from the workflow journals ("complete" = every pipeline step
finished; none of them has had the coordinator's §12 rerun yet):

- **dafny 14_transactions_and_recovery** (run `wf_807e7300-130`): pipeline complete for 21: E116, E117, E118, E119, H096, H097, H098, H099, H100, H101, M161, M162, M163, M164, M165, M166, M167, M168, M169, M170, M171.
  Unfinished: H102 (write✓ review✓ fix✓ learner…).
- **dafny 16_trading_systems_and_ledgers** (run `wf_b9365af9-4b2`): pipeline complete for 22: E123, E124, E125, H109, H110, H111, H112, H113, H114, H115, M184, M185, M186, M187, M188, M189, M190, M191, M192, M193, M194, M196.
  Unfinished: M195 (write…).
- **verus 11_hardware_arithmetic_and_isa_models** (run `wf_e642320a-915`): pipeline complete for 4: E110, E111, E112, M132.
  Unfinished: M133–M140 (writers were running; folders partial). Not started: M141–M144, H071–H077.
- **verus 20_trading_systems** (run `wf_6b84ae0a-f4f`): pipeline complete for 13: E140, E141, E142, H136, M240, M241, M242, M244, M245, M246, M247, M248, M249.
  Unfinished: H134 (write✓ review…); H135 (write✓ review✓ fix✓ learner…); H137 (write✓ review✓ fix✓ learner…); H138 (write✓ review✓ fix…); H139 (write✓ review✓ fix✓ learner…); M243 (write✓ review✓ fix…).
- **lean 22_interconnects_and_collectives** (run `wf_1261f753-b88`): pipeline complete for 18: E170, E171, E172, E173, H192, H196, M323, M324, M325, M326, M327, M328, M329, M330, M331, M332, M333, M334.
  Unfinished: H193 (write✓ review✓ fix✓ learner✓ fix-learner…); H194 (write✓ review✓ fix✓ learner…); H195 (write✓ review✓ fix✓ learner…); H197 (write✓ review✓ fix…).

**To finish them:**
- *Same Claude session:* resume each run with `Workflow({scriptPath: <session>/workflows/scripts/
  build-topic-wf_26a4f668-6d7.js, resumeFromRunId: <run>, args: <the topic_args.sh output it was
  launched with>})`. Do not edit that script first: every agent call after an edit runs again.
  Then `process_topic.py <output> --commit` for the whole topic.
- *New session* (resume is per session): for each topic, delete the unfinished folders listed
  above (and their keys in `<lang>/specs.json`), run `build-topic` with fresh `topic_args.sh`
  output (it builds only entries without a folder), then process the topic. The complete folders
  are kept, but `process_topic.py` only commits what a run reports, so also rerun §12 on the
  complete IDs (`./check`, `--stubs`, `--solutions`, `guide_sync.py`) and commit them with
  `stage_specs.py` + `set_status.py OK` by hand.
  Each topic's pilot already finished, so its Topic conventions block is the `conventions`
  agent's result in `<session>/subagents/workflows/<run>/journal.jsonl`; put it into the catalog
  topic file with `put_conventions.py`.

**Resumed runs:** a `resumeFromRunId` rerun can re-run agents for problems already committed and
edit them; process such a topic in full (no `--only`), so the coordinator rechecks and commits
every folder.

**Next, in BUILD_SPEC order:**
- Phase 3 steps 6–10 (§8 table), after the paused topics: Dafny 10+12, Verus 14; Dafny 17+18, Verus 17+18; Dafny 19, Verus 19+13; Dafny 20+21, Verus 08
  (re-probe its features first); Dafny 22+23, Verus 22+23.
- Phase 4: after 22 (paused): 24, 18, 13, 15, 11, 12, 14, 25, 19, 20, 26, 27, 28, then topic 07's two
  additions and the seven shared-row NEWs in topic 02.
- End of Phase 3 / Phase 4: one densify pass per language (§3.2; gaps so far: Dafny E056, Verus
  E080; plus any later drops).
- Phase 5 (shared R21–R69 tags and DESIGN §7 table), Phase 6 (docs).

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

See the Status column of `<lang>/SYLLABUS.md` (`-` planned, `S`, `G`, `OK`).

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
and new HINTS), so copy only your method bodies into the new `problem.*` files; the spec regions
are byte-identical. Lean paths are unchanged: E034, E035, M001, M051 and M126 keep their folders
(M126's `solution.lean` on `main` gained the GUIDE header; `problem.lean` is unchanged).
