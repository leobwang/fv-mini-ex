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

### Phase 2–6

Not started.

## IDs by status

See the Status column of `<lang>/SYLLABUS.md` (`-` planned, `S`, `G`, `OK`).

## Known stale references

- Verus E07 (→ E007) mentions E16 and Verus E18 (→ E018) mentions E10, both in comments inside spec
  regions. `renumber.py` does not rewrite spec regions, so they keep the old IDs (now E016, E010).

## Questions for the user

(collected; asked together at the end of a phase)

## Learner and review results

(none yet)

## Notes for the user's branch

(written in Phase 1 step 8)
