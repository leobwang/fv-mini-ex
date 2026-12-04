# M170 · Redo-only recovery (no-steal): cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`, `for` loops with invariants, sequences
and slices `s[..k]`, maps and map update `m[k := v]`, datatypes with destructors (`L[i].t`) and
discriminators (`L[i].Commit?`), collecting a set over positions (M161).
**New here:** two loops in sequence, where the second uses the first one's result; a map-valued
recursive spec function as a loop invariant (a fold at a growing prefix) and its two
extensionality steps; a frozen crash function, and a recovery method that receives only the crashed state.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` / the errors listed (it fails) |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny M170` checks that. To try a SKELETON
checkpoint, copy `problem.dfy`, edit the copy, and run `tools/check-file <copy>`.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows after the loops does not give `d == CommittedState(…)` | the missing invariant of either pass (R1, W1), the after-loop step (R3), or `L := c.log[..c.flushed]` with no `assert L == c.log;` (Traps) |
| this invariant could not be proved to be maintained by the loop, on the redo invariant | one pass of the redo loop does not keep `d == Replay(…, L[..i], C)` | the unfold step first in the body (R2); or the invariant uses `CommittedSet(L[..i])` where it needs the fixed `C` (W1); or `L` is the slice `c.log[..c.flushed]` (Traps) |
| assignment to non-ghost variable is not allowed in this context, because the statement is in a ghost context | `var C := CommittedSet(L);` made `C` a ghost variable, so the `if` that tests `L[i].t in C` is ghost and may not assign the compiled `d` | build `C` with the analysis loop (R1) |
| destructor 'p' can only be applied to datatype values constructed by 'Upd' | `L[i].p` (or `.after`) is read where `L[i].Upd?` is not known; a `Commit` has no page | test `L[i].Upd? && …` first |
| out-parameter 'd', which is subject to definite-assignment rules, might be uninitialized at this return point | the stub `{}` never assigns `d` | goes away once `d := c.disk;` is written |

---

## Part 1 · `Recover`

The domain. A database keeps its pages on disk and a write-ahead log (WAL) of what transactions
did: `Upd(t, p, after)` (transaction `t` set page `p` to `after`) and `Commit(t)`. A transaction is
committed once its `Commit` record is on stable storage. A crash loses memory: the cache of
pages and the log tail not yet flushed. What survives is `Crash(s)`: the log prefix
`s.log[..s.flushed]`, the disk, and the set of transactions already told "committed". Recovery
runs on that crashed state and nothing else: the frozen `CrashThenRecover(s)` calls
`Recover(Crash(s))`, so `Recover` cannot read the lost cache or log tail. The buffer pool here is
**no-steal**: it never writes a page holding an uncommitted change. With no page written since
the last checkpoint, the disk at the crash is the checkpoint image `D0` itself, so recovery only
has to **redo**: replay, in log order, the updates of the transactions that committed.
Uncommitted (loser) transactions are simply skipped; nothing of theirs is on disk to undo. This
scheme is called redo-only, or NO-UNDO/REDO, recovery (also deferred update). (H101 drops
no-steal, and then losers' changes must be undone.)

Why two passes: in a real WAL a transaction's `Commit` is appended after all its updates. Reading
the log once, at an update you cannot yet tell whether its transaction will commit. So pass 1
(**analysis**) scans the whole durable log for `Commit` records, and pass 2 (**redo**) replays
the updates of exactly those transactions: a selective redo. This is not ARIES (the recovery
algorithm of IBM's DB2 and most relational databases: analysis, redo, undo) with the undo pass
removed. ARIES's redo *repeats history*: it reapplies every logged update, losers' included, and
leaves removing the losers' changes to its undo pass. ARIES without undo would leave the losers'
after-images on disk, which is exactly what this spec rejects. The spec does not assume that order: it does not require a
well-formed log, and a `Commit(t)` placed before some `Upd(t, …)` still makes those updates count.
The two-pass algorithm is right either way; the order is only why one pass is not enough.

Statement: `Recover(c)`, on a crashed state `c` (every record durable: `c.flushed == |c.log|`),
returns `CommittedState(c.disk, c.log)`, which is `Replay(D0, L, CommittedSet(L))` with `D0 =
c.disk` and `L = c.log`; `CrashThenRecover` turns that into the topic's "recovers":
`Recover(Crash(s))` is the committed state. `CommittedSet(L)` is the set of transactions with a `Commit`
in `L`, and `Replay(D0, L, C)` applies, in log order, the after-images (the `after` field: the page's value
after the change) of the `Upd` records of transactions in `C`. All three are ghost, so the code computes the set and the map with loops
and they appear only in invariants.

### The analysis pass

**R1 · `invariant g == Marked(s[..i])`** (a set comprehension over positions, at a growing
prefix) changes the **goal list**: the invariant at `i = 0`, the invariant kept by one pass, and
the code after the loop from the invariant at `i = |s|`. For a function whose body is a set
comprehension over positions the verifier relates `Marked(s[..i + 1])` to `Marked(s[..i])` by
itself, and after the loop it knows `Marked(s[..|s|])` is `Marked(s)`: no assert is needed.
Placeholders: `s: seq<int>`; a negative entry `-x` marks `x`, and `Marked(s)` is the set of
marked numbers. In the exercise this is pass 1, with `CommittedSet` and the prefix `L[..i]`.

| Experiment | Verifier |
|---|---|
| off R1 `invariant g == Marked(s[..i])` | ✗ postcondition `ensures g == Marked(s)` |
| probe `assert Marked(s[..i + 1]) == Marked(s[..i]) + (if s[i] < 0 then {-s[i]} else {});` | ✓ known |
| probe `assert g == Marked(s);` | ✓ known |

### Unfolding a recursive fold

**R2 · `assert s[..k + 1][..k] == s[..k];`** changes the **context**. `Last(m, s, B)` is
recursive and peels off the last element. To unfold `Last(m, s[..k + 1], B)` one element, the
verifier needs "`s[..k + 1]` without its last element is `s[..k]`", and for a recursive function
it does not see that by itself (unlike R1's comprehension). The assert makes it compare the two
sequences element by element; afterwards `Last` unfolds to `Last(m, s[..k], B)` and `s[k]`.
Placeholders: `m: map<int, int>`, `s: seq<int>`, `B: set<int>`; `Last(m, s, B)` records, for each
position `k` in order whose number is in `B`, `m[s[k] := k]`. In the exercise the fold is `Replay`,
and the step is the first line of the redo body with `L` and `i`.

| Experiment | Verifier |
|---|---|
| off R2 `assert s[..k + 1][..k] == s[..k];` | ✗ postcondition `ensures Last(m, s[..k + 1], B) == (if s[k] in B then Last(m, s[..k], B)[s[k] := k] else Last(m, s[..k], B))` |

**R3 · `assert s[..|s|] == s;`** changes the **context**. After the loop the invariant speaks of
`Last(m0, s[..|s|], B)` and the postcondition of `Last(m0, s, B)`. For a recursive function the
verifier does not rewrite one into the other until this assert compares the two sequences. (R1's
second probe shows the comprehension needs no such step.) Placeholders as in R2. In the exercise:
`assert L[..|L|] == L;` after the redo loop.

| Experiment | Verifier |
|---|---|
| off R3 `assert s[..\|s\|] == s;` | ✗ postcondition `ensures m == Last(m0, s, B)` |

### Two passes

**R4 · a second loop that reads the first loop's result** changes the **context**. A loop
forgets only what it assigns. The fact the first loop proved about `B` (its invariant at
`i = |s|`, `B == Marked(s)`) is still known inside a second loop that never assigns `B`, with no
invariant restating it. The step is the first loop's invariant; toggling it makes the assert
**inside the second loop** fail, which is where that fact arrives. One assignment to `B` in the
second loop, even `B := B + {}`, makes the verifier forget every fact about `B` at that loop's
head. Placeholders: `B` built as in R1; the second loop counts positions in `c` and checks
`-s[i] in B` at every marking entry. In the exercise the first loop builds `C`, and the redo loop
reads it but never assigns it.

| Experiment | Verifier |
|---|---|
| off R4 `invariant B == Marked(s[..i])` | ✗ assertion `assert -s[i] in B;` |
| probe `assert B == Marked(s);` | ✓ known |
| probe `B := B + {};` | ✗ assertion `assert -s[i] in B;` |

### Worked combination

**W1 · R2 + R3: the fold loop with a fixed set.** `m` starts as `m0`. The invariant says `m` is the
fold of the part already scanned, with the set `B` of the **whole** sequence; the R2 step comes
first in the body, the R3 step after the loop. The probe adds a second invariant that uses the
prefix's own marked set `Marked(s[..i])` instead: a number marked later in `s` is not in that set
yet, so the invariant is not kept once its mark arrives.

| Experiment | Verifier |
|---|---|
| off W1 `invariant m == Last(m0, s[..i], B)` | ✗ postcondition `ensures m == Last(m0, s, Marked(s))` |
| off W1 `assert s[..i + 1][..i] == s[..i];` | ✗ invariant maintained `invariant m == Last(m0, s[..i], B)` |
| off W1 `assert s[..\|s\|] == s;` | ✗ postcondition `ensures m == Last(m0, s, Marked(s))` |
| probe `invariant m == Last(m0, s[..i], Marked(s[..i]))` | ✗ invariant maintained `invariant m == Last(m0, s[..i], Marked(s[..i]))` |

The exercise is an R1 loop (analysis, building `C`) followed by a W1 loop (redo, with `C` as
`B` and `Replay` as `Last`), joined by R4: the redo loop never assigns `C`, so
`C == CommittedSet(L)` is still known at its end.

## Traps

- **Redo needs the committed set of the WHOLE log.** `invariant d == Replay(c.disk, L[..i],
  CommittedSet(L[..i]))` is the one-pass idea, and it fails "maintained": a `Commit` may come
  after its transaction's updates (in a WAL it always does), so at an update the prefix does not
  yet know. Fix `C` first (pass 1),
  then redo with that `C` (W1's probe).
- **Name `L := c.log`, not `c.log[..c.flushed]`.** In the crashed state the two are the same
  sequence (`c.flushed == |c.log|`), but the verifier does not see that by itself: the slice
  gives the postcondition error and "maintained" on the redo invariant, until
  `assert L == c.log;` follows it. (Recover never sees the pre-crash `s`: `CrashThenRecover`
  hands it `Crash(s)`.)
- **Two extensionality steps, not one.** `Replay` is recursive, like M020's `Sum`: it needs
  `assert L[..i + 1][..i] == L[..i];` in the redo body (R2) and `assert L[..|L|] == L;` after the
  loop (R3). The analysis loop needs neither: `CommittedSet` is a comprehension over positions (R1).
- **Test `.Upd?` before reading `.p`.** `.t` is a field of both constructors, so `L[i].t in C` is
  fine on a `Commit`, but `L[i].p` and `L[i].after` exist only on `Upd`: "destructor 'p' can only
  be applied to datatype values constructed by 'Upd'".
- **The ghost functions stay in specs.** `var C := CommittedSet(L);` makes `C` ghost, and then the
  update of the compiled `d` under `if … L[i].t in C` is rejected before verification ("assignment to
  non-ghost variable is not allowed in this context, because the statement is in a ghost
  context").
- **Copying the spec skips the exercise.** `C := set i | 0 <= i < |L| && L[i].Commit? :: L[i].t;`
  (E116's H3 one-liner) is compiled code (its range is bounded by positions) and verifies with
  no loop. A compiled copy of `Replay` called from `Recover` also verifies once a lemma or an
  `ensures` equates it to `Replay` (Dafny proves that by automatic induction with an empty
  body); a bare copy with neither fails the postcondition. The spec cannot ask for loops, so the
  GOAL's REVIEW RULE does: write the two passes, as a recovery manager that streams the log must.
- **No undo, and that is the model, not a gap.** No-steal plus "no page written since the
  checkpoint" makes the disk equal the checkpoint, so losers have nothing on disk, and skipping
  their records in redo is enough. With steal (H101) losers' changes may already be on disk:
  ARIES then redoes every logged update, losers' included, and its undo pass removes the
  losers' changes.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** The verifier found no proof with what it knows;
  look for the missing fact (an invariant, or one of the two extensionality steps).

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| what recovery may see | `Recover(c)` gets `c = Crash(s)`; `var L := c.log;` | Part 1 |
| "g is the set for the prefix" | `invariant g == Spec(s[..i])`, add with `g := g + {x};` | R1 |
| unfold a last-recursive function one element | `assert s[..i + 1][..i] == s[..i];` first in the body | R2 |
| turn `F(s[..\|s\|])` into `F(s)` after the loop | `assert s[..\|s\|] == s;` | R3 |
| use the first loop's result in the second | nothing: a loop keeps facts about variables it does not assign | R4 |
| a fold at a growing prefix with a fixed parameter | `invariant m == F(m0, s[..i], B)` | W1 |
| read a field only one constructor has | `if r.Upd? && … { … r.p … }` | Traps |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
