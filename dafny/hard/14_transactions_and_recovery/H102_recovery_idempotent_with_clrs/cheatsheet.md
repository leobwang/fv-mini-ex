# H102 · Crash during undo: compensation log records: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas, `requires`/`ensures`, recursive functions with `decreases`,
sequences, slices and concatenation, datatypes and `match`, `exists`, and what M171 taught
(automatic induction, generalizing a lemma to a middle point, `var x :| …`).
**New here:** automatic induction that needs the lemma's own `decreases`, sequence steps for a
prefix, the whole prefix and a regrouped append, carrying an `exists` witness into a longer
sequence and supplying a new one, a forall statement that proves an "exactly when" for every
value, and an explicit induction with `{:induction false}` when automatic induction is fragile.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails) |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny H102` checks that. To try a SKELETON
checkpoint, copy `problem.dfy`, edit the copy, and run `tools/check-file <copy>`.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`), on a lemma with an empty body | automatic induction did not give the `ensures`: the statement is not general enough, the hypothesis it needs is not at a smaller argument, or a sequence term is not unfolded | generalize to a middle point (W1), give the lemma the function's `decreases` (R1), add the sequence step (R2, R3, R4) |
| a postcondition could not be proved on this return path, on a lemma that should follow from others | a lemma call is missing, or a sequence step (`L + X[..0] == L`) | the call, or the step (R4) |
| a postcondition could not be proved, related location an `ensures` with `exists` | the verifier found no witness: it never invents one | put the witness term into the proof (R3, R5, R6) |
| possible violation of postcondition of forall statement | the body of a forall statement does not prove its `ensures` at the arbitrary value | the witness step or lemma call the body is missing (R7, W2) |
| a precondition for this call could not be proved (+ related location: the callee's `requires`) | the caller does not know the callee's `requires` at these arguments | the call or step that proves it; in `ToUndoShrinks`, the recursive call gives `OneMore`'s `requires` |
| Related location: this proposition could not be proved | points into the body of a predicate used by the failing `requires` (in `RecoverTwice`, MidUndo's `exists`) | the step that supplies the witness (R3) |
| cannot establish the existence of LHS values that satisfy the such-that predicate | a `:\|` asks for a value the context does not say exists | `:\|` only on a known `exists`, e.g. one from a `requires` (R5) |
| value does not satisfy the subset constraints of 'nat' | an `int` is passed where a `nat` is expected, e.g. `Compensated(L, i)` under `forall i: int` | quantify over `i: nat` (R7) |
| Verification out of resource | the verifier gave up within the resource limit, often because a sequence step is missing and it searches instead | the missing step; `{:induction false}` with an explicit call (W3) |

---

## Part 1 · `RecoverCorrect`

The domain. ARIES-style recovery (ARIES: the standard database crash-recovery algorithm) under **steal**: pages may reach disk before their transaction
commits, so after a crash the disk can hold a **loser**'s update (a transaction, txn for short, with an update
and no commit). Recovery first **redoes** history: it replays the log on the page from the page's
**pageLSN** `n` on (an **LSN**, log sequence number, is a record's position in the log; the
page reflects exactly `L[..n]`; there is no `-1` sentinel, `n = 0` means
nothing). Then it **undoes** the losers' updates, newest first, by writing each update's
before-image back. Before each undo step it logs a **compensation log record** (CLR) that names
the undone update's LSN (`comp`), and the CLR is **forced** (made durable) in the log before the
page changes. That is the **write-ahead logging (WAL)** rule, which every record obeys: a record is
durable in the log before the page it changes reaches disk; `WALConsistent` is the disk page this
rule allows. Every record here carries a whole value (an update its after-image, a CLR its `val`),
so redo is a blind write: redoing from LSN 0 would reach the same value, and the pageLSN only saves
work. It matters when records are increments, as in M171; the CLR bookkeeping is the point here.
There is ONE page, so a value is the whole state, and the log is **strict**: after T's update,
another txn updates the page only after `Commit(T)`. So at most one loser touches the page, its
updates are the last ones, and the committed value is the before-image of its first update: that
is the last owed CLR's `val`. `Crash(s)` is frozen: the log
and the disk survive, the cache is lost, and `Recover` reads only the log and the disk.

Statement: `Recover(Crash(s)).disk.val == CommittedValue(v0, s.log)` for a faithful, strict log
with no CLR and a WAL-consistent disk page. Milestones `RedoAny`, `RecoverVal` and `CommittedLast`
(in that order) carry the work; `RecoverCorrect` is their two calls.

### Proving a helper by induction

**R1 · `decreases e` on a lemma** changes the **context**. With an empty body, Dafny proves a lemma
by **automatic induction**: it assumes the lemma's own `ensures` at every argument that is smaller
under the lemma's `decreases`. The default measure is the parameters in order. `Scan(x, s, i)` is
defined from `Scan(_, s, i + 1)`: it counts up, so the hypothesis it needs (at `i + 1`) is not
smaller by default. `Feed(x, s)` is defined from `Feed(x', s[1..])` with a new first argument `x'`,
which is not smaller either, since the default compares `x` first. Writing the function's own
measure (`|s| - i`, `|s|`) fixes both. In the exercise `RedoFrom` counts up like `Scan`, and `Undo`
changes its first argument like `Feed`. Placeholders: `Scan` and `Feed` keep the latest reading
`>= 0`; `ensures x >= 0 ==> Scan(x, s, i) >= 0` and the same for `Feed`.

| Experiment | Verifier |
|---|---|
| off R1 `decreases \|s\| - i` | ✗ postcondition `ensures x >= 0 ==> Scan(x, s, i) >= 0` |
| off R1 `decreases \|s\|` | ✗ postcondition `ensures x >= 0 ==> Feed(x, s) >= 0` |

**R2 · `assert s[..i + 1][..i] == s[..i];`** changes the **context**. `Latest`, like the exercise's
`Replay`, peels off the last element, so unfolding `Latest(x, s[..i + 1])` needs "`s[..i + 1]`
without its last element is `s[..i]`". The verifier does not see that by itself. The assert makes
it compare the two sequences element by element (extensionality); afterwards
`Latest(x, s[..i + 1])` unfolds to `Latest(x, s[..i])` and `s[i]`. Placeholders: `s: seq<int>`,
`i < |s|`.

| Experiment | Verifier |
|---|---|
| off R2 `assert s[..i + 1][..i] == s[..i];` | ✗ postcondition `ensures Latest(x, s[..i + 1]) == (if s[i] >= 0 then s[i] else Latest(x, s[..i]))` |

**R3 · `assert s[..k] == s;` (with `k == |s|`)** changes the **context**. The verifier proves the
two sequences equal when asked, but a function applied to them, `Latest(x, s[..k])` and
`Latest(x, s)`, is two different terms to it until the assert. The same step supplies a **witness
term**: `Grown(w, v, u)` says `exists c :: 0 <= c <= |u| && w == v + u[..c]`, and
`assert u[..|u|] == u;` puts `u[..|u|]` into the proof, so the `exists` is found at `c = |u|`. In
the exercise: the end case of the redo helper, the call of the `CommittedLast` helper at `|L|`, and
MidUndo's `exists` in Part 3. Placeholders: `Latest`; `Grown(v + u, v, u)`.

| Experiment | Verifier |
|---|---|
| off R3 `assert s[..k] == s;` | ✗ postcondition `ensures Latest(x, s[..k]) == Latest(x, s)` |
| probe `assert Grown(v + u, v, u);` | ✗ unknown |
| off R3 `assert u[..\|u\|] == u;` | ✗ postcondition `ensures Grown(v + u, v, u)` |

### Worked combination

**W1 · R1 + R2 + R3:** `Scan(x, s, 0) == Latest(x, s)` is no induction as it stands: `Scan` counts
up from `i`, `Latest` peels off the end. Generalize to every middle point `i`, where the value so
far is `Latest(x, s[..i])`. Give it `Scan`'s measure (R1), unfold `Latest` one step in the case
`i < |s|` (R2) and handle the end `i == |s|` (R3); automatic induction does the rest. Then call it
at `i = 0`. The exercise's `RedoAny` has exactly this shape with `RedoFrom` and `Replay`, called at
the page's `n` instead of 0 (its value there is `Replay(v0, L[..n])` by WAL-consistency).

| Experiment | Verifier |
|---|---|
| off W1 `decreases \|s\| - i` | ✗ postcondition `ensures Scan(Latest(x, s[..i]), s, i) == Latest(x, s)` |
| off W1 `assert s[..i] == s;` | ✗ postcondition `ensures Scan(Latest(x, s[..i]), s, i) == Latest(x, s)` |
| off W1 `assert s[..i + 1][..i] == s[..i];` | ✗ postcondition `ensures Scan(Latest(x, s[..i]), s, i) == Latest(x, s)` |
| probe `assert Scan(x, s, 0) == Latest(x, s);` | ✗ unknown |
| off W1 `W1_mid(x, s, 0);` | ✗ postcondition `ensures Scan(x, s, 0) == Latest(x, s)` |

Each missing step is reported at the branch that needed it: the `decreases` and R2 at the `else`,
R3 at the `if i == |s|`. The probe, before the call, shows the end-point fact is not known without
the general lemma.

The other two milestones of this part. `RecoverVal` is `RedoAny` plus a helper that `Undo` over a
list of CLRs ends at the last one's `val` (R1, with `Undo`'s measure; Owed's frozen `ensures` says
every owed entry is a CLR). `CommittedLast` is the same equation as its statement at every
`k <= |L|` (`CommittedUpTo(v0, L, k)`, `Owed(L, k)`, `Replay(v0, L[..k])`), proved by an explicit
induction on `k` as in W3 (Part 2) with the R2 step, and called at `|L|` with R3.

## Part 2 · `CrashDuringUndo`

Statement: `Recover(Crash(s)) == Recover(s0)` whenever `MidUndo(v0, s0, s)`: a crash after the
first `c` CLRs reached the log (with the disk page at any point the WAL rule allows), then recovery
again, gives the same page AND the same log as the first recovery. The second run must therefore
owe exactly the CLRs the first one had not logged: `ToUndo(L + X[..c]) == X[c..]` for
`X = ToUndo(L)` (milestone `ToUndoShrinks`). It is built from one step (milestone `OneMore`):
logging the first owed CLR `x` removes exactly `x`. That needs a fact about `Compensated`, an
`exists` over log positions, on the longer log `L + [x]`.

The CLRs show up only in the log. Undo writes before-images, which are blind writes too, so
undoing an update twice leaves the same page value. Without CLRs a second recovery would still
reach the right value, but it would log (and a later redo would replay) the undo twice: the
statement's log equality is what rules that out.

### Sequence steps for appends

**R4 · `assert s + u[..c] == (s + u[..c - 1]) + [u[c - 1]];`** changes the **context**. A fact
about appending ONE element (`w + [y]`, such as `OneMore`'s `L + [x]`) applies to `s + u[..c]` only
after this regrouping: the verifier does not split `u[..c]` into `u[..c - 1]` and `u[c - 1]` by
itself. The case `c == 0` has its own step: `s + u[..0]` is `s`. Placeholders: `Latest`; `s`, `u`
sequences, `0 < c <= |u|`.

| Experiment | Verifier |
|---|---|
| off R4 `assert s + u[..c] == (s + u[..c - 1]) + [u[c - 1]];` | ✗ postcondition `ensures Latest(x, s + u[..c]) ==` |
| off R4 `assert s + u[..0] == s;` | ✗ postcondition `ensures Latest(x, s + u[..0]) == Latest(x, s)` |

### Witnesses on a longer sequence

**R5 · `var j :| P(j);`, then the witness at the same position** changes the **context**. A known
`exists` (here `EndsIn(s, d)`, from the `requires`) has no name; `var j :| …` names a witness and
afterwards `P(j)` is known. To prove the `exists` about `s + t`, the verifier needs a term at that
position of the longer sequence: `assert (s + t)[j] == s[j];` puts `(s + t)[j]` into the proof.
In the exercise: a CLR that compensates `i` in `L` still does in `L + [x]`, and MidUndo's `c` is
named the same way. Placeholders: `EndsIn(s, d)`: some reading of `s` ends in the digit `d`.

| Experiment | Verifier |
|---|---|
| probe `assert EndsIn(s + t, d);` | ✗ unknown |
| probe `assert (s + t)[j] % 10 == d;` | ✓ known |
| off R5 `assert (s + t)[j] == s[j];` | ✗ postcondition `ensures EndsIn(s + t, d)` |

The second probe is known after the `:|` line, and once asserted it also mentions `(s + t)[j]`:
it would do the step's job. Run it alone.

**R6 · a witness at the NEW element** changes the **context**. The `exists` for `s + [y]` holds at
position `|s|`, but the verifier never invents a witness: `assert (s + [y])[|s|] == y;` puts the
term in. In the exercise: the appended CLR `x` compensates `x.comp`. Placeholders: `EndsIn`, `y`.

| Experiment | Verifier |
|---|---|
| probe `assert EndsIn(s + [y], y % 10);` | ✗ unknown |
| off R6 `assert (s + [y])[\|s\|] == y;` | ✗ postcondition `ensures EndsIn(s + [y], y % 10)` |

**R7 · `forall d | R(d) ensures Q(d) { … }`** changes the **context**: it proves `Q(d)` for an
arbitrary `d` with `R(d)`, and afterwards `forall d :: R(d) ==> Q(d)` is known. With a single
lemma call as its body the `ensures` may be left out; with more statements it is needed.
Placeholders: `ensures forall d :: EndsIn(s, d) ==> EndsIn(s + t, d)`, from R5's lemma at each `d`.

| Experiment | Verifier |
|---|---|
| off R7 `R5_carry(s, t, d);` | ✗ forall postcondition `ensures EndsIn(s + t, d)` |

### Worked combinations

**W2 · R5 + R6 + R7:** what appending ONE reading `y` does to `EndsIn`, for every digit `d` at once:
`EndsIn(s + [y], d)` holds exactly when `EndsIn(s, d)` does or `d == y % 10`. A forall statement
over every `d` with that `ensures` (two statements in the body, so the `ensures` is needed). The
old witnesses carry over (R5), and `y` is the new one (R6). The other direction, from `s + [y]`
back to `s`, needs no step. The exercise's `AddCLR` is this lemma for `Compensated` and a CLR `x`.

| Experiment | Verifier |
|---|---|
| off W2 `assert (s + [y])[j] == s[j];` | ✗ forall postcondition `ensures EndsIn(s + [y], d) <==> EndsIn(s, d) \|\| d == y % 10` |
| off W2 `assert (s + [y])[\|s\|] == y;` | ✗ forall postcondition `ensures EndsIn(s + [y], d) <==> EndsIn(s, d) \|\| d == y % 10` |

With `AddCLR` called first, `Same` (below `x.comp` nothing changes) and `Top` (the first owed entry
drops out) are proved by automatic induction on `k`, `Top` with a `Same` call in the case where
`L[k - 1]` is the owed record. `OneMore` is `Top` at `|L|`: the appended CLR is not an `Upd`, so
it is never owed.

**W3 · R4 + an explicit induction on a counter:** appending the first `c` readings of `u`, all
missing (negative), leaves `Latest` as it was. `{:induction false}` turns off automatic
induction, so the hypothesis comes only from the call at `c - 1`. The regrouping step (R4) turns
`s + u[..c]` into a one-element append, which `Latest` unfolds by itself; `c == 0` is R4's end
case. The exercise's `ToUndoShrinks` has this shape, with `OneMore` for the one-element step
(its `requires` comes from the hypothesis). The `CommittedLast` helper (Part 1) is also an explicit
induction: automatic induction proves it too, but fragilely.

| Experiment | Verifier |
|---|---|
| off W3 `W3_missing(x, s, u, c - 1);` | ✗ postcondition `ensures Latest(x, s + u[..c]) == Latest(x, s)` |
| off W3 `assert s + u[..c] == (s + u[..c - 1]) + [u[c - 1]];` | ✗ postcondition `ensures Latest(x, s + u[..c]) == Latest(x, s)` |
| off W3 `assert s + u[..0] == s;` | ✗ postcondition `ensures Latest(x, s + u[..c]) == Latest(x, s)` |

`CrashDuringUndo` itself then names MidUndo's `c` (R5), calls `ToUndoShrinks` at `c` and `RecoverVal`
for both states, and adds two R4-style steps: `L + X[..0] == L` for `c == 0`, and the final log
`s.log + X[c..] == L + X`.

## Part 3 · `RecoverTwice`

Statement: `Recover(Crash(Recover(s))) == Recover(s)`: a crash right after recovery, then recovery
again, changes nothing. `Recover(s)` is `s` caught at the END of its own run, `c = |ToUndo(s.log)|`,
so this is `CrashDuringUndo` at `Recover(s)`. What is left is MidUndo's `exists`: its page is
WAL-consistent by `RecoverVal`, and the witness term is R3's step `X[..|X|] == X` (the second R3
experiment, `R3_witness`, has the same shape).

## Traps

- **The end-to-end statements do not prove themselves.** `RedoFrom(pg.val, L, pg.n) == Replay(v0,
  L)` and the `CommittedLast` equation fail with an empty body. Generalize to a middle point
  (`i`, or `k`) and call the general lemma at the end (W1).
- **`decreases` is part of the statement for automatic induction** (R1). A helper about
  `RedoFrom(…, L, i)` needs `decreases |L| - i`; one about `Undo(v, clrs)` needs `decreases
  |clrs|`, because the default measure compares `v` first and `Undo` changes `v`.
- **`L[..|L|]` is not `L` inside a function, and neither is `L + X[..0]`** (R3, R4). Both are
  equal when asked, but `Replay(v0, L[..|L|])` and `Replay(v0, L)` are different terms until the
  step. Without `L + X[..0] == L`, `CrashDuringUndo` fails in the case `c == 0`.
- **Generalize the bound, not the log.** `CommittedUpTo(v0, L, k)` and `Owed(L, k)` look at the
  first `k` records but test commits in ALL of `L`, so going from `k - 1` to `k` changes one
  record's worth. A helper about `ToUndo(L[..k])` or `CommittedValue(v0, L[..k])` re-decides at
  every `k` who is a loser (a `Commit` at `k - 1` turns a loser's updates into committed ones), and
  its step from `k - 1` to `k` is no longer small.
- **`Same` stops at `x.comp`.** For `k <= x.comp` the appended CLR changes no record below `k`. At
  `k = x.comp + 1` it does: record `x.comp` is no longer owed. That is `Top`'s case.
- **Automatic induction can be fragile.** The `CommittedLast` helper also verifies by automatic
  induction alone, but small edits elsewhere can push it past the resource limit; with
  `{:induction false}` and the explicit call at `k - 1` it is steady (W3). Keeping the explicit
  call but leaving out `{:induction false}` makes the outcome depend on details: with the
  `requires` written as in H3 it ends in "Verification out of resource" at the helper's name (the
  verifier tries its own induction on top of yours), while the same lemma with `k <= |L|` as its
  first `requires` verifies (both measured). For the same reason the
  given `CommittedLast` carries `{:induction false}`: without it the verifier tries an induction on
  `L` it does not need, with about 20 times the work.
- **Quantify over the type the predicate takes.** `Compensated(L, i)` takes `i: nat`, so `AddCLR`'s
  `forall` is over `i: nat` (or leaves the type off for Dafny to infer `nat`). With `i: int` every
  use gives "value does not satisfy the subset constraints of 'nat'".
- **One `c` for the whole state.** MidUndo picks one prefix of the CLRs, so name `c` once with
  `:|`, then call every lemma at that `c`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier one was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| prove a count-up (or first-argument-changing) helper by automatic induction | empty body plus the function's own `decreases` | R1 |
| unfold a last-element recursive function at `s[..i + 1]` | `assert s[..i + 1][..i] == s[..i];` | R2 |
| use `F(s[..\|s\|])` as `F(s)`, or supply the witness `u[..\|u\|]` | `assert s[..\|s\|] == s;` | R3 |
| apply a one-element-append fact to `s + u[..c]` | `assert s + u[..c] == (s + u[..c - 1]) + [u[c - 1]];` | R4 |
| the case `c == 0` of `s + u[..c]` | `assert s + u[..0] == s;` | R4 |
| carry an `exists` witness into `s + t` | `var j :\| P(j);` then `assert (s + t)[j] == s[j];` | R5 |
| a witness at the appended element | `assert (s + [y])[\|s\|] == y;` | R6 |
| a fact for every value | `forall d \| R(d) ensures Q(d) { … }` | R7 |
| a fact about the whole pass | a lemma at a middle point `i`, called at the end point | W1 |
| "exactly when" for every value, on `s + [y]` | forall statement with `ensures A <==> B`, R5 and R6 in the body | W2 |
| induction on a counter, steadily | `{:induction false}`, the call at `c - 1`, the R4 step | W3 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
