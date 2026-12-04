# H052 · Horspool string search: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma or method **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, lemmas, `requires`/`ensures`, `while` loops with invariants,
sequences and slices `s[..k]`, `s[i..j]`, maps (`k in m`, `m[k]`, `m[k := v]`). A `string` is a
`seq<char>`. An induction lemma with `{:induction false}` whose hypothesis is a recursive call
you write (M080 R2). **New here:** an induction lemma on an integer index that follows its
function's recursion, up or down; a generalized induction ("nothing before `i`") for a function
that recurses up; a lemma proved by one call to another lemma; a map built by a loop with an
invariant for keys and for non-keys; a loop whose invariant ties it to a recursive function.

**Words.** The **pattern** `p` is searched for in the **text** `t`. The **window** at `i` is
`t[i..i + |p|]`; `MatchAt(p, t, i)` says it exists and equals `p`. `LastBefore(p, c, k)` is the
**last occurrence** of `c` in `p[..k]` (the largest `j < k` with `p[j] == c`), or `-1`; its
frozen `ensures -1 <= LastBefore(p, c, k) < k` is proved by Dafny from the definition.
Horspool's **bad-character shift** `Shift(p, c) = |p| - 1 - LastBefore(p, c, |p| - 1)` uses the
window's **last** character `c`: moving the window by less would put a character of `p` other
than `c` under it, since no `c` lies in `p` between `LastBefore(p, c, |p| - 1)` and `|p| - 1`.
By `LastBefore`'s ensures it is at least 1 and at most `|p|`. This is the named subset: no
good-suffix rule, and the window is compared by slice equality. The **table** `tbl` maps each
character of `p[..|p| - 1]` to its shift; a character that is not a key shifts by `|p|`.

**The algorithm is a frozen ghost function.** `HorspoolFrom(p, t, i)` is Horspool's search from
the window start `i`: `-1` once the window runs past `t`, `i` if the window matches, otherwise
`HorspoolFrom` at `i + Shift(p, c)`, `c` the window's last character. It terminates because
`Shift` is at least 1. `HorspoolCorrect` says what its answer from `0` means.
`ShiftTable` and `Horspool` compute it at run time: `LastBefore`, `Shift` and `HorspoolFrom` are
ghost, so code cannot call them (Dafny: "a call to a ghost function is allowed only in
specification contexts"). Because `Horspool` must return exactly `HorspoolFrom(p, t, 0)`, a
different search (every `i` in turn) meets its `ensures` only by calling `HorspoolCorrect` and
`assert MatchAt(p, t, i);` before `return i` (measured), so it saves no proof.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails), or the errors a broken alternative gives |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny H052` checks that.

`./check dafny H052` prints only the last 25 lines of Dafny's output, so with many errors the
first ones are cut off while the summary still counts them. `./check -v dafny H052` prints all.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at that return does not imply that `ensures` | in a lemma, the induction hypothesis (R1, R4) or the call to another lemma (R3); in a method, an invariant that carries the fact to the return (R2, R5) |
| a precondition for this call could not be proved (+ related location: the callee's `requires`) | at the call, the caller does not know the callee's `requires` | put a recursive call under the guard where its arguments are valid (R1); in a generalized induction, the jump lemma's call before the recursive call (W1) |
| function precondition could not be proved (+ related location: the function's `requires`) | a function is applied in an invariant or a spec where its `requires` is not known, e.g. `LastBefore(p, d, j)` without a bound on `j` | a bound invariant (R2) |
| this invariant could not be proved to be maintained by the loop | invariant + guard, then one pass of the body, do not give the invariant again | a companion invariant (R2's non-key one), or an invariant stated "so far" instead of about the end |
| this loop invariant could not be proved on entry | the invariant is false before the first pass | state it about the part scanned so far (R2) |
| cannot prove termination; try supplying a decreases clause | a recursive call does not lower the measure Dafny guessed (the parameters, in order) | `decreases` on what shrinks, e.g. `\|s\| - i` when `i` goes up (R1) |
| index out of range | `s[k]` with `k` not known to be in `0 .. \|s\| - 1` | a bound in the `requires` or the invariant |
| element might not be in domain | `m[k]` with `k in m` not known | test `k in m` first |
| a call to a ghost function is allowed only in specification contexts | code calls a ghost function | compute it with code (a table, a loop) and prove the two agree |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `LastBeforeOk` (milestone)

Statement: `LastBefore(p, c, k)`, when it is not `-1`, is a position of `c`, and no `c` lies
strictly between it and `k`. `LastBefore` is defined by recursion down on `k`, so this is an
induction on `k`.

### An induction lemma on an integer index

**R1 · `{:induction false}` lemma + the call at the function's recursive argument** changes the
**context**. The lemma follows its function's recursion: the same guard, the same argument. The
call adds the lemma's `ensures` there (the induction hypothesis). `{:induction false}` makes that
call the only source of it. The lemma's measure must go down at the call: in the guide `i` goes
**up**, so the default measure (the parameters in order) fails and `decreases |s| - i` is needed.
Placeholders: `s: string`, `0 <= i < |s|`, `RunEnd(s, i)` = the end of the run of equal
characters starting at `i` (its own `ensures` gives `i < RunEnd(s, i) <= |s|`).

| Experiment | Verifier |
|---|---|
| off R1 `decreases \|s\| - i` | ✗ termination `R1_RunEndOk(s, i + 1);` |
| probe `R1_RunEndOk(s, i + 1);` | ✗ precondition `requires 0 <= i < \|s\|` |
| off R1 `R1_RunEndOk(s, i + 1);` | ✗ postcondition `ensures forall k :: i <= k < RunEnd(s, i) ==> s[k] == s[i]` |

The probe is the call placed before the `if`: outside the guard, `i + 1 < |s|` is unknown. In
`LastBeforeOk` the recursion runs **down**: `LastBefore` recurses on `k - 1` when `k > 0`, so the
default measure works (no `decreases` needed) and the guard `k > 0` is enough. Guarding the call
also on `p[k - 1] != c`, as `LastBefore` does, verifies too (measured), but it is not needed.

---

## Part 2 · `Skip` (milestone)

Statement: if the window at `i` does not match, no window at `i`, `i + 1`, …,
`i + Shift(p, c) - 1` matches, `c` the window's last character.

### A lemma proved by one call

**R3 · a call `L(x);` as the whole proof** changes the **context**: `L`'s `ensures` at `x`,
including a `forall`, become known, and the verifier combines them with the terms of the goal by
itself. In the guide "every position of the run holds `s[i]`" and `s[i] != x` give "no position of
the run holds `x`". Placeholders: `s: string`, `x: char`, `0 <= i < |s|` with `s[i] != x`.

| Experiment | Verifier |
|---|---|
| probe `assert s[RunEnd(s, i) - 1] != x;` | ✗ unknown |
| off R3 `R1_RunEndOk(s, i);` | ✗ postcondition `ensures forall k :: i <= k < RunEnd(s, i) ==> s[k] != x` |

In `Skip` the call is milestone 1, at the character and the index that `Shift` passes to
`LastBefore`. The reasoning the verifier then does alone (measured: no `forall` statement and no
`assert` needed): a matching window at `k` with `i < k < i + Shift(p, c)` would put the window's
last character at position `i + |p| - 1 - k` of `p`, strictly between `LastBefore(p, c, |p| - 1)`
and `|p| - 1`, where `LastBeforeOk` says there is no `c`. The window at `i` itself is excluded by
the `requires`.

---

## Part 3 · `FromOk` (milestone)

Statement: for any start `i` such that no window before `i` matches, `HorspoolFrom(p, t, i)` is
the first match, or `-1` if `p` occurs nowhere.

### A generalized induction

**R4 · an induction lemma for any start `i`, with "nothing before `i`" in its `requires`**
changes the **context** at the recursive call. A statement about the search from `0` cannot call
itself: the call from `i + 1` is about a different start, and its conclusion talks about the
positions from `0`, so it needs to know the positions before `i + 1`. The `requires` carries
that knowledge; each call passes it on, one position longer. At `i == 0` the `requires` is
trivial, so the statement from `0` is one call. Placeholders: `s: string`, `x: char`,
`FirstFrom(s, x, i)` = scanning from `i`, the first position holding `x`, or `-1`.

| Experiment | Verifier |
|---|---|
| off R4 `requires forall k :: 0 <= k < i ==> s[k] != x` | ✗ postcondition `ensures FirstFrom(s, x, i) == -1 ==> forall k :: 0 <= k < \|s\| ==> s[k] != x` · ✗ postcondition `forall k :: 0 <= k < FirstFrom(s, x, i) ==> s[k] != x` |
| probe `assert forall k :: 0 <= k < 0 ==> s[k] != x;` | ✓ known |
| off R4 `R4_FirstFromOk(s, x, 0);` | ✗ postcondition `ensures FirstFrom(s, x, 0) == -1 ==> forall k :: 0 <= k < \|s\| ==> s[k] != x` · ✗ postcondition `0 <= FirstFrom(s, x, 0) < \|s\| && s[FirstFrom(s, x, 0)] == x &&` · ✗ postcondition `forall k :: 0 <= k < FirstFrom(s, x, 0) ==> s[k] != x` |

Without the `requires`, the facts about positions found by the scan still hold; only the
"nothing before" halves fail. The probe shows that at `0` the `requires` is the empty range.

### W1: the same with a jump

**W1 · R4 on a recursion that jumps** (R1's upward measure, R3's call). `FindRun(s, x, i)` jumps
over the whole run at `i` when `s[i] != x`, so the "nothing before" fact must grow by a run at
once. `R3_SkipRun` supplies the skipped positions, and the recursive call's `requires` needs
them. Placeholders: `FindRun` as `FirstFrom`, but jumping to `RunEnd(s, i)`.

| Experiment | Verifier |
|---|---|
| off W1 `R3_SkipRun(s, i, x);` | ✗ precondition `requires forall k :: 0 <= k < i ==> s[k] != x` |
| off W1 `W1_FindRunOk(s, x, RunEnd(s, i));` | ✗ postcondition `ensures FindRun(s, x, i) == -1 ==> forall k :: 0 <= k < \|s\| ==> s[k] != x` · ✗ postcondition `0 <= FindRun(s, x, i) < \|s\| && s[FindRun(s, x, i)] == x &&` · ✗ postcondition `forall k :: 0 <= k < FindRun(s, x, i) ==> s[k] != x` |

In `FromOk` the jump is `Shift(p, c)` and the jump lemma is `Skip`, which needs the window to fit
and not match: guard the branch on both (`i + |p| <= |t|` alone gives "a precondition for this
call could not be proved" at `Skip`, related location its `requires`). When the window no longer
fits, no window at `k >= i` fits either, and the verifier sees that from `MatchAt`'s bounds. The
guide's lemmas bound `i <= |s|` because their `forall` reads `s[k]`; `MatchAt` carries its own
bounds, so `FromOk` needs only `0 <= i`.

---

## Part 4 · `HorspoolCorrect`

Statement: `HorspoolFrom(p, t, 0)` is the first match, or `-1` if there is none. This is R4's
last step: milestone 3 at `i == 0`, where "nothing before 0" is the empty range (the probe in
R4). No new entry.

---

## Part 5 · `ShiftTable`

Statement: every key of the returned map holds `Shift` of that character, and every character
that is not a key has `Shift` equal to `|p|`.

### The table loop

**R2 · a map built by a loop, described for keys and non-keys** changes the **goal list**: the
invariant says what every key holds and what every non-key means, both about the part scanned
so far (`j`), not about the end. `m[x := v]` makes `x` a key with value `v` and leaves every other
key as it was; a later write for the same key wins. The recursive function at `j + 1` unfolds one
level by itself, so the body needs no step. A bound on `j` keeps `Occ(s, d, j)` well-formed.
Placeholders: `s: string`, `m: map<char, int>`, `Occ(s, c, k)` = how many times `c` occurs in
`s[..k]`.

| Experiment | Verifier |
|---|---|
| off R2 `invariant 0 <= j <= \|s\|` | ✗ postcondition `ensures forall d :: d in m ==> m[d] == Occ(s, d, \|s\|)` · ✗ postcondition `ensures forall d :: d !in m ==> Occ(s, d, \|s\|) == 0` · ✗ precondition `invariant forall d :: d in m ==> m[d] == Occ(s, d, j)` · ✗ precondition `invariant forall d :: d !in m ==> Occ(s, d, j) == 0` |
| off R2 `invariant forall d :: d in m ==> m[d] == Occ(s, d, j)` | ✗ postcondition `ensures forall d :: d in m ==> m[d] == Occ(s, d, \|s\|)` |
| off R2 `invariant forall d :: d !in m ==> Occ(s, d, j) == 0` | ✗ postcondition `ensures forall d :: d !in m ==> Occ(s, d, \|s\|) == 0` · ✗ invariant maintained `invariant forall d :: d in m ==> m[d] == Occ(s, d, j)` |
| probe `assert m[s[j]] == Occ(s, s[j], j + 1);` | ✓ known |

In the guide the non-key invariant is also needed to keep the key invariant (the count of a new
key starts from 0). In `ShiftTable` each write overwrites, so the key invariant keeps itself, and
the non-key one is needed only for the non-key `ensures`: a character absent from the table
shifts by `|p|`, which is `Shift` only when `LastBefore` is `-1`. At the exit `j == |p| - 1`, so
`LastBefore(p, d, j)` is the one inside `Shift`, and the invariants are the `ensures`.

---

## Part 6 · `Horspool`

Statement: return `HorspoolFrom(p, t, 0)`.

### A loop that follows a recursive function

**R5 · the invariant "the answer from `i` is the answer from `0`"** changes the **goal list**:
it replaces any description of what was scanned. Each pass moves `i` to where the function's own
recursion goes, and the function unfolds one level by itself, so the invariant is kept with no
step; at a `return`, the function at `i` gives the answer. Dafny infers `0 <= i` from the guessed
measure `|s| - i`, so no bound invariant is needed. Placeholders: `s: string`, `x: char`,
`FirstFrom` as in R4.

| Experiment | Verifier |
|---|---|
| off R5 `invariant FirstFrom(s, x, i) == FirstFrom(s, x, 0)` | ✗ postcondition `ensures r == FirstFrom(s, x, 0)` |
| probe `assert FirstFrom(s, x, i) == (if s[i] == x then i else FirstFrom(s, x, i + 1));` | ✓ known |

Without the invariant the error points at one `return` only: both returns meet at the same
`ensures` and Dafny reports it once. In `Horspool` the move is `i := i + sh` with `sh` read from
the table: `ShiftTable`'s `ensures` say `sh == Shift(p, c)`, which is the step `HorspoolFrom`
takes, and `LastBefore`'s `ensures` make `sh >= 1`, so the loop's guessed measure goes down with
no `decreases` and no lemma call. Read `tbl[c]` only after testing `c in tbl`.

## Traps

- **`{:induction false}` on the milestones.** Without it, Dafny's automatic induction proves
  `LastBeforeOk` with an empty body (measured), and the milestone teaches nothing. With it, an
  empty body fails twice with "a postcondition could not be proved on this return path".
- **The attribute covers one lemma, not the file.** A helper lemma with `LastBeforeOk`'s
  statement, no attribute and an empty body verifies (measured, called from `LastBeforeOk`), and
  so does `LastBeforeOk` marked `{:induction p, c, k}` with an empty body. The milestones may be
  changed, but not that way: the GOAL's review rule asks for `{:induction false}` on every lemma
  outside the spec regions, the milestones included, and forbids any other `{:induction …}`.
- **Guard the recursive call.** `LastBeforeOk(p, c, k - 1);` without `if k > 0` gives "a
  precondition for this call could not be proved" (`k - 1` may be `-1`).
- **`FromOk` recurses up.** Without `decreases |t| - i`: "cannot prove termination; try
  supplying a decreases clause" at the recursive call.
- **The jump lemma goes before the recursive call.** Without `Skip(p, t, i);` the recursive
  call's "nothing before `i`" `requires` fails: "a precondition for this call could not be
  proved".
- **The table equals `Shift` only at the end.** `invariant forall d :: d in tbl ==> tbl[d] ==
  Shift(p, d)` is "not maintained by the loop", and `invariant forall d :: d !in tbl ==>
  Shift(p, d) == |p|` fails "on entry" (both measured): midway, a character's last occurrence so
  far is not its last occurrence in `p[..|p| - 1]`. State the table "so far", with
  `LastBefore(p, d, j)`, as R2 does with `Occ(s, d, j)`.
- **Ghost means "not in code".** `Shift(p, p[j])` in the table loop or `r := HorspoolFrom(p, t,
  0);` in `Horspool`: "a call to a ghost function is allowed only in specification contexts".
- **`tbl[c]` needs `c in tbl`.** Without the test: "element might not be in domain".
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows. Look for the missing fact.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction on an index that goes down | `if k > 0 { L(p, c, k - 1); }` inside `lemma {:induction false} L` | R1 |
| induction on an index that goes up | `decreases \|s\| - i` and `if i + 1 < \|s\| && … { L(s, i + 1); }` | R1 |
| prove a range fact from another lemma's `forall` | the call `L(x);` as the whole body | R3 |
| a statement about the search from 0 | a lemma for any start `i` with `requires forall k :: 0 <= k < i ==> !Q(k)`, then one call at `0` | R4 |
| a recursion that jumps | in the recursive branch, the jump lemma's call, then the recursive call | W1 |
| a map built by a loop | `invariant forall d :: d in m ==> m[d] == F(d, j)` and `invariant forall d :: d !in m ==> G(d, j)` | R2 |
| keep a function of `j` well-formed in an invariant | `invariant 0 <= j <= n` | R2 |
| a loop that computes a recursive function | `invariant F(i) == F(0)` | R5 |
| termination of a jump by a ghost amount | a function `ensures` that bounds it (here `LastBefore`'s), known at every use | R5 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;`; for a scratch copy outside a problem folder, `.toolchain/dafny/dafny verify --resource-limit 10000000 --cores 2 <file>` | |
