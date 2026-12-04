# H052 · Horspool string search: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma or method **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, lemmas, `requires`/`ensures`, `while` loops with invariants,
sequences and slices `s[..k]`, `s[i..j]`, maps (`k in m`, `m[k]`, `m[k := v]`). A `string` is a
`seq<char>`. An induction lemma with `{:induction false}` whose hypothesis is a recursive call
you write (M080 R2). **New here:** an induction lemma on an integer index that follows its
function's recursion, a map built by a loop with an invariant for keys and for non-keys, a lemma
proved by one call to another lemma, a loop that jumps by an amount a lemma bounds, facts that
survive a later loop, and frozen code whose only open slots are its loop invariants.

**Words.** The **pattern** `p` is searched for in the **text** `t`. The **window** at `i` is
`t[i..i + |p|]`; `MatchAt(p, t, i)` says it exists and equals `p`. `LastBefore(p, c, k)` is the
**last occurrence** of `c` in `p[..k]` (the largest `j < k` with `p[j] == c`), or `-1`.
Horspool's **bad-character shift** `Shift(p, c) = |p| - 1 - LastBefore(p, c, |p| - 1)` uses the
window's **last** character `c`: moving the window by less would put a character of `p` other
than `c` under it, since no `c` lies in `p` between `LastBefore(p, c, |p| - 1)` and `|p| - 1`.
It is at least 1 and at most `|p|`. This is the named subset: no good-suffix rule, and the
window is compared by slice equality. The **table** `tbl` maps each character of `p[..|p| - 1]`
to its shift; a character not in the table shifts by `|p|`.

**Frozen code.** The statements of `Horspool` are inside spec regions: the table loop, the search
loop, the call `Skip(p, t, i, sh)`, the returns. Between each `while` line and its `{` there is a
slot, outside the spec, where only loop clauses (`invariant`, `decreases`) fit. Without the
frozen code, a naive search that tries every `i` would meet the spec; with it, the proof is
about Horspool's jumps.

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

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at that return does not imply that `ensures` | in a lemma, the induction hypothesis (R1) or the call to another lemma (R3); in a method, an invariant that carries the fact to the return (R4) |
| a precondition for this call could not be proved (+ related location: the callee's `requires`) | at the call, the caller does not know the callee's `requires` | put a recursive call under the guard where its arguments are valid (R1); at `Skip`, the table invariants (R2) |
| function precondition could not be proved (+ related location: the function's `requires`) | a function is applied in an invariant or a spec where its `requires` is not known, e.g. `LastBefore(p, d, j)` without a bound on `j` | a bound invariant (R2) |
| this invariant could not be proved to be maintained by the loop | invariant + guard, then one pass of the body, do not give the invariant again | a companion invariant (R2's non-key one), the jump lemma's call (R4), or an invariant stated "so far" instead of about the end |
| cannot prove termination; try supplying a decreases clause (for the loop) | a recursive call (or a pass of the loop) does not lower the measure Dafny guessed | `decreases` on what shrinks (R1); for a jumping loop, a lemma that says the jump is at least 1 (R4) |
| index out of range | `s[k]` with `k` not known to be in `0 .. \|s\| - 1`, here inside an invariant | a bound invariant (R4, R5) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `LastBeforeOk` (milestone)

Statement: `LastBefore(p, c, k)` is the last occurrence of `c` in `p[..k]`: it lies in
`-1 .. k - 1`, `p` holds `c` there when it is not `-1`, and no `c` lies strictly between it and
`k`. `LastBefore` is defined by recursion down on `k`, so this is an induction on `k`.

### An induction lemma on an integer index

**R1 · `{:induction false}` lemma + the call at the function's recursive argument** changes the
**context**. The lemma follows its function's recursion: the same guard, the same argument. The
call adds the lemma's `ensures` there (the induction hypothesis). `{:induction false}` makes that
call the only source of it. The lemma's measure must go down at the call: in the guide `i` goes
**up**, so the default measure (the parameters in order) fails and `decreases |s| - i` is needed.
Placeholders: `s: string`, `0 <= i < |s|`, `RunEnd(s, i)` = the end of the run of equal
characters starting at `i`.

| Experiment | Verifier |
|---|---|
| off R1 `decreases \|s\| - i` | ✗ termination `R1_RunEndOk(s, i + 1);` |
| probe `R1_RunEndOk(s, i + 1);` | ✗ precondition `requires 0 <= i < \|s\|` |
| off R1 `R1_RunEndOk(s, i + 1);` | ✗ postcondition `ensures i < RunEnd(s, i) <= \|s\|` · ✗ postcondition `ensures forall k :: i <= k < RunEnd(s, i) ==> s[k] == s[i]` |

The probe is the call placed before the `if`: outside the guard, `i + 1 < |s|` is unknown. In the
exercise the recursion runs **down**: `LastBefore` recurses on `k - 1` when `k > 0`, so the
default measure works (no `decreases` needed) and the guard is `k > 0`. Guarding the call also on
`p[k - 1] != c`, as `LastBefore` does, verifies too, but it is not needed: when `p[k - 1] == c`,
the extra hypothesis is harmless.

---

## Part 2 · `Skip` (milestone)

Statement: if the window at `i` does not match and `sh` is the shift of its last character, then
`sh >= 1` and no window at `i`, `i + 1`, …, `i + sh - 1` matches. The frozen code calls it, so it
may be restated but not renamed or deleted.

### A lemma proved by one call

**R3 · a call `L(x);` as the whole proof** changes the **context**: `L`'s `ensures` at `x`,
including a `forall`, become known, and the verifier combines them with the terms of the goal by
itself. In the guide "every position of the run holds `s[i]`" and `s[i] != x` give "no position of
the run holds `x`". Placeholders: `s: string`, `x: char`, `0 <= i < |s|` with `s[i] != x`.

| Experiment | Verifier |
|---|---|
| probe `assert i < RunEnd(s, i);` | ✗ unknown |
| off R3 `R1_RunEndOk(s, i);` | ✗ postcondition `ensures i < RunEnd(s, i) <= \|s\|` · ✗ postcondition `ensures forall k :: i <= k < RunEnd(s, i) ==> s[k] != x` |

In `Skip` the call is `LastBeforeOk` at the window's last character and `|p| - 1`. The reasoning
the verifier then does alone (measured: no `forall` statement and no `assert` needed): a matching
window at `k` with `i < k < i + sh` would put the window's last character at position
`i + |p| - 1 - k` of `p`, strictly between `LastBefore(p, c, |p| - 1)` and `|p| - 1`, where
`LastBeforeOk` says there is no `c`. The window at `i` itself is excluded by the `requires`.

---

## Part 3 · `Horspool` (the two invariant slots)

Statement: return the first `i` with `MatchAt(p, t, i)`, or `-1` if there is none. The code is
frozen; the slots after `while j < |p| - 1` and after `while i <= |t| - |p|` take the invariants.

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
key starts from 0). In the exercise each write overwrites, so the key invariant keeps itself, and
the non-key one is needed only where the table is read: a character absent from the table shifts
by `|p|`, which is `Shift` only when `LastBefore` is `-1`.

### The search loop

**R4 · a loop that jumps** changes the **goal list**. Its guard `i < |s|` makes Dafny guess the
measure `|s| - i`, so every pass must move `i` forward: the jump lemma's `i < RunEnd(s, i)`. The
invariant "nothing found before `i`" survives the jump because the lemma's range fact covers every
skipped position. An early `return` ends the loop and the invariant is not checked there.
Placeholders: `s: string`, `x: char`, `r: int`.

| Experiment | Verifier |
|---|---|
| off R4 `invariant i <= \|s\|` | ✗ index `invariant forall k :: 0 <= k < i ==> s[k] != x` |
| off R4 `invariant forall k :: 0 <= k < i ==> s[k] != x` | ✗ postcondition `ensures r != -1 ==> 0 <= r < \|s\| && s[r] == x && forall k :: 0 <= k < r ==> s[k] != x` · ✗ postcondition `ensures r == -1 ==> forall k :: 0 <= k < \|s\| ==> s[k] != x` |
| probe `assert 0 <= i;` | ✓ known |
| off R4 `R3_SkipRun(s, i, x);` | ✗ termination `while i < \|s\|` · ✗ invariant maintained `invariant i <= \|s\|` · ✗ invariant maintained `invariant forall k :: 0 <= k < i ==> s[k] != x` |

`0 <= i` is known with no invariant: the guessed measure is at most its value on entry. The
exercise's search invariant needs no bound at all, since `MatchAt` carries its own bounds and the
invariant reads no `t[k]`. In the exercise the frozen call is `Skip`, so `Skip`'s `ensures` must
say both things the loop needs: `1 <= sh` and the range fact. Without `ensures 1 <= sh`, the
search loop's `while` line gets "cannot prove termination; try supplying a decreases clause for
the loop".

### What a later loop keeps

**R5 · a second loop that does not assign `m`** changes nothing about `m`: what the first loop's
invariants said about `m` (and `j`) at its exit is still known inside and after the second loop,
with no invariant restating it. Placeholders: `s: string`, `m: map<char, int>`, the counter `n`.

| Experiment | Verifier |
|---|---|
| off R5 `invariant j <= \|s\|` | ✗ index `invariant forall q :: 0 <= q < j ==> s[q] in m` |
| off R5 `invariant forall q :: 0 <= q < j ==> s[q] in m` | ✗ postcondition `ensures forall q :: 0 <= q < \|s\| ==> s[q] in m` |
| probe `assert s[n] in m;` | ✓ known |

In the exercise the search loop assigns neither `tbl` nor `j`, so the table invariants at
`j == |p| - 1` hold at every `Skip` call. With `Shift` unfolded there, they give
`sh == Shift(p, t[i + |p| - 1])` with no step.

## Traps

- **`{:induction false}` on `LastBeforeOk`.** Without it, Dafny's automatic induction proves
  `LastBeforeOk` with an empty body (measured), and the milestone teaches nothing. With it, an
  empty body fails four times with "a postcondition could not be proved on this return path".
- **The attribute covers one lemma, not the file.** A helper lemma with `LastBeforeOk`'s statement,
  no attribute and an empty body would verify, and so would one marked `{:induction p, c, k}`.
  That is why the GOAL's review rule asks for `{:induction false}` on every lemma you add and
  forbids any other `{:induction …}` attribute.
- **Guard the recursive call.** `LastBeforeOk(p, c, k - 1);` without `if k > 0` gives "a
  precondition for this call could not be proved" (`k - 1` may be `-1`).
- **A missing table invariant shows up at `Skip`, not at the table loop.** Without the key or the
  non-key invariant the table loop still verifies; the only error is "a precondition for this
  call could not be proved" at `Skip(p, t, i, sh)`, related location
  `requires sh == Shift(…)`. Without the bound on `j`, each table invariant gets "function
  precondition could not be proved" too.
- **The table equals `Shift` only at the end.** `invariant forall d :: d in tbl ==> tbl[d] ==
  Shift(p, d)` is "not maintained by the loop" (measured): midway, a character's last occurrence
  so far is not its last occurrence in `p[..|p| - 1]`. State the table "so far", with
  `LastBefore(p, d, j)`, as R2 does with `Occ(s, d, j)`.
- **`Skip` must promise `1 <= sh`.** The loop's measure is guessed from its guard; without that
  `ensures`, "cannot prove termination; try supplying a decreases clause for the loop" at the
  search loop's `while` line.
- **The frozen code is the exercise.** Only loop clauses fit in the slots, and `Skip` keeps its
  name and arity because the frozen code calls it. A different search (every `i`, one by one)
  would meet the same `ensures`, which is why the code is frozen.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows. Look for the missing fact.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction on an index that goes down | `if k > 0 { L(p, c, k - 1); }` inside `lemma {:induction false} L` | R1 |
| induction on an index that goes up | `decreases \|s\| - i` and `if i + 1 < \|s\| && … { L(s, i + 1); }` | R1 |
| prove a range fact from another lemma's `forall` | the call `L(x);` as the whole body | R3 |
| a map built by a loop | `invariant forall d :: d in m ==> m[d] == F(d, j)` and `invariant forall d :: d !in m ==> G(d, j)` | R2 |
| keep a function of `j` well-formed in an invariant | `invariant 0 <= j <= n` | R2 |
| "nothing found before `i`" in a jumping loop | `invariant forall k :: 0 <= k < i ==> !Q(k)` | R4 |
| a jump that terminates and skips safely | a lemma with `ensures 1 <= d` (or `i < next`) and `ensures forall k :: i <= k < i + d ==> !Q(k)`, called before the jump | R4 |
| facts from an earlier loop in a later loop | nothing, if the later loop does not assign those variables | R5 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;`; for a scratch copy outside a problem folder, `.toolchain/dafny/dafny verify --resource-limit 10000000 --cores 2 <file>` | |
