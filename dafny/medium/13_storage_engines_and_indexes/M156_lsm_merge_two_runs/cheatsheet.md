# M156 · LSM merge of two sorted runs with shadowing: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method or lemma **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`, `while` loops with invariants, sequences
and slices `s[i..]`, datatypes with discriminators (`e.Some?`), tuples `(int, Entry)` with fields
`.0` and `.1`, lemmas and lemma calls. The model of [E113](../../../easy/E113_tombstone_read/):
`Entry = Put(v) | Del`, a newer layer shadows an older one. **New here:** a sorted merge whose
output is specified by a front-recursive lookup, the invariant "output so far, then the unread
rest", the extensionality step a lemma about `s + [x]` needs (extensionality: two sequences
that are equal element by element are equal), calling a lemma Dafny proves by
itself, and a `decreases` for a loop with two counters.

**LSM runs and compaction.** An LSM tree (LevelDB, RocksDB, Cassandra) buffers writes in memory and
flushes them as immutable sorted runs (SSTables). A read checks the runs newest first and stops at
the first entry for its key, so a newer entry, a `Del` included, *shadows* every older one.
Compaction merges adjacent runs into one so that reads touch fewer runs: for a key in both runs only
the newer entry survives. A tombstone must survive too, unless the merge writes the bottom level:
older runs below may still hold the key, and dropping the `Del` would bring the old value back.
RocksDB drops a deletion marker only when compacting into the bottommost level that could hold the
key. Here both runs are `seq<(int, Entry)>` with strictly increasing keys, and `Find(r, k)` reads
`r` from the front.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails), or the error it causes |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny M156` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at that return does not imply that `ensures` | an invariant, lemma call or `assert` that supplies the missing fact |
| this invariant could not be proved to be maintained by the loop | one pass of the body, from the invariants and the guard, does not re-establish it | a stronger invariant (the head invariants for `StrictlySorted(out)`), or a lemma call in the body |
| this proposition could not be proved (related location inside `StrictlySorted`) | the failing conjunct is the predicate's all-pairs `forall` | show that the new last key is above every earlier key |
| cannot prove termination; try supplying a decreases clause for the loop | Dafny guessed no measure for this guard (an `\|\|` guard) | `decreases \|newer\| - i + \|older\| - j` (R4) |
| decreases expression must be bounded below by 0 at end of loop iteration | the measure might go negative: a counter is not known to stay below its bound | the bound invariants `i <= \|newer\| && j <= \|older\|` (R4) |
| lower bound out of range (on `newer[i..]` or `older[j..]`); index out of range (on `newer[i]` or `older[j]`) | a counter is not known to be `<=` its run's length: the guard `i < \|newer\| \|\| j < \|older\|` bounds neither counter on its own | the bound invariants `i <= \|newer\| && j <= \|older\|` (R4) |
| a precondition for this call could not be proved (+ related location: the lemma's `requires`) | the lemma's `requires` does not hold at these arguments | guard the call (`if i < \|newer\| { … }`) or pass other arguments |
| assignment to non-ghost variable is not allowed in this context, because the statement is in a ghost context | code branches on a ghost function (`if Find(newer, k).None? { out := … }`) | compare the heads' keys in code; `Find` and `Visible` stay in invariants |

---

## Part 1 · `Merge`

Statement: merge the runs `newer` and `older` into one run `out`. `out` must be `StrictlySorted`,
and for every key `k`, `Find(out, k) == Visible(newer, older, k)`: the newer run's entry when it has
`k`, otherwise the older run's, otherwise `None`. Together these fix `out` completely: which keys
it has, their entries, and their order. `StrictlySorted`, `Find` and `Visible` are ghost: the
invariants and your lemmas may use them, the code compares keys directly.

### The rest of a run, and appending to the output

**R1 · the unread rest `s[i..]`** changes the **context**, with no step. A lookup that reads from
the front, on `s[i..]`, unfolds one pair by itself: at `s[i]`'s own key it gives `s[i]`'s entry, at
any other key it equals the lookup on `s[i + 1..]`. `s[0..]` is `s` and `s[|s|..]` is empty. So an
invariant about the rests `newer[i..]`, `older[j..]` holds at the start with no step, moves
forward by itself when `i` becomes `i + 1`, and says nothing once both are used up. The rest is
not the whole run: the lookup on `s[i..]` is not the lookup on `s`. Placeholders:
`s: seq<(int, Badge)>`, `Look(s, n)` the front-recursive lookup, `i < |s|`.

| Experiment | Verifier |
|---|---|
| probe `assert s[0..] == s;` | ✓ known |
| probe `assert Look(s[i..], s[i].0) == Present(s[i].1);` | ✓ known |
| probe `assert s[i].0 != n ==> Look(s[i..], n) == Look(s[i + 1..], n);` | ✓ known |
| probe `assert Look(s[\|s\|..], n) == Absent;` | ✓ known |
| probe `assert Look(s[i..], n) == Look(s, n);` | ✗ unknown |

**R2 · `assert (s + [x])[1..] == s[1..] + [x];`** changes the **context**. The loop appends at the
back, `out + [p]`, but `Find` reads from the front, so what `Find(out + [p], k)` is needs a lemma,
by induction on `out`. Dafny supplies that induction by itself (the lemma at `s[1..]` is assumed),
but that hypothesis is about `s[1..] + [x]`, while unfolding the lookup on `s + [x]` gives
`(s + [x])[1..]`. The verifier knows the first element `(s + [x])[0] == s[0]` but does not see that
the two tails are equal; the assert makes it compare them element by element and conclude they
are equal (*extensionality*: sequences equal element by element are equal). In the exercise the
lemma is yours, below `Merge`: the same statement over `Find` and `Option`. Placeholders:
`s: seq<(int, Badge)>`, `x: (int, Badge)`.

| Experiment | Verifier |
|---|---|
| probe `assert (s + [x])[0] == s[0];` | ✓ known |
| off R2 `assert (s + [x])[1..] == s[1..] + [x];` | ✗ postcondition `ensures forall n :: Look(s + [x], n) == if Look(s, n).Present? then Look(s, n) else if x.0 == n then Present(x.1) else Absent` |

**R3 · a lemma call `L(t, n);`** changes the **context**: after its `requires` is proved at those
arguments, its `ensures` there is known. `R3_AllAbove` has an empty body (Dafny proves it by
induction by itself), but its fact is still not known in a method until the method calls it, and
the call is where you choose the arguments. Calling it at a point where its `requires` fails is a
precondition error: in the guide, the rest `s[i..]` starts with `s[i]` itself, which is not above
`s[i].0`. The exercise's below-head lemma has a different `requires` from `R3_AllAbove`: not "`k`
is below every key of `r`" but `StrictlySorted(r) && |r| > 0 && k < r[0].0`. An empty `r` fails
the `|r| > 0`, and `newer[i..]` is empty when `i == |newer|`, so that call needs the guard
`i < |newer|` (`R3_AllAbove` would hold vacuously on an empty rest). Placeholders: `s` increasing,
`i < |s|`.

| Experiment | Verifier |
|---|---|
| probe `assert Look(s[i + 1..], s[i].0) == Absent;` | ✗ unknown |
| probe `R3_AllAbove(s[i..], s[i].0);` | ✗ precondition `requires forall t :: 0 <= t < \|s\| ==> n < s[t].0` |
| off R3 `R3_AllAbove(s[i + 1..], s[i].0);` | ✗ postcondition `ensures Look(s[i + 1..], s[i].0) == Absent` |

### Two counters

**R4 · `decreases a - i + b - j`** changes the **goal list**. For a guard `i < a || j < b` Dafny
guesses no measure, so the loop has no termination proof. Each pass moves one counter, so the
total distance left drops by at least 1; the exercise's equal-key case moves both, which is fine.
The measure must also stay `>= 0`: that needs the bound invariants, since the guard does not say
`i <= a` after a pass. Placeholders: `a b: nat`.

| Experiment | Verifier |
|---|---|
| off R4 `invariant i <= a && j <= b` | ✗ termination `decreases a - i + b - j` |
| off R4 `decreases a - i + b - j` | ✗ termination `while i < a \|\| j < b` |

### Worked combination

**W1 · R1 + R2 + R3:** keep only the `Valid` badges of an increasing register, in order: the
bottom-level compaction, which may drop deleted entries. `Kept(s, n)` is what the result must say
about `n`. The two invariants are the shapes the exercise needs, on one list instead of two: every
number in `out` is below the next pair's number (so `out + [s[i]]` stays increasing), and "out,
then the rest" (`Kept(s, n)` is `out`'s answer if `out` has `n`, else the rest's answer; R1 moves the
rest forward). Appending calls the append lemma (R2); skipping a `Revoked` pair calls R3, because
its number must not turn up again in `s[i + 1..]`. In the exercise the case "older's key smaller"
is the skip's analogue: `newer[i..]` must not have older's key.

| Experiment | Verifier |
|---|---|
| off W1 `invariant forall t :: 0 <= t < \|out\| && i < \|s\| ==> out[t].0 < s[i].0` | ✗ invariant maintained `invariant Increasing(out)` |
| off W1 `invariant forall n :: Kept(s, n) == if Look(out, n).Present? then Look(out, n) else Kept(s[i..], n)` | ✗ postcondition `ensures forall n :: Look(out, n) == Kept(s, n)` |
| off W1 `R2_LookAppend(out, s[i]);` | ✗ invariant maintained `invariant forall n :: Kept(s, n) == if Look(out, n).Present? then Look(out, n) else Kept(s[i..], n)` |
| off W1 `R3_AllAbove(s[i + 1..], s[i].0);` | ✗ invariant maintained `invariant forall n :: Kept(s, n) == if Look(out, n).Present? then Look(out, n) else Kept(s[i..], n)` |

## Traps

- **Equal keys: the newer pair only, and both pointers move.** Appending `older[j]` instead breaks
  the rest invariant (the read would see the shadowed entry). Appending both breaks
  `StrictlySorted(out)`, on the invariant.
- **Keep the tombstones.** Skipping `Del` pairs (`if newer[i].1.Put? { … }`) breaks the rest
  invariant: `Visible` is `Some(Del)` for a deleted key, and `out` would answer `None`, or the older
  run's value. Only a merge into the bottom level may drop them (W1 is that case).
- **"Below newer's head" needs the lemma.** In the case "older's key smaller", the verifier does not
  know that older's key is absent from `newer[i..]`: call the below-head lemma, guarded by
  `i < |newer|` (unguarded: a precondition error at the call).
- **A sorted output needs the head invariants.** `StrictlySorted(out)` alone is not inductive:
  without "every key in `out` is below both heads", it fails as "this invariant could not be proved
  to be maintained by the loop".
- **`||` guard, no guessed measure.** Write the `decreases` (R4). Keep the bound invariants too:
  without them the slices `newer[i..]`, `older[j..]` give "lower bound out of range" and the key
  comparisons "index out of range".
- **`Find` and `Visible` are ghost.** Branching on them in code is a resolution error ("assignment
  to non-ghost variable is not allowed in this context, because the statement is in a ghost
  context"). Compare `newer[i].0` and `older[j].0`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| loop until both runs are used up | `while i < \|newer\| \|\| j < \|older\|` | R4 |
| its measure | `decreases \|newer\| - i + \|older\| - j` with `invariant i <= \|newer\| && j <= \|older\|` | R4 |
| out stays sorted | `invariant forall t :: 0 <= t < \|out\| && i < \|newer\| ==> out[t].0 < newer[i].0` (and for `older[j]`) | W1 |
| "out, then the rest" | `invariant forall k :: Visible(newer, older, k) == if Find(out, k).Some? then Find(out, k) else …`, the `else` over `newer[i..]` and `older[j..]` | R1, W1 |
| the rest moves forward | no step: `s[i].0 != k ==> Find(s[i..], k) == Find(s[i + 1..], k)` | R1 |
| lookup after an append | a lemma on `Find(r + [p], k)`, body `if \|r\| > 0 { assert (r + [p])[1..] == r[1..] + [p]; }` | R2 |
| a key below the head is absent | a lemma, `requires StrictlySorted(r) && \|r\| > 0 && k < r[0].0`, empty body; call it on `newer[i..]` when `i < \|newer\|` | R3 |
| equal keys | append `newer[i]` only, then `i, j := i + 1, j + 1;` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
