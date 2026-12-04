# M075 · Quick-find union: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`, `modifies`, `for` loops with invariants,
arrays, sequences and `a[..]`; ghost predicates. **New here:** the topic's union-find model
(labels and the partition-join spec), `old(…)` in invariants and asserts, a snapshot of an array
cell taken before a loop, and the done-part / untouched-part invariant pair of a loop that changes
an array in place.

**The union-find model** (every union-find problem in this topic uses it). The elements are the
naturals `0 .. n - 1`. A **partition** splits them into disjoint classes. Quick-find stores it as a
label array `id` with `n = id.Length`: `id[x]` is the label of `x`'s class, so `x` and `y` are in the
same class exactly when `id[x] == id[y]`. The label values themselves mean nothing; only which
entries are equal matters. A **union** of `a` and `b` merges their two classes into one and leaves
every other class alone. `Join(s, t, a, b)` states this for the contents `s` before and `t` after:
`t[x] == t[y]` exactly when `x` and `y` were already together (`s[x] == s[y]`), or one was in
`a`'s class and the other in `b`'s (`s[x] == s[a] && s[y] == s[b]`, or the same with `x` and `y`
swapped). The hard union-find problem (H041) states the same join over a ghost map of roots.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails); a probe that is not an `assert` is a broken alternative and lists its errors |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny M075` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (shown at the return point, here the `for` line when the loop ends the method; related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures` | an invariant that describes every cell at the end (the done part, R3) |
| Related location: this proposition could not be proved (pointing into `Join`) | the failing goal is `Join(…)`, and the part shown is the `forall` in its body | the done-part invariant: from it the verifier gets `Join` by itself (W2) |
| this invariant could not be proved to be maintained by the loop | invariant + guard at the start of the body, then the body, do not give the invariant again | the untouched-part invariant (R3), or a value the loop changes was read inside it: take a snapshot before the loop (R2, W1) |
| this loop invariant could not be proved on entry | the invariant is false before the first pass | `old` in an invariant is the method's start, not the loop's (R1); fix the invariant at `i = 0` |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| assignment to array element is not allowed in this context, because the statement is in a ghost context | the `if` guard (or the value) uses `old(…)`, which is ghost: code that reads it may not write the array | a local snapshot `var la := id[a];` before the loop (R2) |

---

## Part 1 · `Union`

Statement: given a label array `id` and two elements `a, b < id.Length`, change `id` in place so
that `Join(old(id[..]), id[..], a, b)` holds: the classes afterwards are the classes before, with
`a`'s and `b`'s merged. Do it with one loop over `id`. `old(id[..])` is the contents of `id` when
`Union` started.

### Talking about the start

**R1 · `old(e)`** changes the **goal** it appears in: it is `e` evaluated in the state where the
**method** started, in an `ensures`, an invariant or an `assert` alike. Inside a loop it is still the
method's start, not the loop's: in the guide `a[0]` is incremented once before the loop, and the
invariant must count that increment. `old(a[..])` is the whole starting contents as a sequence:
its cell `k` is `old(a[k])`. Placeholders: `a: array<int>` with `a.Length > 0`, the loop counter
`i`.

| Experiment | Verifier |
|---|---|
| off R1 `invariant a[0] == old(a[0]) + 1 + i` | ✗ postcondition `ensures a[0] == old(a[0]) + 3` |
| probe `invariant a[0] == old(a[0]) + i` | ✗ invariant on entry `invariant a[0] == old(a[0]) + i` |
| probe `assert old(a[..])[0] == old(a[0]);` | ✓ known |

The probed invariant fails on entry because the loop starts one increment after the method does.
The last probe is why the exercise's `Join(old(id[..]), id[..], a, b)` can be proved from
invariants about single cells `old(id[k])`: the verifier reads cell `k` of `old(id[..])` as
`old(id[k])` by itself.

### Reading a value that will change

**R2 · a snapshot `var v := a[j];`** changes the **context**: `v == a[j]` at that point, and `v` is a
local, so later writes to the array do not touch it. After `a[j]` is overwritten, `v` still holds
the value from before (here `v == old(a[j])`, because nothing was written before the snapshot),
and `a[j]` does not. Placeholders: `a: array<int>`, `j < a.Length`, the result `r`.

| Experiment | Verifier |
|---|---|
| probe `assert v == old(a[j]);` | ✓ known |
| probe `assert a[j] == old(a[j]);` | ✗ unknown |
| probe `r := a[j];` | ✗ postcondition `ensures a[j] == 0 && r == old(a[j])` |

The last probe reads the cell after it was overwritten, so `r` is `0`, not the old value. The
snapshot needs no invariant in a loop: the loop does not assign `v`, so `v == old(a[j])` stays
known (W1).

### Changing an array in place

**R3 · the done-part / untouched-part invariants** change the **context** at the loop head. A loop
that writes the array `a` forgets every cell of `a` there. Two invariants give the cells back:

- the **done part**: `forall k :: 0 <= k < i ==> a[k] == F(old(a[k]))`, every visited cell holds its
  new value, written in terms of its old value. At `i = a.Length` it is the postcondition;
- the **untouched part**: `forall k :: i <= k < a.Length ==> a[k] == old(a[k])`, every cell not yet
  visited is unchanged. This is what the body knows about `a[i]` when it reads it.

A body that writes only on some passes (an `if` with no `else`) is fine: on the other passes
`a[i] == old(a[i])` from the untouched part already is the new value. The pair can be written as
one invariant over all cells, `a[k] == if k < i then F(old(a[k])) else old(a[k])`; it works the
same. Placeholders: `a: array<int>`, the rule `F(x) = if x < 0 then 0 else x` (clamp negatives).

| Experiment | Verifier |
|---|---|
| off R3 `invariant forall k :: 0 <= k < i ==> a[k] == (if old(a[k]) < 0 then 0 else old(a[k]))` | ✗ postcondition `ensures forall k :: 0 <= k < a.Length ==> a[k] == (if old(a[k]) < 0 then 0 else old(a[k]))` |
| off R3 `invariant forall k :: i <= k < a.Length ==> a[k] == old(a[k])` | ✗ invariant maintained `invariant forall k :: 0 <= k < i ==> a[k] == (if old(a[k]) < 0 then 0 else old(a[k]))` |
| probe `assert a[i] == old(a[i]);` | ✓ known |

Without the untouched part the error lands on the **done** part: the body reads `a[i]`, which the
verifier no longer knows to be `old(a[i])`, so it cannot show that cell `i` gets its new value.

### Worked combinations

**W1 · R2 + R3: shift so that position `j` becomes 0.** Subtract the old `a[j]` from every entry.
Position `j` is itself one of the entries, so after its pass `a[j]` is `0`: the amount must be read
once, before the loop (R2), and the loop uses the snapshot `v`. The invariants are R3's pair.

| Experiment | Verifier |
|---|---|
| off W1 `invariant forall k :: 0 <= k < i ==> a[k] == old(a[k]) - v` | ✗ postcondition `ensures forall k :: 0 <= k < a.Length ==> a[k] == old(a[k]) - old(a[j])` |
| off W1 `invariant forall k :: i <= k < a.Length ==> a[k] == old(a[k])` | ✗ invariant maintained `invariant forall k :: 0 <= k < i ==> a[k] == old(a[k]) - v` |
| probe `assert a[j] == v;` | ✗ unknown |
| probe `v := a[j];` | ✗ postcondition `ensures forall k :: 0 <= k < a.Length ==> a[k] == old(a[k]) - old(a[j])` · ✗ invariant maintained `invariant forall k :: 0 <= k < i ==> a[k] == old(a[k]) - v` |

The probe `v := a[j];` re-reads the cell on every pass, which is the classic bug: once the loop has
passed `j`, it reads `0`. The verifier reports it because `v` is now assigned in the loop, so
`v == old(a[j])` is no longer known, and it is in fact false on later passes.

**W2 · R1 + R3: a pairwise postcondition from a pointwise invariant.** Adding `d` to every entry keeps
which entries are equal: `a[x] == a[y]` exactly when `old(a[x]) == old(a[y])`. The loop needs only
R3's pointwise pair. At `i = a.Length` the done part gives every cell's new value, and the
verifier derives the statement about every pair `x, y` with no further step.

| Experiment | Verifier |
|---|---|
| off W2 `invariant forall k :: 0 <= k < i ==> a[k] == old(a[k]) + d` | ✗ postcondition `ensures forall x, y :: 0 <= x < a.Length && 0 <= y < a.Length ==> (a[x] == a[y] <==> old(a[x]) == old(a[y]))` |
| probe `assert forall k :: 0 <= k < a.Length ==> a[k] == old(a[k]) + d;` | ✓ known |

The exercise combines the two: W1's snapshot of a cell the loop will change (two of them, `la` and
`lb`), R3's pair with a conditional body, and W2's pairwise conclusion (`Join`) from the done part.

## Traps

- **`id[a]` changes during the loop.** `a` is in `a`'s class, so the loop relabels position `a`
  too. A body `if id[i] == id[a] { id[i] := id[b]; }` relabels correctly only up to position `a`,
  then compares with the new label. It really is wrong (for `id = [0, 0, 1]`, `a = 0`, `b = 2` it
  leaves `[1, 0, 1]`), and the verifier reports "not maintained" on the done part. Read
  `la, lb := id[a], id[b]` before the loop (R2, W1).
- **`old(…)` is ghost.** `if id[i] == old(id[a]) { id[i] := old(id[b]); }` is rejected before
  verification ("assignment to array element is not allowed in this context, because the
  statement is in a ghost context"). Compiled code needs a local snapshot.
- **The untouched part is needed** (R3). Without it the error is on the *done* part: the body reads
  `id[i]`, which the verifier no longer knows to be `old(id[i])`.
- **`old` in an invariant is the method's start** (R1), not the loop's. Here nothing is written
  before the loop, so the two agree; write the invariants with `old`, and the snapshot is known to
  be `la == old(id[a])` with no step.
- **`la == lb` needs no special case.** Then `a` and `b` are already in one class, the loop changes
  nothing, and `Join` holds because merging a class with itself changes nothing.
- **The spec says what the classes are, not which label survives.** Relabelling `b`'s class to `la`
  instead meets it just as well.
- **The spec cannot require a loop.** An aggregate `forall` statement (one simultaneous
  assignment to every cell, with no loop) also meets it, because all its right-hand sides are read
  in the state before the statement. That is correct code, but it is not the exercise: write the
  loop: an in-place loop that overwrites a cell it still needs is what this problem teaches. (The
  hard union-find problem, H041, reuses the `Join` spec, not this loop.)
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows. Look for the missing fact (the W1 probe `v := a[j];` is the exception: there the
  program is wrong).

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a value at the method's start | `old(a[k])`, `old(a[..])` (also in invariants: still the method's start) | R1 |
| keep a cell's value the loop will overwrite | `var v := a[j];` before the loop | R2 |
| a loop that changes `a` in place | `for i := 0 to a.Length` with the done and untouched invariants | R3 |
| done part | `invariant forall k :: 0 <= k < i ==> a[k] == F(old(a[k]))` | R3 |
| untouched part | `invariant forall k :: i <= k < a.Length ==> a[k] == old(a[k])` | R3 |
| both in one invariant | `invariant forall k :: 0 <= k < a.Length ==> a[k] == if k < i then F(old(a[k])) else old(a[k])` | R3 |
| change some cells only | `if c { a[i] := e; }` (no `else`; the untouched part covers the other passes) | R3 |
| a statement about every pair | prove the pointwise new value first; the pairwise `forall x, y` follows | W2 |
| `x` and `y` in one class | `id[x] == id[y]` | |
| merge the classes of `a` and `b` | relabel every `la` to `lb` (`la, lb` read before the loop) | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
