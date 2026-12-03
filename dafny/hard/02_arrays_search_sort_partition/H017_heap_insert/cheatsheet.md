# H017 · Binary heap insert: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`, `while` and `for` loops with invariants,
arrays, sequences and slices `s[..k]`, `old`, `multiset`, calling a lemma. **New here:** swapping
two elements in one statement, invariants that keep a multiset and an untouched tail across a loop
that writes the array, a ghost snapshot of a slice with a lemma about the updated sequence
`s[i := v]`, and an invariant that holds "everywhere except at the moving position k".

A **max-heap** stored in a sequence `s`: the parent of position `i > 0` is `(i - 1) / 2`, and every
parent is `>=` its child (`IsHeap`). `HeapExcept(s, k)` (a milestone, given in the problem) says the
same for every edge except the one from `k`'s parent to `k`, plus a bridge: `k`'s parent is `>=`
every child of `k`.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny H017` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures` | an invariant, a lemma call or an `assert` that supplies the missing fact |
| this invariant could not be proved to be maintained by the loop | invariant + guard at the start of the body, then the body, do not give the invariant again | a lemma call in the body, or a stronger invariant (the bridge in `HeapExcept`) |
| a precondition for this call could not be proved (+ related location: the lemma's `requires`) | at the call, the verifier does not know the lemma's `requires` | an invariant that carries it, or an `assert` connecting the array to the lemma's sequence |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| Verification out of resource (HeapInsert) | the verifier gave up within the resource limit; in a method with many quantifiers, a missing fact often shows up this way rather than as a named failure | supply the missing invariant, snapshot `assert` or lemma call; move reasoning about the sequence into a lemma |
| Warning: Triggers were added to this quantifier that may introduce matching loops … then "Compilation failed because warnings were found" | a quantifier mentions both `s[i]` and `s[(i - 1) / 2]`, so instances can breed more instances; warnings are errors here | add `{:trigger s[i]}` to the quantifier (see Traps) |

---

## Part 1 · `HeapInsert`

Statement: `a[..n]` is a max-heap. Write `x` at position `n` and sift it up so that `a[..n + 1]` is a
max-heap, its multiset is the old one plus `x`, and `a[n + 1..]` is unchanged.

### Swapping

**R1 · `a[i], a[j] := a[j], a[i];`** (simultaneous assignment) changes the **context**. Both
right-hand sides are read first, then both elements are written: afterwards `a[i]` is the old
`a[j]`, `a[j]` is the old `a[i]`, and every other element is unchanged. The verifier also knows by
itself that a swap keeps the multiset of the whole array. Placeholders: `a: array<int>`, indices
`i j` in range, `modifies a`.

| Experiment | Verifier |
|---|---|
| off R1 `a[i], a[j] := a[j], a[i];` | ✗ postcondition `ensures a[i] == old(a[j]) && a[j] == old(a[i])` |
| probe `assert multiset(a[..]) == multiset(old(a[..]));` | ✓ known |

### What the loop must remember

**R2 · `invariant multiset(a[..m]) == multiset(old(a[..m]))`** changes the **goal list**. A loop that
writes `a` forgets everything about `a`'s contents that is not in an invariant, even that one swap
keeps the multiset (R1). With this invariant every pass must keep the multiset of the slice (a swap
inside the slice does), and after the loop it is known. It says nothing about the elements outside
the slice: the probe shows the tail is forgotten, which is R3's job. Placeholders: `a`, `m` with
`0 < m <= a.Length`, a loop of neighbour swaps.

| Experiment | Verifier |
|---|---|
| off R2 `invariant multiset(a[..m]) == multiset(old(a[..m]))` | ✗ postcondition `ensures multiset(a[..m]) == multiset(old(a[..m]))` |
| probe `assert a[m..] == old(a[m..]);` | ✗ unknown |

**R3 · `invariant a[m..] == old(a[m..])`** changes the **goal list**. Elements the loop never writes
are forgotten too: `modifies a` lets the loop write any element, so "the tail is unchanged" must be
an invariant. It holds at the start (nothing written yet) and every pass that writes only below `m`
keeps it. In the exercise the tail is `a[n + 1..]`. Placeholders: `a`, `m` with `0 <= m <= a.Length`.

| Experiment | Verifier |
|---|---|
| off R3 `invariant a[m..] == old(a[m..])` | ✗ postcondition `ensures a[m..] == old(a[m..])` |

### Lemmas about the slice

**R4 · a ghost snapshot `ghost var s := a[..m];` and a lemma about `s[i := v]`** change the
**context**. A lemma's statement is about sequences, not arrays. Take a picture `s` of the slice
before writing, write, then call the lemma on `s`: its `ensures` speak about `s[i := v]` (`s` with
element `i` replaced by `v`), which is the slice after the write. In this small method the verifier
sees `a[..m] == s[i := v]` by itself (first probe); in a busy loop body like the exercise's, state it
with an `assert` (extensionality), or the lemma's facts do not reach the array. Before the lemma
call, the fact it gives is unknown (second probe). Placeholders: `Total(s)` = the sum of `s`, the
guide's lemma `TotalUpdate(s, i, v)`: `Total(s[i := v]) == Total(s) - s[i] + v`.

| Experiment | Verifier |
|---|---|
| probe `assert a[..m] == s[i := v];` | ✓ known |
| probe `assert Total(a[..m]) == Total(s) - s[i] + v;` | ✗ unknown |
| off R4 `TotalUpdate(s, i, v);` | ✗ postcondition `ensures Total(a[..m]) == old(Total(a[..m])) - old(a[i]) + v` |

### Worked combinations

**W1 · R1 + an "except at k" invariant:** insert `y` into the sorted `b[..len]` by writing it at
`len` and swapping it left while its left neighbour is bigger. Here the "parent" of `i` is `i - 1`.
Invariant: `SortedExcept(b[..len + 1], k)`, sorted on every edge except the one into `k`, with the
bridge over `k` fine (`b[k - 1] <= b[k + 1]`): after a swap, the element moved right to `k` must
still be `<=` what follows. The loop stops when `k == 0` or the edge into `k` is ordered (the
negated guard, probe), and the two together give `Sorted`. The exercise is the same loop on a
heap, with `HeapExcept` for `SortedExcept` and `(k - 1) / 2` for `k - 1`.

| Experiment | Verifier |
|---|---|
| off W1 `invariant SortedExcept(b[..len + 1], k)` | ✗ postcondition `ensures Sorted(b[..len + 1])` |
| probe `assert k == 0 \|\| b[k - 1] <= b[k];` | ✓ known |

On a sorted array Dafny needs no lemmas. On the heap, the tree shape makes the same reasoning too
much for one method: the exercise moves it into `SwapStep` and `HeapExceptDone` (W2's pattern).

**W2 · R1 + R4:** swap two elements of the slice `a[..m]` and keep its total. After the swap the
slice is the snapshot with two updates, `s[i := s[j]][j := s[i]]` (probe), the same form as in
`SwapStep`'s `ensures`. Each update needs its own lemma call.

| Experiment | Verifier |
|---|---|
| probe `assert a[..m] == s[i := s[j]][j := s[i]];` | ✓ known |
| off W2 `TotalUpdate(s, i, s[j]);` | ✗ postcondition `ensures Total(a[..m]) == old(Total(a[..m]))` |
| off W2 `TotalUpdate(s[i := s[j]], j, s[i]);` | ✗ postcondition `ensures Total(a[..m]) == old(Total(a[..m]))` |

The exercise combines them: W1's loop and invariant shape, with W2's snapshot, swap, `assert` and
lemma call in the body.

## Traps

- **Matching loops need `{:trigger s[i]}`.** In a quantifier that mentions both `s[i]` and
  `s[(i - 1) / 2]`, each instance creates a term that matches again. Dafny warns ("Triggers were
  added to this quantifier that may introduce matching loops"), and warnings are errors under the
  checker. Give such quantifiers `{:trigger s[i]}`, as `IsHeap` and `HeapExcept` do. Forall
  statements too: `forall i {:trigger s[i]} | 0 < i < |s| ensures … { }`.
- **Out of resource, not a named error.** In `HeapInsert`, dropping any one of the `HeapExcept`,
  multiset or tail invariants, the snapshot `assert` or a lemma call gives only "Verification out
  of resource (HeapInsert)". Read it as "a fact is missing" and check the SKELETON's list, rather
  than raising the limit.
- **The swap breaks a second edge.** Sifting up keeps "every parent `>=` child" except between `k`
  and its parent. The swap also changes the edge from `k`'s parent (now at `k`) to `k`'s children.
  That is why `HeapExcept` carries the bridge "the parent of `k` is `>=` every child of `k`"; without
  it `SwapStep`, the fact that keeps the invariant, cannot be proved.
- **State the snapshot equation in the loop body.** In a small method the verifier sees
  `a[..n + 1] == s[k := s[p]][p := s[k]]` alone (R4, W2); in the exercise's loop body it does not,
  and the run goes out of resource.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| swap two array elements | `a[k], a[p] := a[p], a[k];` | R1 |
| the parent of position `i > 0` | `(i - 1) / 2` | |
| the multiset survives a loop of swaps | `invariant multiset(a[..m]) == multiset(old(a[..m]))` | R2 |
| the part the loop never writes is unchanged | `invariant a[m..] == old(a[m..])` | R3 |
| use a lemma about sequences on an array slice | `ghost var s := a[..m];` before the write, then `Lemma(s, …);` | R4 |
| connect the slice after a swap to the snapshot | `assert a[..m] == s[i := s[j]][j := s[i]];` | R4, W2 |
| an invariant "good except at the moving position k" | `invariant SortedExcept(b[..len + 1], k)` (here `HeapExcept(a[..n + 1], k)`) | W1 |
| after `while k > 0 && C`, the loop's exit | `k == 0 \|\| !C` is known, plus the invariants | W1 |
| a quantifier over `s[i]` and `s[(i - 1) / 2]` | `forall i {:trigger s[i]} :: …` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
