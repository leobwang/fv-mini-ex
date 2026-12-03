# M035 · Reverse in place: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `while` loops with invariants and
`decreases`, `usize`, `Vec` and its view `v@`, indexing `v[i]`. **New here:** a `&mut` parameter
with `old(v)`/`final(v)`, the mirror index `n - 1 - i`, `Vec::set`, a swap through two locals, and
loop invariants that relate the current `v` to `old(v)` region by region.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M035` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | an invariant that covers the missing region (R4), or the missing write (R5, R6) |
| precondition not satisfied, pointing at `v[i]` or `v.set(i, ..)` | the verifier does not know `i < v.len()` there | inside a loop that changes `v`: the invariant `v.len() == n` (R3); after a call: an `ensures` about `final(v).len()` (R1) |
| invariant not satisfied at end of loop body | invariant + guard at the start of the body, then the body, do not give the invariant for `i + 1` | usually a missing "untouched part" invariant: the body read an entry the verifier no longer knows (R4) |
| invariant not satisfied before loop | the invariant is false at the start | fix the start values or the invariant at `i = 0` |
| possible arithmetic underflow/overflow | an exec `+ - *` may leave its type's range; for `n - 1 - i` on `usize`, it may go below 0 | a bound that keeps `i < n` (R2) |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| loop must have a decreases clause | an exec `while` loop needs a termination measure | `decreases n / 2 - i` (the guard's distance to its bound) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |
| note: automatically chose triggers for this expression … low confidence | information about a `forall`, not an error; only the `verification results:: N verified, M errors` line counts | nothing |

In the trees Verus writes `v.len()` as `spec_vec_len(v)` and `v[k]` as `v.view().index(k)`. For a
`&mut` parameter, `final(v)` is `mut_ref_future(old(v))` and `old(v)` is `mut_ref_current(old(v))`;
a plain parameter `i` at entry is `old(i)`.

---

## Part 1 · `reverse`

Statement: reverse `v` in place. With `n = old(v).len()`, afterwards `v` has length `n` and position
`i` holds what position `n - 1 - i` held at entry.

### The contract

**R1 · a `&mut w` parameter with `old(w)` and `final(w)`** changes the **goal list** of the function
and what its **callers** know. `old(w)` is `w` at entry and `final(w)` is `w` at exit; in the body
`w` is the current value (at the start it equals `old(w)`). A caller knows about `w` afterwards only
what the `ensures` say about `final(w)`: if they do not keep the length, the caller cannot even
index `w`. Placeholders: `w: &mut Vec<u64>`, a callee `r1_halve_first` that halves `w[0]`, and a
caller that reads `w[1]` afterwards.

| Experiment | Verifier |
|---|---|
| off R1 `final(w).len() == old(w).len(),` | ✗ precondition `w[1]` |
| probe `assert(w.len() == old(w).len());` | ✓ known |
| probe `assert(w[1] == old(w)[1]);` | ✗ unknown |

The second probe is in the caller: the callee leaves `w[1]` alone, but its `ensures` do not say so,
so the caller does not know it.

### The loop bound and the mirror index

**R2 · the mirror index `n - 1 - i` on `usize`** adds an **overflow** goal: it goes below 0 unless
`i < n`. A bound `i < n / 2` gives more: `i < n - 1 - i`, so `i` and its mirror are two different
entries, and the left part never meets the right part. Placeholders: `n i: usize`, the mirror
`j = n - 1 - i`.

| Experiment | Verifier |
|---|---|
| off R2 `i < n / 2,` | ✗ overflow `n - 1 - i` · ✗ postcondition `i < j,` · ✘ `0 <= clip(usize, n - 1) - i` |
| probe `assert(i + 1 < n - i);` | ✓ known |

The overflow appears twice in the output, once for each subtraction: the first error underlines
`n - 1` (it underflows when `n == 0`), the second underlines `(n - 1) - i`. The ✔/✘ tree under the
second error shows its 32-bit and 64-bit cases of `usize`. `clip(usize, n - 1)` is `n - 1` wrapped
into `usize`.

### What the loop must remember

**R3 · the invariant `w.len() == n`** changes the **goal list**: a loop that changes `w` forgets
everything about `w`, its length included. `set` keeps the length, but only the invariant carries
that from one pass to the next. Without it every `w[i]` and `w.set(i, ..)` in the body loses its
precondition. Placeholders: `w: &mut Vec<u64>` set to zeros, `n = w.len()` taken before the loop.

| Experiment | Verifier |
|---|---|
| off R3 `w.len() == n,` | ✗ precondition `w.set(i, 0);` · ✗ invariant maintained `forall\|k: int\| 0 <= k < i ==> w[k] == 0,` · ✗ postcondition `final(w).len() == old(w).len(),` · ✗ postcondition `forall\|k: int\| 0 <= k < final(w).len() ==> final(w)[k] == 0,` |
| probe `assert(i < w.len());` | ✓ known |

**R4 · `old(w)` in an invariant: the done part and the untouched part** change the **goal list**. A
loop that rewrites `w` entry by entry keeps two facts about `w` against `old(w)`: the **done** part
`forall|k: int| 0 <= k < i ==> w[k] == F(old(w), k)` and the **untouched** part
`forall|k: int| i <= k < n ==> w[k] == old(w)[k]`. The body reads `w[i]` before it overwrites it;
without the untouched part the verifier does not know that this `w[i]` is still `old(w)[i]`, so it
cannot show that the done part grows by one. Placeholders: `w: &mut Vec<u64>`, every entry halved,
`F(old(w), k) = old(w)[k] / 2`.

| Experiment | Verifier |
|---|---|
| off R4 `forall\|k: int\| i <= k < n ==> w[k] == old(w)[k],` | ✗ invariant maintained `forall\|k: int\| 0 <= k < i ==> w[k] == old(w)[k] / 2,` |
| probe `assert(w[i as int] == old(w)[i as int]);` | ✓ known |

In the exercise the untouched part is the middle, between the two swapped parts, and it shrinks
from both ends.

### The swap

**R5 · `w.set(k, x)`** changes the **context**: `w@` becomes `w@.update(k, x)`. The length is
unchanged, `w[k] == x`, and every other entry keeps its value. Its precondition is `k < w.len()`.
Placeholders: `w: &mut Vec<u64>` of length 3, `k = 1`, `x = 7`. In the last probe, `s1 =~= s2` is
extensional equality of sequences: same length and equal element by element.

| Experiment | Verifier |
|---|---|
| off R5 `w.set(1, 7);` | ✗ postcondition `final(w)[1] == 7` · ✘ `(mut_ref_future(old(w))).view().index(1) == 7` |
| probe `assert(w.len() == 3);` | ✓ known |
| probe `assert(w[0] == old(w)[0]);` | ✓ known |
| probe `assert(w@ =~= old(w)@.update(1, 7));` | ✓ known |

**R6 · a swap through two locals**, `let a = w[i]; let b = w[j]; w.set(i, b); w.set(j, a);`, changes
the **context**: both entries are read before either is written. After `w.set(i, b)` the entry value
`old(w)[i]` is gone from `w`, but the local `a` still holds it. Verus supports neither
`slice::swap` nor `std::mem::replace`, so this is the way to swap. When `i == j` both writes store
the same value, and the swap is still right. Placeholders: `w: &mut Vec<u64>`, `i j: usize`, both
below `w.len()`.

| Experiment | Verifier |
|---|---|
| probe `assert(w[j as int] == old(w)[i as int]);` | ✗ unknown |
| off R6 `w.set(j, a);` | ✗ postcondition `final(w)[j as int] == old(w)[i as int]` · ✘ `(mut_ref_future(old(w))).view().index(old(j)) == (mut_ref_current(old(w))).view().index(old(i))` |
| probe `assert(a == old(w)[i as int]);` | ✓ known |

### Worked combinations

**W1 · R2 + R3 + R4:** fill `w` from both ends at once, `1` at `i` and `2` at its mirror
`n - 1 - i`, for `i < n / 2`. Invariant: the length; the done left part `[0, i)`; the done right
part `[n - i, n)`; the untouched middle `[i, n - i)`, which for odd `n` still holds the middle
entry at the end.

| Experiment | Verifier |
|---|---|
| off W1 `w.len() == n,` | ✗ precondition `w.set(i, 1);` · ✗ precondition `w.set(n - 1 - i, 2);` · ✗ postcondition `final(w).len() == old(w).len(),` |
| off W1 `forall\|k: int\| 0 <= k < i ==> w[k] == 1,` | ✗ postcondition `0 <= k < old(w).len() / 2 ==> final(w)[k] == 1,` · ✘ `(mut_ref_future(old(w))).view().index(k) == 1` |
| off W1 `forall\|k: int\| n - i <= k < n ==> w[k] == 2,` | ✗ postcondition `old(w).len() - old(w).len() / 2 <= k < old(w).len() ==> final(w)[k] == 2,` · ✘ `(mut_ref_future(old(w))).view().index(k) == 2` |
| off W1 `forall\|k: int\| i <= k < n - i ==> w[k] == old(w)[k],` | ✗ postcondition `old(w).len() % 2 == 1 ==>` · ✘ `(mut_ref_future(old(w))).view().index(spec_vec_len((mut_ref_current(old(w)))) / 2) == (mut_ref_current(old(w))).view().index(spec_vec_len((mut_ref_current(old(w)))) / 2)` |

The right part here is written over its own indices, `n - i <= k < n`. In the exercise both forms
of the right part work: over its own indices, `n - i <= k < n ==> v[k] == old(v)[n - 1 - k]`, or
over `k < i` with the mirror index, `v[n - 1 - k] == old(v)[k]`. The exercise uses the mirror form.

**W2 · R3 + R4 + R6:** swap the two halves of an even-length `w`: entry `k` with entry `k + h`,
`h = n / 2`. Invariant: the length and `h == n / 2` (restated, since the loop forgets how `h` was
made); the done parts `[0, i)` and `[h, h + i)`; the untouched parts `[i, h)` and `[h + i, n)`.
Body: the two-local swap.

| Experiment | Verifier |
|---|---|
| off W2 `forall\|k: int\| i <= k < h ==> w[k] == old(w)[k],` | ✗ invariant maintained `forall\|k: int\| 0 <= k < i ==> w[k] == old(w)[k + h],` · ✗ invariant maintained `forall\|k: int\| h <= k < h + i ==> w[k] == old(w)[k - h],` |
| off W2 `forall\|k: int\| h + i <= k < n ==> w[k] == old(w)[k],` | ✗ invariant maintained `forall\|k: int\| 0 <= k < i ==> w[k] == old(w)[k + h],` · ✗ invariant maintained `forall\|k: int\| h <= k < h + i ==> w[k] == old(w)[k - h],` |
| off W2 `w.set(i + h, a);` | ✗ invariant maintained `forall\|k: int\| 0 <= k < i ==> w[k] == old(w)[k + h],` · ✗ invariant maintained `forall\|k: int\| h <= k < h + i ==> w[k] == old(w)[k - h],` |

The exercise combines the two: W1's shape (a left part, a right part and an untouched middle,
indices `i` and `n - 1 - i`) with W2's swap, where every part is stated against `old(v)`.

## Traps

- **`n - 1 - i` on `usize` underflows when `n == 0`** (and whenever `i >= n`). The guard
  `i < n / 2` keeps it safe: it gives `i < n - 1 - i` (R2).
- **The loop forgets `v`'s length** (R3). Keep `v.len() == n` in the invariant, or every `v[..]` and
  `v.set(..)` in the body loses its precondition.
- **Read both entries before writing either** (R6). Once `v[i]` is written, its entry value is
  gone from `v`; only a local saved before the write still has it.
- **The untouched middle is not optional** (R4). The body reads `v[i]` and `v[n - 1 - i]`; without
  the middle invariant the verifier does not know they still hold their entry values, and both
  swapped parts are "not satisfied at end of loop body".
- **An exec `while` loop needs `decreases`.** Without it: "loop must have a decreases clause".
- **A bare `usize` index in spec code needs `as int`**: `old(v)[i as int]`. `n - 1 - k` with
  `k: int` is already an `int`.
- **Facts from before the loop come back after it.** `n == old(v).len()` (from `let n = v.len()`)
  is known again after the loop, so the invariant does not need it; inside the loop it is not known.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| talk about `v` at entry / at exit | `old(v)` / `final(v)` in `ensures`; plain `v` in the body | R1 |
| a mirror index that cannot underflow | loop `while i < n / 2`, index `n - 1 - i` | R2 |
| index `v` inside a loop that changes it | `invariant v.len() == n` | R3 |
| the part not yet written still holds its entry values | `invariant forall\|k: int\| i <= k < n ==> w[k] == old(w)[k]` (its range: whatever is not written yet) | R4 |
| write one entry | `v.set(k, x);` | R5 |
| swap two entries | `let a = v[i]; let b = v[j]; v.set(i, b); v.set(j, a);` | R6 |
| a termination measure for the loop | `decreases n / 2 - i` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
