# M047 · Minimum to front: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `for` loops with invariants,
`i64`/`u8`/`usize`, `Vec` and its view `v@`, `&mut` parameters with `old(v)`/`final(v)`, `spec fn`,
`proof fn`. **New here:** `v.set` and a swap by two sets, `s.to_multiset()` with vstd's
`group_to_multiset_ensures`, an index variable kept in range, the "best so far" invariant.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

On a probe that is not an `assert`, `✗ unknown` means Verus rejects the line (the sentence under
the table says how).

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M047` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | an invariant, a missing statement (the second set, R1), or the multiset facts (R2) |
| a ✘ on `… .to_multiset() =~= … .to_multiset()` | the multiset equation is not known (`=~=` is extensional equality: the tree shows `==` on sequences and multisets this way) | `broadcast use vstd::seq_lib::group_to_multiset_ensures;` (R2) |
| precondition not satisfied (on `v[m]` or `v.set(m, …)`) | the verifier does not know `m < v.len()` there | keep `m < v.len()` in the loop invariant (R3) |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| `… swap` is not supported | Verus has no specification for `Vec::swap` / `slice::swap` | two temporaries and two sets (R1) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |
| note: automatically chose triggers for this expression … low confidence | information about a `forall`, not an error; only the `verification results:: N verified, M errors` line counts | nothing; `#![auto]` on the `forall` silences it |

In the trees Verus writes `v.len()` as `spec_vec_len(v)` and `v[k]` as `v.view().index(k)`. For a
`&mut` parameter `mut_ref_current(old(v))` is `old(v)` (`v` at the start) and
`mut_ref_future(old(v))` is `final(v)` (`v` at the end).

---

## Part 1 · `min_to_front`

Statement: given a non-empty `v: &mut Vec<i64>`, rearrange it so that `v[0]` is `<=` every element,
keeping the same length and the same multiset of elements (`final(v)` is a permutation of `old(v)`).
The intended way: find an index `m` of a minimum, then swap `v[0]` and `v[m]`.

### Changing a Vec in place

**R1 · `v.set(i, x)` and a swap by two sets** change the **context**: after `v.set(i, x)`, `v@` is
the old `v@` with position `i` replaced by `x`, that is `v@.update(i, x)`; the length and every other
position are unchanged. `set` requires `i < v.len()`. To exchange two entries read both into
temporaries first, then set each position to the other's old value (`Vec::swap` is not supported).
After both sets the verifier knows `v@` as two updates of `old(v)@`. Placeholders:
`v: &mut Vec<i64>`, indices `i j: usize` below `old(v).len()`.

| Experiment | Verifier |
|---|---|
| off R1 `v.set(j, a);` | ✗ postcondition `final(v)[j as int] == old(v)[i as int]` · ✘ `view().index(old(j)) == (mut_ref_current(old(v))).view().index(old(i))` |
| probe `assert(v@ == old(v)@.update(i as int, b).update(j as int, a));` | ✓ known |
| probe `v.swap(i, j);` | ✗ unknown |

The `v.swap` probe is rejected before verification: "`core::slice::impl&%0::swap` is not
supported".

### The multiset of a sequence

**R2 · `broadcast use vstd::seq_lib::group_to_multiset_ensures;`** changes the **context**: vstd's
facts about `s.to_multiset()` become known in the enclosing block. `s.to_multiset()` is the
multiset (bag) of the elements of `s`: each value with how often it occurs, order forgotten. Two
sequences with equal multisets are permutations of each other. Among the facts: overwriting one
position takes one copy of the old value out and puts one copy of the new value in,
`s.update(i, a).to_multiset() == s.to_multiset().insert(a).remove(s[i])`, and `push` inserts one
copy. Without the group the verifier knows nothing about `to_multiset`. Placeholders: `s: Seq<i64>`,
`0 <= i < s.len()`, `a: i64`.

| Experiment | Verifier |
|---|---|
| off R2 `broadcast use vstd::seq_lib::group_to_multiset_ensures;` | ✗ postcondition `s.update(i, a).to_multiset() == s.to_multiset().insert(a).remove(s[i])` |
| probe `assert(s.update(i, s[i]).to_multiset() == s.to_multiset());` | ✓ known |

### Finding the minimum

**R3 · `m < v.len()` in the invariant** changes the **goal list**: an index variable that the loop
may reassign is forgotten by the loop except for what the invariant says about it. With
`m < v.len()` (true at `m = 0` because `v.len() > 0`; kept by `m = i`, since `i < v.len()` in the
body) every later `v[m]` and `v.set(m, …)` has its precondition. Placeholders: `v: &Vec<i64>`, an
index `p: usize` (the guide's `p` plays the role of the exercise's `m`).

| Experiment | Verifier |
|---|---|
| off R3 `p < v.len(),` | ✗ precondition `v[p]` |

**R4 · the "best so far" invariant `forall|j: int| 0 <= j < i ==> v[j] <= best`** changes the
**goal list**: `best` beats every element already scanned. Start `best` at `v[0]` and the loop at
`1`, so it holds on entry. A pass that compares `v[i]` with `best` and keeps the better one extends
it to `j == i`. At `i == v.len()` it covers all of `v`. Placeholders: `v: &Vec<i64>` with
`v.len() > 0`, the running maximum `mx: i64` (the guide's `mx` plays the role of `best`).

| Experiment | Verifier |
|---|---|
| off R4 `forall\|j: int\| 0 <= j < i ==> v[j] <= mx,` | ✗ postcondition `forall\|k: int\| 0 <= k < v.len() ==> v[k] <= mx` |
| probe `assert(v[i as int] <= mx);` | ✗ unknown |

The probe fails: at the top of the body `v[i]` is not yet scanned, so the invariant says nothing
about it. The `if` is what makes the invariant hold for `j == i`.

### Worked combinations

**W1 · R3 + R4:** the index of the last largest element of a `Vec<u8>`. The best so far is an index
`m`, not a value: the invariant keeps `m` in range (R3) and says `v[m]` beats every scanned element
(R4).

| Experiment | Verifier |
|---|---|
| off W1 `m < v.len(),` | ✗ precondition `if v[i] >= v[m] {` · ✗ postcondition `m < v.len()` |
| off W1 `forall\|j: int\| 0 <= j < i ==> v[j] <= v[m as int],` | ✗ postcondition `forall\|k: int\| 0 <= k < v.len() ==> v[k] <= v[m as int]` · ✘ `old(v).view().index(k) <= old(v).view().index(m)` |

**W2 · R1 + R2:** rotate the first three entries left, then append `x`. The sets give `v@` as
updates of `old(v)@` (R1) and `push` adds `x` at the end; with the multiset facts enabled (R2) the
verifier sees that the multiset only gained one copy of `x`.

| Experiment | Verifier |
|---|---|
| off W2 `broadcast use vstd::seq_lib::group_to_multiset_ensures;` | ✗ postcondition `final(v)@.to_multiset() == old(v)@.to_multiset().insert(x)` · ✘ `to_multiset().insert(old(x))` |
| off W2 `v.set(2, a);` | ✗ postcondition `final(v)@.to_multiset() == old(v)@.to_multiset().insert(x)` · ✗ postcondition `final(v)[2] == old(v)[0]` |

The exercise combines the two: W1's loop shape for a minimum instead of a maximum, then one swap
by two sets with the multiset facts enabled, like W2.

## Traps

- **`Vec::swap` is not supported** by Verus. Swap with two temporaries and two `set`s (R1); read
  both values before the first `set`, or the second read sees the new value.
- **Nothing is known about `to_multiset`** until `broadcast use vstd::seq_lib::group_to_multiset_ensures;`
  (R2). Without it the permutation postcondition fails even though the code is right.
- **`m` must stay a valid index** (R3): the loop forgets everything about `m` except its invariant,
  so `m < v.len()` goes into the invariant, not only `requires v.len() > 0`.
- **`v[m as int]` in spec code:** `m` is a `usize`, and `v[k]` in an invariant takes an `int`.
- **Which `forall` fires:** the postcondition's `forall` is a goal, so its `#[trigger]` plays no
  part inside `min_to_front` (it matters only to callers). After the loop, the invariant's `forall`
  (trigger `v[j]`) fires on the term `final(v)[i]` that the postcondition mentions; no extra asserts
  are needed.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| overwrite one entry | `v.set(i, x);` (needs `i < v.len()`) | R1 |
| swap two entries | `let a = v[i]; let b = v[j]; v.set(i, b); v.set(j, a);` | R1 |
| the state after the sets | `v@ == old(v)@.update(i as int, b).update(j as int, a)` | R1 |
| facts about `s.to_multiset()` | `broadcast use vstd::seq_lib::group_to_multiset_ensures;` | R2 |
| "a permutation of the input" | `final(v)@.to_multiset() == old(v)@.to_multiset()` | R2 |
| an index the loop reassigns | `invariant m < v.len()` | R3 |
| "best beats every scanned element" | `invariant forall\|j: int\| 0 <= j < i ==> v[j] <= best` | R4 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
