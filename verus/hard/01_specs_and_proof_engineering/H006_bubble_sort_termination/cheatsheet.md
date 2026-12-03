# H006 · Bubble sort as a terminating spec: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `spec fn` with `decreases`, `proof fn` with `requires`/`ensures`,
`assert`, a lemma call; a recursive `proof fn` as an induction (M006, M007); a broadcast lemma with
its `#[trigger]` and `broadcast use` (E078); `decreases .. via` with a `#[via_fn]` (M008).
**New here:** a termination measure that is itself a spec fn (`decreases inv(s) via …`), proved
by a counting lemma; a via fn whose branch condition comes from a `let`; induction along a
via-terminated recursion with the same spec-fn measure; an induction from `from` up to the end
(`decreases s.len() - from`); splitting a sequence into pushes with `=~=` so a broadcast lemma
fires down the chain; vstd's multiset facts for `update`.

**Symbols.** `gt_count(s, x)`: how many elements of `s` are greater than `x`. `inv(s)`: the number
of inversions of `s`, pairs `i < j` with `s[i] > s[j]`; both peel off the last element.
`swap(s, k)`: `s` with `s[k]` and `s[k + 1]` exchanged. `first_inv(s, from)`: the first
`k >= from` with `s[k] > s[k + 1]`, or `-1`. `s.to_multiset()`: the multiset (bag) of `s`, each
value with the number of times it occurs. In the guide, `total(s)` is the sum of `s: Seq<nat>`
and `first_pos(s, from)` the first `k >= from` with `s[k] > 0`, or `-1`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H006` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| could not prove termination (on a recursive call inside a `spec fn` with `via`) | the via fn's body ends without the decrease of the measure being known, under that call's branch | in the via fn: open the branch with `if`, call the lemma that shrinks the measure (R4) |
| could not prove termination (on a lemma's recursive call) | the lemma's own `decreases` value is not shown to shrink at the call | call the measure lemma before the recursive call (R5) |
| recursive function must have a decreases clause | a `proof fn` calls itself and has no `decreases`; nothing is verified | `decreases inv(s),` (or `s.len(),`, `s.len() - from,`) between the `ensures` and the body |
| precondition not satisfied (on a lemma call) | the caller does not know the callee's `requires`; the error points at the `requires` clause | the fact that gives it: the scan lemma for an index (R1, W1), or an `if` that opens the branch |
| postcondition not satisfied | what the verifier knows at the end does not imply that clause | the missing step: a recursive call, a `=~=` into pushes (R2, R3), a `broadcast use` (R2, R6) |
| assertion failed | the asserted fact is not known at that point | the step that would supply it |
| a ✔/✘ tree with `tmp%%` lines | the clause had a `let` or a chained comparison; Verus names the parts `tmp%%` | look at the `✘` lines that name a function of the arguments |
| note: function body check: not all errors may have been reported | Verus stopped after a few failures in one function | read the ✔/✘ tree: it marks every failed clause |

In the trees `old(s)` is the argument `s` (a `proof fn`'s parameters never change) and `s[i]` is
`s.index(i)`.

---

## Part 1 · `bsort_dec`

Statement: bsort recurses at `swap(s, k)` with `k = first_inv(s, 0)` whenever `k >= 0`, and its
measure is `inv(s)`. The body of `bsort_dec` must make `inv(swap(s, k)) < inv(s)` known there. The
milestones build that fact: the scan lemma (R1), the push lemmas and their chain (R2), the
"swap commutes with push" step (R3), and the via body itself (R4).

### An induction up to the end of the sequence

**R1 · `decreases s.len() - from` and one recursive call at `from + 1`** change the **context**:
the call gives both facts of the lemma at `from + 1`, and the verifier unfolds the scan at
`from` by itself, so nothing else is needed. The measure counts the positions left to scan, the
same measure as the scan's own definition. Placeholders: `first_pos(s, from)`, the first
positive entry at or after `from`.

| Experiment | Verifier |
|---|---|
| off R1 `r1_first_pos(s, from + 1);` | ✗ postcondition `first_pos(s, from) >= 0 ==> from <= first_pos(s, from) < s.len() && s[first_pos(s, from)] > 0` · ✗ postcondition `first_pos(s, from) < 0 ==> forall\|i: int\| from <= i < s.len() ==> s[i] == 0` · ✘ `old(s).index(i) == 0` |

In the exercise the scan is `first_inv`, and its "none found" fact can be stated pairwise
(`s[i] <= s[j]` for all `from <= i < j`): the same single call proves it.

### Two levels down a push chain

**R2 · `assert(s =~= r.push(a).push(b));`** changes the **context**. At fuel 1 the verifier
unfolds `total(s)` one level, to `total(s.drop_last()) + s.last()`, but not the next level. Written
as two pushes on `r`, `s` matches the broadcast lemma `lemma_total_push`'s trigger
`total(t.push(v))` twice, and the lemma fires down the chain. Without `broadcast use` the lemma is
not known in the function at all. Placeholders: `s` with `s.len() >= 2`,
`r = s.subrange(0, s.len() - 2)`.

| Experiment | Verifier |
|---|---|
| off R2 `broadcast use lemma_total_push;` | ✗ postcondition `total(s) == total(s.subrange(0, s.len() - 2)) + s[s.len() - 2] + s[s.len() - 1]` |
| probe `assert(total(s) == total(s.drop_last()) + s.last());` | ✓ known |
| probe `assert(total(s.drop_last()) == total(r) + s[s.len() - 2]);` | ✗ unknown |
| off R2 `assert(s =~= r.push(s[s.len() - 2]).push(s[s.len() - 1]));` | ✗ postcondition `total(s) == total(s.subrange(0, s.len() - 2)) + s[s.len() - 2] + s[s.len() - 1]` |

In the exercise the push lemmas are milestones: one for `gt_count`, one for `inv`. They must be
two lemmas: two `#[trigger]` marks in one lemma form a single trigger that needs both terms.

### An operation that commutes with push

**R3 · `assert(f(s) =~= f(s.drop_last()).push(s.last()));`** changes the **context**: when `f`
does not touch the last element, `f(s)` is `f` of the shorter sequence with the same last element
pushed. The push lemma then fires on `f(s)`, and the call on `s.drop_last()` (the induction
hypothesis, `decreases s.len()`) finishes. The case where `f` does touch the end needs its own
`=~=`. Placeholders: `f(s) = s.update(k, v)`.

| Experiment | Verifier |
|---|---|
| off R3 `assert(s.update(k, v) =~= s.drop_last().update(k, v).push(s.last()));` | ✗ postcondition `total(s.update(k, v)) + s[k] == total(s) + v` |
| off R3 `r3_total_update(s.drop_last(), k, v);` | ✗ postcondition `total(s.update(k, v)) + s[k] == total(s) + v` |
| off R3 `assert(s.update(k, v) =~= s.drop_last().push(v));` | ✗ postcondition `total(s.update(k, v)) + s[k] == total(s) + v` |

In the exercise `f` is `swap(·, k)`: it leaves the last element alone while `k + 1` is not the
last index. When it is, write both `s` and `swap(s, k)` as two pushes (R2).

### A spec-fn measure proved in a via fn

**R4 · `decreases m(s) via f`, where the measure `m` is a spec fn,** changes the **goal list**:
the termination goal of the recursive call, `m(argument) < m(s)`, is checked at the END of `f`'s
body, under the call's branch condition. `f` has no `requires` and does not know that condition:
open the branch with `if`. Nor does it know anything about `m` beyond one unfolding: call the
lemma that relates `m(argument)` to `m(s)`. Placeholders: `drain(s)` lowers `s[0]` by one until it
is 0, measure `total(s)`.

| Experiment | Verifier |
|---|---|
| probe `assert(s.len() > 0);` | ✗ unknown |
| probe `assert(total(s.update(0, (s[0] - 1) as nat)) < total(s));` | ✗ unknown |
| off R4 `r3_total_update(s, 0, (s[0] - 1) as nat);` | ✗ termination `drain(s.update(0, (s[0] - 1) as nat))` |

The error points at the recursive call in `drain`, not at `drain_dec`: the via fn has no
postcondition of its own.

### Worked combination

**W1 · R1 + R3 + R4:** `zero_all(s)` sets the first positive entry to 0 until none is left;
measure `total(s)`. Its via fn names `k = first_pos(s, 0)` (the same `let` as the spec fn), opens
the branch `k >= 0`, gets `0 <= k < s.len()` and `s[k] > 0` from the scan lemma (R1), and calls the
measure lemma at `k` (R3).

| Experiment | Verifier |
|---|---|
| off W1 `r1_first_pos(s, 0);` | ✗ precondition `r3_total_update(s, k, 0);` · ✗ termination `zero_all(s.update(k, 0))` |
| off W1 `r3_total_update(s, k, 0);` | ✗ termination `zero_all(s.update(k, 0))` |

The exercise's via fn has the same shape: `first_inv` for `first_pos`, `lemma_first_inv` for
the scan lemma, `lemma_swap_dec` (an equation, `inv(swap(s, k)) + 1 == inv(s)`) for the measure
lemma.

## Part 2 · `lemma_bsort_correct`

Statement: `bsort(s)` has the length of `s`, the same multiset, and is sorted (`s[i] <= s[j]`
for all `i < j`).

### Induction along a via-terminated recursion

**R5 · a lemma with `decreases m(s)` that follows the spec fn's recursion** changes the **goal
list**: each recursive call adds its own termination goal, `m(argument) < m(s)`. The via fn
proved that goal for the spec fn only; the lemma proves it again, by calling the measure lemma
before the recursive call. The recursive call is the induction hypothesis. Where the branch
condition is known, the spec fn unfolds one level by itself. Placeholders: `drain`, `total`.

| Experiment | Verifier |
|---|---|
| probe `assert(drain(s) == drain(s.update(0, (s[0] - 1) as nat)));` | ✓ known |
| off R5 `r3_total_update(s, 0, (s[0] - 1) as nat);` | ✗ termination `r5_drain(s.update(0, (s[0] - 1) as nat));` |
| off R5 `r5_drain(s.update(0, (s[0] - 1) as nat));` | ✗ postcondition `drain(s).len() == s.len()` · ✗ postcondition `s.len() > 0 ==> drain(s)[0] == 0` · ✘ `drain(old(s)).len() == old(s).len()` · ✘ `drain(old(s)).index(0) == 0` |

### Multisets of updates

**R6 · `broadcast use vstd::seq_lib::group_to_multiset_ensures;`** changes the **context**: the
multiset of `s.update(i, a)` becomes known (`s`'s multiset with `a` added and `s[i]` removed), as
do the multisets of a push and a remove and the multiset's size. Two updates that exchange two
values then keep the multiset with no further step. Placeholders: the exchange of `s[0]` and the
last element.

| Experiment | Verifier |
|---|---|
| off R6 `broadcast use vstd::seq_lib::group_to_multiset_ensures;` | ✗ postcondition `s.update(0, s.last()).update(s.len() - 1, s[0]).to_multiset() == s.to_multiset()` |

### Worked combination

**W2 · R5 + R1:** the lemma about `zero_all` follows its recursion with `decreases total(s)`.
The scan lemma (R1) gives the base case (no positive entry: every entry is 0) and, for the step,
the index facts the measure lemma needs; then the measure lemma and the recursive call (R5).

| Experiment | Verifier |
|---|---|
| off W2 `r1_first_pos(s, 0);` | ✗ postcondition `forall\|i: int\| 0 <= i < s.len() ==> zero_all(s)[i] == 0` · ✗ precondition `r3_total_update(s, k, 0);` · ✘ `zero_all(old(s)).index(i) == 0` |
| off W2 `r3_total_update(s, k, 0);` | ✗ termination `w2_zero_all(s.update(k, 0));` |
| off W2 `w2_zero_all(s.update(k, 0));` | ✗ postcondition `zero_all(s).len() == s.len()` · ✗ postcondition `forall\|i: int\| 0 <= i < s.len() ==> zero_all(s)[i] == 0` · ✘ `zero_all(old(s)).len() == old(s).len()` |

The exercise adds R6's `broadcast use` for the multiset clause; `swap(s, k)` is two updates that
exchange two values.

## Traps

- **The via fn does not know the branch.** `bsort_dec`'s body knows nothing about
  `first_inv(s, 0) >= 0`; `lemma_swap_dec`'s `requires` need it. Open the branch with `if` (R4).
- **The via fn does not serve the lemma.** `lemma_bsort_correct` with `decreases inv(s)` still
  needs `lemma_swap_dec` before its recursive call, or "could not prove termination" (R5).
- **Fuel 1 unfolds one level.** `gt_count(s, x)` unfolds to `gt_count(s.drop_last(), x) + …`, but
  `gt_count(s.drop_last(), x)` does not unfold again. Push lemmas plus `=~=` into pushes (R2) give
  the second level; `reveal_with_fuel(gt_count, 2)` also works but needs more `=~=` asserts.
- **One trigger per broadcast lemma.** Two `#[trigger]` marks in two `ensures` clauses of one
  broadcast lemma form ONE trigger that needs both terms: the lemma then fires almost never. Write
  one lemma per function.
- **Adjacent comparisons in a `forall` make a matching loop.** `forall|k| … ==> s[k] <= s[k + 1]`
  with trigger `s[k]` creates `s[k + 1]`, which fires again: Verus refuses to pick a trigger, and
  with a forced one the solver can run out of resources. State sortedness pairwise
  (`s[i] <= s[j]` for `i < j`), as `sorted` does.
- **`first_inv` takes `from: int`.** Its `decreases s.len() - from` is an `int`; the lemma about it
  needs `requires 0 <= from` to index `s[from]` meaningfully.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a lemma about a scan from `from` | `decreases s.len() - from,` and one call at `from + 1` | R1 |
| unfold a right-peeling spec fn two levels | `broadcast use lemma_f_push;` + `assert(s =~= r.push(a).push(b));` | R2 |
| one push lemma per spec fn | `broadcast proof fn lemma_f_push(s, v) ensures #[trigger] f(s.push(v)) == …` | R2 |
| an operation away from the end | `assert(g(s) =~= g(s.drop_last()).push(s.last()));` + the call on `s.drop_last()` | R3 |
| prove a spec-fn measure decreases | in the via fn: `let k = …; if k >= 0 { lemma_scan(..); lemma_measure(s, k); }` | R4, W1 |
| induct along a via-terminated recursion | `decreases m(s),` + the measure lemma + the recursive call | R5, W2 |
| multiset of an update or a swap | `broadcast use vstd::seq_lib::group_to_multiset_ensures;` | R6 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
