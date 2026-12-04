# E094 · Heap root is the minimum: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `spec fn`, `proof fn` with `requires`/`ensures`, `if`, `assert`, `Seq`
(`s[i]`, `s.len()`), and a proof fn that calls itself on `n - 1` as an induction (E010).
**New here:** induction along a chain of computed indices (`i`, `parent(i)`, `parent(parent(i))`, …)
with an `int` measure, the floor division of spec `/`, and which terms fire a `forall` in the
context (its trigger).

- A **binary min-heap** keeps a tree in a sequence: index `0` is the root, and the entry at index
  `i > 0` has its parent at `parent(i) = (i - 1) / 2`. So the children of `k` are `2k + 1` and
  `2k + 2`. `is_heap(s)` says every entry is at least its parent's entry.
- A **trigger** is the term pattern marked `#[trigger]` in a `forall`. The verifier uses a `forall`
  fact from the context only at terms that match the pattern. `is_heap`'s pattern is the pair
  `s[parent(i)]`, `s[i]`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E094` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under `s[0] <= s[i]`) | at the end of the body the facts in force do not give the ensures: the induction hypothesis is missing, or the heap fact did not fire | the recursive call (R2), made on `parent(i)` itself (R3) |
| could not prove termination (pointing at the recursive call) | the call's argument is not shown to be `>= 0` and smaller than `i` in that branch | make the call only where the argument stays `>= 0`: `if i > 0` (R1) |
| precondition not satisfied (`failed precondition` on `0 <= i < s.len()`) | at the call, the argument is not known to be a valid index; the tree prints the chained comparison as `let tmp%% = …` lines, with `✘` on the part not proved | the same guard (R1) |
| recursive function must have a decreases clause | a proof fn calls itself without a measure. In the exercise the measure is frozen, so this appears only in the guide | `decreases i,` before the body (R1) |
| assertion failed | the asserted fact is not known there | the step that would supply it |

In the trees Verus writes the parameters of a lemma as `old(s)`, `old(i)`.

---

## Part 1 · `lemma_root_min`

Statement: for a sequence `s` of `u64` with `is_heap(s)` (every entry at index `0 < i < s.len()` is
`>=` the entry at `parent(i) = (i - 1) / 2`) and an index `0 <= i < s.len()`, prove `s[0] <= s[i]`:
the root is the minimum. The measure `decreases i` is part of the frozen signature.

### An int measure must stay >= 0

**R1 · `decreases i` on an `int`** changes the **goal list**: every recursive call adds the goal
that its argument is smaller than `i` **and** still `>= 0`. A `nat` is `>= 0` by itself; an `int`
is not, so the call must sit in a branch that keeps its argument `>= 0`. Spec `/` rounds **down**:
`(0 - 1) / 2 == -1`, so `parent(0) == -1` (Rust's exec `/` would give `0`). Placeholders:
`r1_count_down(i: int)`, which calls itself on `back2(i) = i - 2` while `i >= 2`.

| Experiment | Verifier |
|---|---|
| off R1 `decreases i,` | ✗ termination `proof fn r1_count_down(i: int)` |
| probe `if i > 0 { r1_count_down(back2(i)); }` | ✗ termination `if i > 0 { r1_count_down(back2(i)); }` |
| probe `assert((0 - 1) / 2 == -1);` | ✓ known |

Without the clause the error is "recursive function must have a decreases clause". The second probe
calls at `i == 1` too, where `back2(1) == -1` is smaller but negative: "could not prove
termination". In the exercise the guard is `i > 0`: `parent(i) >= 0` exactly when `i >= 1`.

### The recursive call is the induction hypothesis

**R2 · a recursive call on a computed index** changes the **context**: after
`r2_first_of_class(s, back2(i));` the lemma's own ensures at `back2(i)` is known, the induction
hypothesis `s[back2(i) % 2] <= s[back2(i)]`. Together with the step fact `s[back2(i)] <= s[i]`
from `rises_by_twos` it gives the ensures at `i`. The chain `i, i - 2, i - 4, …` ends at
`i % 2` (that is, `0` or `1`), where `s[i % 2] <= s[i]` holds with nothing to prove. Placeholders:
`rises_by_twos(s)` (every entry is `>=` the entry two places before it), the ensures
`s[i % 2] <= s[i]`.

| Experiment | Verifier |
|---|---|
| probe `assert(s[back2(i)] <= s[i]);` | ✓ known |
| probe `assert(s[back2(i) % 2] <= s[back2(i)]);` | ✗ unknown |
| off R2 `r2_first_of_class(s, back2(i));` | ✗ postcondition `s[i % 2] <= s[i],` |
| probe `assert(s[i % 2] <= s[back2(i)]);` | ✓ known |

The first two probes sit before the call: the step fact is already known there, the hypothesis is
not. The last probe sits after it: the hypothesis at `back2(i)`, with `back2(i) % 2 == i % 2`
worked out by the verifier. In the exercise the chain is `i, parent(i), parent(parent(i)), …`, and
it ends at the root `0`.

### Which terms fire a forall

**R3 · a `forall` fact in the context fires only at its trigger terms.** It changes the
**context** at the terms that match. `rises_by_twos`'s trigger is the pair `s[back2(i)]`, `s[i]`,
so it says something about the step into `i` only once a term `s[back2(i)]` appears. `s[i - 2]` is
the same entry, but it is not that term, so the ensures `s[i - 2] <= s[i]` does not fire it. An
assert that mentions `s[back2(i)]` does, and `back2(i) == i - 2` finishes the proof. A recursive
call on `back2(i)` (R2) puts the term in through its ensures. Placeholders: `2 <= i < s.len()`.

| Experiment | Verifier |
|---|---|
| probe `assert(s[i - 2] <= s[i]);` | ✗ unknown |
| off R3 `assert(s[back2(i)] <= s[i]);` | ✗ postcondition `s[i - 2] <= s[i],` |

The same holds in the exercise: `is_heap` fires on `s[parent(i)]` with `s[i]`, and not on
`s[(i - 1) / 2]`. A call `lemma_root_min(s, (i - 1) / 2)` proves `s[0] <= s[(i - 1) / 2]`, but the
heap fact at `i` never fires: "postcondition not satisfied".

### Worked combinations

**W1 · R1 + R2 + R3 with a lower end:** `s[j] <= s[i]` when `i - j` is even, by induction down the
chain from `i` to `j`. The call on `back2(i)` must meet its own requires, `j <= back2(i)`, so the
guard is `i > j` (with `i - j` even that means `i >= j + 2`), not `i >= 2`. The call is the
hypothesis at `back2(i)`, and it puts the trigger term `s[back2(i)]` in.

| Experiment | Verifier |
|---|---|
| probe `if i >= 2 { w1_same_class(s, j, back2(i)); }` | ✗ precondition `0 <= j <= i < s.len(),` · ✗ precondition `if i >= 2 { w1_same_class(s, j, back2(i)); }` |
| off W1 `w1_same_class(s, j, back2(i));` | ✗ postcondition `s[j] <= s[i],` |

The probe is a second call under the wrong guard: at `i == j` it would call on `j - 2 < j`.

The exercise is R2's shape with `parent` for `back2`, the root `0` as the end of every chain, and
R1's guard `i > 0`.

## Traps

- **`parent(0) == -1`, not `0`.** Spec `/` rounds down. Without a guard the call at `i == 0` gives
  "could not prove termination" and "precondition not satisfied" (R1).
- **Pass `parent(i)`, not `(i - 1) / 2`.** The values are equal, but `is_heap`'s trigger is the term
  `s[parent(i)]`. With the formula the heap fact at `i` never fires (R3).
- **Nothing else is needed.** The base case `i == 0` is `s[0] <= s[0]`, and the heap fact at `i`
  fires by itself once the call's ensures mentions `s[parent(i)]`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| recursion on an `int` index | `decreases i,` and every call's argument `>= 0` and `< i` | R1 |
| keep the argument `>= 0` | the call inside `if i > 0 { … }` (spec `(0 - 1) / 2 == -1`) | R1 |
| the fact for a smaller index | call the lemma on it: `lemma(s, parent(i));` | R2 |
| use a `forall` fact at one point | mention its trigger terms: `s[parent(i)]` and `s[i]` | R3 |
| induction with a lower end `j` | guard `if i > j`, so the call's requires still holds | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
