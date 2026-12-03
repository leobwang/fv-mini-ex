# E059 · Pigeonhole bound: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `proof fn` with `requires`/`ensures`, `assert`, calling a lemma (its
`requires` become a goal, its `ensures` known), and vstd's `Set<A>` with `s.contains(x)`,
`s.len()` and `s.subset_of(t)` (every element of `s` is in `t`). **New here:** the library lemma
`lemma_len_subset` from `vstd::set_lib`, the range set `set_int_range(lo, hi)`, and importing
named library items with `use vstd::set_lib::{…};`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E059` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under `ensures s.len() <= n`) | nothing tells the verifier how large `s` is | the lemma call that compares `s` with a set of known size (R1) |
| precondition not satisfied, pointing at the lemma call (`failed precondition` in `set_lib.rs`) | the first argument is not shown to be a subset of the second; usually the two are swapped | the smaller set first: `lemma_len_subset(small, big)` (R1) |
| assertion failed | the asserted fact is not known there | the step that would supply it |

Under the precondition error, `note: diagnostics via expansion` shows the claim it could not
prove, e.g. `b.subset_of(a)`, and below it that claim unfolded into its `forall`, with `to_iset()`
around each set: vstd defines a finite `Set` through an infinite-set type `ISet`, and `function is
uninterpreted` only means the verifier treats `contains` as a black box. (The bound variable of
that `forall` is printed as `a`, vstd's own name, even when one of your sets is also called `a`.)
Read the first line.

---

## Part 1 · `bounded_set_len`

Statement: for `n >= 0` and a set `s: Set<int>` whose every element `x` satisfies `0 <= x < n`,
`s.len() <= n`: `n` holes hold at most `n` distinct numbers.

### Comparing sizes

**R1 · `lemma_len_subset(a, b);`** changes the **context**: it puts `a.subset_of(b)` on the goal
list (its `requires`) and in return makes `a.len() <= b.len()` known. The verifier never compares
the sizes of two sets by itself, even when it knows one is inside the other. The **smaller** set is
the first argument. `a.subset_of(b)` means `forall|x| a.contains(x) ==> b.contains(x)`, and the
verifier usually proves it alone from a `requires` of that shape (W1). Import the lemma by name:
`use vstd::set_lib::lemma_len_subset;`. Placeholders: `a, b: Set<int>` with `a.subset_of(b)` and
`b.len() == 5`.

| Experiment | Verifier |
|---|---|
| probe `assert(a.len() <= b.len());` | ✗ unknown |
| probe `lemma_len_subset(b, a);` | ✗ precondition `lemma_len_subset(b, a);` |
| off R1 `lemma_len_subset(a, b);` | ✗ postcondition `a.len() <= 5,` |

The probes sit above the step: before the call the sizes are unrelated, and with the arguments
swapped the call asks for `b.subset_of(a)`, which is not known.

### The range set

**R2 · `set_int_range(lo, hi)`** is the set `{lo, lo + 1, …, hi - 1}` (vstd defines it as
`Set::<int>::range(lo, hi)`). It changes nothing by itself: its facts are already in the
**context**. `j` is in it exactly when `lo <= j < hi`, and its size is `hi - lo`, but the size
only when `lo <= hi` is known: for `hi < lo` the set is empty, not of negative size. That is the
role of the `n >= 0` in the exercise. vstd's `lemma_int_range(lo, hi)` (requires `lo <= hi`)
states the same two facts; at this pin they are known without the call. Placeholders: `lo, hi: int`.

| Experiment | Verifier |
|---|---|
| off R2 `lo <= hi,` | ✗ postcondition `set_int_range(lo, hi).len() == hi - lo,` |
| probe `assert(!set_int_range(lo, hi).contains(hi));` | ✓ known |
| probe `assert(set_int_range(lo, hi + 1).contains(hi));` | ✓ known |
| probe `assert(set_int_range(3, 8).len() == 5);` | ✓ known |

### Worked combinations

**W1 · R2 + R1 with the range set as the smaller set:** if `a` contains `0`, `1` and `2`, then
`a.len() >= 3`. The call `lemma_len_subset(set_int_range(0, 3), a)` asks for
`set_int_range(0, 3).subset_of(a)`, which the verifier proves from the `requires`
`forall|x: int| 0 <= x < 3 ==> a.contains(x)` without help (the probe), and the size `3` of the
range set comes from R2.

| Experiment | Verifier |
|---|---|
| probe `assert(set_int_range(0, 3).subset_of(a));` | ✓ known |
| off W1 `lemma_len_subset(set_int_range(0, 3), a);` | ✗ postcondition `a.len() >= 3,` |

The exercise is the other direction: an upper bound, so `s` is the smaller set and the range set the
bigger one. One call, no other step.

## Traps

- **Argument order** (R1). `lemma_len_subset(small, big)`. Swapped, the call's `requires` fails
  ("precondition not satisfied") and the postcondition still does.
- **The size of a range needs `lo <= hi`** (R2). In the exercise that is the `requires n >= 0`;
  without it the claim is false (for `n < 0`, `s` is empty and `0 <= n` fails).
- **Pick the exact range.** `set_int_range(0, n + 1)` also contains `s`, but its size `n + 1` only
  gives `s.len() <= n + 1`, and the postcondition fails.
- **`lemma_int_range` is optional at this pin** (R2). The catalog solution calls it first; the
  range facts are already known, so the one call to `lemma_len_subset` is enough. Calling it does
  no harm (import it as `vstd::set_lib::lemma_int_range`).
- **Every vstd `Set` is finite.** Do not write `s.finite()`: it is deprecated at this pin (a
  warning, "Every Set is always finite, so this is always true").
- **Import named items, not `vstd::set_lib::*`.** The problem's `use` line names the two items it
  needs; add others by name the same way.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| import the library items | `use vstd::set_lib::{set_int_range, lemma_len_subset};` | R1 |
| `a.len() <= b.len()` from `a.subset_of(b)` | `lemma_len_subset(a, b);` (smaller set first) | R1 |
| the set `{lo, …, hi - 1}` | `set_int_range(lo, hi)` (= `Set::<int>::range(lo, hi)`) | R2 |
| its size `hi - lo` | known when `lo <= hi` is known; `lemma_int_range(lo, hi)` states it | R2 |
| membership `lo <= j < hi` | known: `set_int_range(lo, hi).contains(j)` | R2 |
| a lower bound on `a.len()` | `lemma_len_subset(set_int_range(lo, hi), a);` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
