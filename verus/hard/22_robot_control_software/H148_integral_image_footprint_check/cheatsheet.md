# H148 · Integral image: O(1) costmap footprint check: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics, `for` loops with invariants, loop isolation, `Vec::push`, overflow goals and
recursive sum specs (M037); `proof fn`s that call themselves; `by (nonlinear_arith) requires …`
(E147). **New here:** a table stored row by row in one `Vec`, sums over a range `lo..hi` and over a
rectangle, cutting such a sum in two, a sum that is 0, a ghost snapshot of a `Vec` that is still being
pushed to, and the order of `u32` subtractions.

A **costmap** is a grid of costs around a robot. A **footprint** is the set of cells the robot covers.
An **integral image** stores, for each corner `(x, y)`, the sum of all cells left of and above it, so any
rectangle's sum comes from four entries. `row_sum` in the spec is the sum of one row between two
columns; `rect` adds up `row_sum`s, one per row. `&&&` in a spec fn is "and" written as a list.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H148` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| possible arithmetic underflow/overflow, on an index such as `y * w + x` | the product is not known to fit in `usize` | a product bound by `nonlinear_arith` (R1) |
| possible arithmetic underflow/overflow, on `+` or `-` of table entries | nothing useful is known about the values read, or an intermediate value really is out of range | say what each entry is (R4), bound it (R3), or change the order (R7) |
| precondition not satisfied, at `v[…]` | the index is not known to be `< v.len()` | R1, or the length invariant (R5) |
| precondition not satisfied, at a lemma call | the lemma's `requires` is not known there, often because the loop forgot it | restate it in the invariant |
| postcondition not satisfied, in a recursive `proof fn` | the induction hypothesis, or the fact about the part that is added, is missing | the recursive call (R3, R6), or the lemma for the inner sum (W1) |
| invariant not satisfied before loop | the invariant is not proved for the first index, even if it is true there | a product with a constant (W2), or a fact that needs induction |
| invariant not satisfied at end of loop body | one pass does not give the invariant for the next index | the product equation (R2, W2), or the kept entries (R5) |
| assertion failed, inside `assert forall … by { … }` | the clause is not proved for an arbitrary element | split on "old or new", and give the index fact for the old ones (W2) |
| note: … not all errors may have been reported | Verus stops after two errors in one loop or function. Which two it lists can change with names or with the order of the functions, so a missing step may show another pair than a checkpoint says | fix what is listed, then save again (Verus's own flag `--multiple-errors` lists more, but `tools/check-file` does not pass it on) |

In the trees Verus writes `v.len()` as `spec_vec_len(v)`, `v[k]` as `v.view().index(k)`, `e as usize` as
`clip(usize, e)`, and `tmp%`, `tmp%%` for values it has not named. `old(x)` is the parameter `x` as passed
in. For a `w: &mut Vec`, an `ensures` writes `old(w)` for the `Vec` at the start and `final(w)` for the
`Vec` at the return; the trees print these as `mut_ref_current(old(w))` and `mut_ref_future(old(w))`. A
chained `0 <= a <= b` prints as `tmp%% <= tmp%%`.
Two `✘` lines that differ only in `4294967296` and `18446744073709551616` are Verus checking both
sizes of `usize` (32 and 64 bits).

---

## Part 1 · `build`

Statement: from the costmap `g`, compute `s` with `(h + 1) * (w + 1)` entries, where entry
`y * (w + 1) + x` is `pre(g, w, x, y)`. Its two milestones come first: `lemma_index` (an index is in
range) and `lemma_rect_bound` (a rectangle's sum is between 0 and 255 per cell).

### Products

**R1 · `assert(b * per + i < 50 * per) by (nonlinear_arith) requires …`** changes the **goal list** and
then the **context**. The index `b * per + i` (bay `b`, slot `i`, `per` slots in a bay) creates two goals
in exec code: the arithmetic must fit in `usize`, and the index must be `< rack.len()`. Both follow from
one product inequality. Verus's ordinary arithmetic treats `b * per` as one unknown number, about which it
knows only that it is non-negative (when both factors are). Inside `by (nonlinear_arith)` it multiplies
bounds, but sees only what `requires` hands over. Placeholders: `rack: &Vec<u8>` with
`rack.len() == 50 * per`, `per <= 1000`, `b < 50`, `i < per`.

| Experiment | Verifier |
|---|---|
| probe `assert(b * per >= 0);` | ✓ known |
| probe `assert(b * per <= 49 * per);` | ✗ unknown |
| off R1 `assert(b * per + i < 50 * per) by (nonlinear_arith) requires b < 50, i < per;` | ✗ overflow `rack[b * per + i]` · ✗ precondition `rack[b * per + i]` · ✘ `clip(usize, b * per) + i < 4294967296` |

**R2 · `assert(p * q == p * (q - 1) + p) by (nonlinear_arith);`** changes the **context**. `p * q` and
`p * (q - 1)` are two unrelated unknowns until this equation connects them. It is needed whenever a loop
or an induction goes from `q - 1` rows to `q`. An equation that holds for all integers needs no
`requires`. Placeholders: integers `p, q, t` with `t <= 9 * (p * (q - 1))`.

| Experiment | Verifier |
|---|---|
| probe `assert(p * q == q * p);` | ✓ known |
| off R2 `assert(p * q == p * (q - 1) + p) by (nonlinear_arith);` | ✗ postcondition `t + 9 * p <= 9 * (p * q)` |

### Sums over a range

**R3 · a `proof fn` that calls itself on `lo..hi - 1`** changes the **context**: the bound for the shorter
range becomes known. The solver unfolds the recursive spec fn one level by itself, so the bound for
`lo..hi` follows by adding one `u8`. The base case needs nothing. Prove `0 <=` and `<=` together: the
lower bound looks useless, but R7, R8 and every "part <= whole" argument need it. Placeholders:
`load(q, lo, hi)`, the sum of `q[lo], …, q[hi - 1]`.

| Experiment | Verifier |
|---|---|
| off R3 `r3_load_bound(q, lo, hi - 1);` | ✗ postcondition `0 <= load(q, lo, hi) <= 255 * (hi - lo)` |

### Knowing what an entry is

**R4 · `assert(r == tag(b, i as int));`** changes the **context**. A `forall` in the context is used only
at terms that match its trigger, the subterm marked `#[trigger]`. When the trigger is the spec fn and not
the read `rack[c]`, reading an entry tells the solver nothing. An assert that mentions the spec fn at the
right arguments creates the matching term: the `forall` fires, proves the assert, and the value of `r` is
known from there on. Placeholders: `rack: &Vec<u32>` whose entry `c` is the label
`tag(b, c) = 10 * b + c`; `b` arrives as `Ghost(b): Ghost<int>`, a parameter that exists only for proofs.

| Experiment | Verifier |
|---|---|
| probe `assert(r < 20_000);` | ✗ unknown |
| off R4 `assert(r == tag(b, i as int));` | ✗ postcondition `r < 20_000` |

The trigger of `integral` is `pre(g, w, x, y)`. A trigger on `s[y * (w + 1) + x]` would have to match an
index with arithmetic in it, which is unreliable.

### Pushing while keeping what is there

**R5 · `let ghost first = w@;` and three invariants** change the **goal list**. The snapshot `first` is a
value for proofs only, and it never changes. While the loop pushes, the invariants say: how long `w` is,
that the old entries are still those of `first`, and that the new ones, at `first.len() + i`, are right.
Facts that were known about the old entries now need no proof on each push: restate them about the
snapshot, where a push cannot touch them. Placeholders: `w: &mut Vec<u32>`, and `n` labels pushed onto it.

| Experiment | Verifier |
|---|---|
| off R5 `w.len() == first.len() + j,` | ✗ invariant maintained `forall\|k: int\| 0 <= k < first.len() ==> w[k] == first[k]` · ✗ invariant maintained `forall\|i: int\| 0 <= i < j ==> w[first.len() + i] == #[trigger] tag(0, i)` · ✗ postcondition `final(w).len() == old(w).len() + n` |
| off R5 `forall\|k: int\| 0 <= k < first.len() ==> w[k] == first[k],` | ✗ postcondition `forall\|k: int\| 0 <= k < old(w).len() ==> final(w)[k] == old(w)[k]` |
| off R5 `forall\|i: int\| 0 <= i < j ==> w[first.len() + i] == #[trigger] tag(0, i),` | ✗ postcondition `forall\|i: int\| 0 <= i < n ==> final(w)[old(w).len() + i] == #[trigger] tag(0, i)` |

### Worked combinations

**W1 · R2 + R3, a sum of sums:** `trips(q, m, n)` adds up `n` trips that each carry `load(q, 0, m)`. The
outer induction needs three things for the step: itself with one trip less, the **inner** lemma for the
trip that is added, and R2 for the product in the bound. Leave out any one and the same clause fails.
In the base case the solver cannot show `m * n == 0`, but it knows `m * n >= 0` (R1), which is enough.

| Experiment | Verifier |
|---|---|
| off W1 `w1_trips_bound(q, m, n - 1);` | ✗ postcondition `0 <= trips(q, m, n) <= 255 * (m * n)` |
| off W1 `r3_load_bound(q, 0, m);` | ✗ postcondition `0 <= trips(q, m, n) <= 255 * (m * n)` |
| off W1 `assert(m * n == m * (n - 1) + m) by (nonlinear_arith);` | ✗ postcondition `0 <= trips(q, m, n) <= 255 * (m * n)` |
| probe `assert(m * n == 0);` | ✗ unknown |

**W2 · R1 + R4 + R5, a table built row by row:** print the label of every slot of every bay into one flat
`Vec`. The outer invariant covers the finished bays, at `c * per + i`. The inner loop has R5's snapshot
(`full`) and the bay in progress, at `full.len() + i`. Afterwards one `assert forall` proves the outer
invariant for `b + 1`: an entry is either in a finished bay (then its index is below `b * per`, R1, and
the snapshot has it) or in the new one.

| Experiment | Verifier |
|---|---|
| off W2 `assert((b + 1) * per == b * per + per) by (nonlinear_arith);` | ✗ invariant maintained `w.len() == b * per` |
| probe `assert(c * per + i < w.len());` | ✗ unknown |
| off W2 `assert(0 <= c * per && c * per + i < b * per) by (nonlinear_arith) requires 0 <= c < b, 0 <= i < per;` | ✗ assertion `w[c * per + i] == #[trigger] tag(c, i) by {` |

The guide also asserts `0 * per == 0` before the loop, and that line has no row here. At the start of the
loop the solver has to see that this product is 0. Sometimes it does without help, and sometimes not: a
change elsewhere in the file can be enough to change the answer. So removing such a line from a finished
file may show no error. When "invariant not satisfied before loop" points at a product that is obviously
right, assert its value.

`build` differs from W2 in three ways: a row and a column of zeros come first, an entry is computed from
the entry one row up, and the sum needs a bound to stay in `u32`.

## Part 2 · `rect_sum`

Statement: from the integral image, return `rect(g, w, x0, y0, x1, y1)`. Its milestones cut a rectangle in
two, between rows (`lemma_split_rows`) and between columns (`lemma_split_cols`).

**R6 · cutting a sum at `m`** changes the **context** by the recursive call at `hi - 1`, with the cut `m`
the same. The spec fn peels off its **last** term, so the induction must run on `hi`: at `hi == m` the
right part is empty, and each further term is added to the whole and to the right part alike.
Placeholders: `load`, `lo <= m <= hi`.

| Experiment | Verifier |
|---|---|
| off R6 `r6_cut(q, lo, m, hi - 1);` | ✗ postcondition `load(q, lo, hi) == load(q, lo, m) + load(q, m, hi)` |

**R7 · the order of `+` and `-` on `u32`** changes the **goal list**: every single operation is a goal of
its own. That the final value fits is not enough. With `sold - back <= stock`, the value
`stock - sold + back` is fine, but computed from left to right it can pass through a negative number, and
`stock + back` can pass 2^32. Group the terms so that each difference is known to be non-negative.
Placeholders: `stock, sold, back: u32`.

| Experiment | Verifier |
|---|---|
| probe `let bad = stock - sold + back;` | ✗ overflow `let bad = stock - sold + back;` · ✘ `0 <= stock - sold` |
| probe `let bad = stock + back - sold;` | ✗ overflow `let bad = stock + back - sold;` · ✘ `stock + back < 4294967296` |

In the exercise the same two failures appear with four entries. A grouping works when each difference is
itself the sum of a rectangle: a cut (R6) shows that it is, and a lower bound of R3's kind says it is not
negative. More than one grouping has this property, and each needs its own cuts. With the cuts for another
grouping, a correct expression still fails with the overflow error.

## Part 3 · `footprint_free`

Statement: return `true` exactly when every cell of the rectangle is 0. Its milestone `lemma_zero` says
that this is the same as "the sum is 0".

**R8 · from "the sum is 0" to "each term is 0"** changes the **context** by R3's bound for the shorter
range. The solver knows `rest + last == 0` and `last >= 0`. Only with `rest >= 0` does it follow that
both are 0, and `rest >= 0` is an induction of its own. The call at `lo..hi - 1` then handles the other
terms, and its `requires` (the shorter sum is 0) is exactly what the bound made provable. Placeholders:
`load`, one index `k` in `lo..hi`.

| Experiment | Verifier |
|---|---|
| off R8 `r3_load_bound(q, lo, hi - 1);` | ✗ postcondition `q[k] == 0` · ✗ precondition `r8_zero_term(q, lo, hi - 1, k);` |

`lemma_zero` states this for all cells at once, as `sum == 0 <==> forall|…| …`. The recursive call then
gives the `<==>` for the smaller sum, and Verus proves both directions from it and the bounds.

## Traps

- **`0 <=` is half of the bound lemma.** Prove only the upper bound, and `rect_sum`, `lemma_zero` and
  the zero column of `build` are all stuck.
- **The entry of column 0 is 0, but not by unfolding.** `pre(g, w, 0, y + 1)` is a sum of `y + 1` empty
  rows, and one level of unfolding leaves `y` of them. `lemma_rect_bound` with an empty column range
  gives `0 <= … <= 255 * 0`.
- **Two row lengths.** `g` has `w` entries in a row and `s` has `w + 1`, so the index lemma is called with
  different `n`.
- **`above + left - diagonal + cell` overflows `u32`** in the intermediate sum, although the result fits.
  Widening to `u64` also works, but it reads four entries and needs an R4 assert for three of them. With
  a running total of the current row, the entry above and the cell are enough.
- **Read the entry above before adding to the running total.** The total's own overflow goal uses that the
  entry above is not negative.
- **A lemma about `rect` does not mention `pre`.** The `forall` in `integral` has `pre` as its trigger, so
  the four asserts in `rect_sum` are needed even after all the lemma calls (R4).
- **Spec fns take `int`.** From exec code write `w as int`, `x1 as int`; `w + 1` in spec code is already an
  `int`.
- **`requires` are forgotten inside loops.** `grid(…)` goes into both loops' invariants, and the inner loop
  also needs `y < h`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a flat index is in range | `assert(b * per + i < n * per) by (nonlinear_arith) requires 0 <= b < n, 0 <= i < per;` | R1 |
| one row more in a product | `assert(p * q == p * (q - 1) + p) by (nonlinear_arith);` | R2 |
| a bound on a recursive sum | `if lo < hi { bound(q, lo, hi - 1); }` with `ensures 0 <= sum <= K * (hi - lo), decreases hi - lo` | R3 |
| use a `forall` whose trigger is a spec fn | `assert(value_read == f(args));` | R4 |
| old entries survive pushes | `let ghost first = w@;` and `forall\|k: int\| 0 <= k < first.len() ==> w[k] == first[k]` | R5 |
| cut a sum at `m` | `if m < hi { cut(q, lo, m, hi - 1); }` with `decreases hi - m` | R6 |
| `u32` differences that never go below 0 | `x - (y - z)`, each bracket known to be `>= 0` | R7 |
| a zero sum has zero terms | the lower bound of the rest, then the recursive call | R8 |
| a sum of sums | the lemma itself, the lemma for the inner sum, R2 for a product | W1 |
| a table built row by row | outer: finished rows; inner: snapshot + row in progress; then `assert forall … implies … by { if old { … } }` | W2 |
| hand on a ghost value | `f(s, Ghost(g))` for a parameter `Ghost(g): Ghost<T>` | R4 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
