# H157 · Pairwise forces sum to zero: momentum is conserved exactly: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is the function or functions **rn_…** there
(**Wn**: **wn_…**). Toggle its step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `for` loops with invariants, `i32`/`i64`,
`Vec` and its view `v@`, `spec fn`, `proof fn`, `proof { }` blocks, arithmetic in spec code on `int`.
**New here:** a loop inside a loop; a bound on both sides of a signed total; sums over a rectangle, and
which of its two sizes the induction runs on; an in-place update of a `Vec`; `assert forall` with a lemma
call; sums over a prefix (`take`, `drop_last`).

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H157` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| possible arithmetic underflow/overflow | an exec `+` or `-` may leave its type's range | on a running total: a bound on both sides (R2); on entries: their range as an invariant (R1, R6) |
| precondition not satisfied, at a read `x[i]` or at `set` | the index is not known to be below the length there | restate the index range (R1), or the length of the Vec that the loop changes (R6) |
| precondition not satisfied, at a call | the caller does not know the callee's `requires` | an `assert forall` in a proof block before the call (R7) |
| invariant not satisfied before loop | the invariant is not known where the loop starts; for an inner loop, that is inside the outer loop's body | add the fact to the outer loop's invariants too (R1) |
| invariant not satisfied at end of loop body | one pass of the body does not give the invariant again | compare the code with the spec fn's step (R1), or add the missing invariant (R3, R6) |
| assertion failed, on an `assert forall` | the block in braces does not prove the claim for one arbitrary index | call the lemma for that index (R7) |
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | in an exec fn: an invariant (R1, R3, R6); in a lemma: the self-call (R4) or a `=~=` step (R8), or the statement is false (R5) |
| recursive function must have a decreases clause | a lemma or spec fn calls itself without `decreases` | `decreases k` (R4) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` parts only |

In the trees Verus writes `w.len()` as `spec_vec_len(w)`, `w[j]` as `w.view().index(j)`, `x as i32` as
`clip(i32, x)`, `s.take(k)` as `s.subrange(0, k)`, unnamed values as `tmp%`, a constant as a call (`F_MAX()`), and a parameter `p` of an
`ensures` clause as `old(p)`. For a `&mut` parameter, `mut_ref_current(old(w))` is `old(w)` and
`mut_ref_future(old(w))` is `final(w)`.

---

## Part 1 · `forces`

Statement: for positions `x` (at most 256, each within `±ARENA`), return a new `Vec<i64>` `f` with
`f[i] == force_on(x@, i)`: the sum of `pf(x[i], x[j])` over all bodies `j` other than `i`. The spec
adds up in the order `j = 0, 1, 2, …`: `force_upto(x, i, m)` is the sum over the first `m` bodies.

The guide's object is a cinema. A seat in row `r` brings `p[r]` cents (maybe negative), and 50 less in
every fourth column; `row(p, r, m)` adds up the first `m` seats of row `r`, and `hall(p, k, m)` the first
`m` seats of each of the first `k` rows.

### A running total

**R1 · `invariant s == row(p@, r, c)`** changes the **goal list**: the running total is the spec's sum
over the first `c` terms, for every `c`. A pass adds one term, and the verifier unfolds `row` by one term
by itself. What the loop does not change is forgotten as well (loop isolation), so the range of the fixed
index `r` is restated. Placeholders: `p: &Vec<i16>`, a fixed row `r`, the column `c`.

| Experiment | Verifier |
|---|---|
| off R1 `r < p.len(),` | ✗ precondition `let a = p[r] as i64;` |
| off R1 `s == row(p@, r as int, c as int),` | ✗ postcondition `s == row(p@, r as int, m as int),` |
| probe `assert(s == row(p@, r as int, c + 1));` | ✓ known |

**R2 · `-(i * K) <= t` and `t <= i * K`** change the **goal list**: a total of signed terms can leave the
type's range at either end, so it needs a bound on both sides. `K` is the largest absolute value of one
term. `i * K`, a variable times a literal or a constant, is linear, so no `nonlinear_arith` is needed.
Placeholders: `p: &Vec<i16>` with at most 1000 entries, `K = 32_768`, `t: i32`.

| Experiment | Verifier |
|---|---|
| off R2 `-(i * 32_768) <= t,` | ✗ overflow `t = t + p[i] as i32;` · ✘ `-2147483648 <= tmp% + clip(i32, tmp%)` |
| off R2 `t <= i * 32_768,` | ✗ overflow `t = t + p[i] as i32;` · ✘ `tmp% + clip(i32, tmp%) < 2147483648` |

The `✘` line names the end at which the bound is missing. Both can be written in one line, as
`-(i * K) <= t <= i * K`.

### A result that is right entry by entry

**R3 · `w.len() == i` and `forall|j: int| 0 <= j < i ==> w[j] == (rule for j)`** change the **goal
list**: every pass must keep both. The length says where the next push lands, and a push leaves the
earlier entries unchanged. Placeholders: `w: Vec<i32>`, the rule `2 * p[j]`.

| Experiment | Verifier |
|---|---|
| off R3 `w.len() == i,` | ✗ invariant maintained `forall\|j: int\| 0 <= j < i ==> #[trigger] w[j] == 2 * p[j]` · ✗ postcondition `w.len() == p.len(),` · ✘ `spec_vec_len(w) == spec_vec_len(old(p))` |
| off R3 `forall\|j: int\| 0 <= j < i ==> #[trigger] w[j] == 2 * p[j],` | ✗ postcondition `forall\|j: int\| 0 <= j < p.len() ==> #[trigger] w[j] == 2 * p[j]` · ✘ `w.view().index(j) == 2 * old(p).view().index(j)` |
| probe `assert(w[i as int] == 2 * p[i as int]);` | ✓ known |

### Worked combination

**W1 · R1 + R2:** a loop inside a loop. `t` is the total of the finished rows, `s` the total of the
current row, and each has its own invariant and its own bound. The inner loop changes neither `t` nor `r`:
after it, everything the outer body knew about them is known again. Inside it, `r < p.len()` is
forgotten. Placeholders: `p: &Vec<i16>` with at most 1000 rows, `m <= 100` columns.

| Experiment | Verifier |
|---|---|
| off W1 `t == hall(p@, r as int, m as int),` | ✗ postcondition `t == hall(p@, p.len() as int, m as int),` |
| off W1 `-(r * 4_000_000) <= t <= r * 4_000_000,` | ✗ overflow `t = t + s;` · ✘ `-9223372036854775808 <= t + s` · ✘ `t + s < 9223372036854775808` |
| off W1 `r < p.len(),` | ✗ precondition `let a = p[r] as i64;` |
| off W1 `s == row(p@, r as int, c as int),` | ✗ invariant maintained `t == hall(p@, r as int, m as int)` |
| off W1 `-(c * 40_000) <= s <= c * 40_000,` | ✗ overflow `s = s + if c % 4 == 0 { a - 50 } else { a };` · ✗ overflow `t = t + s;` · ✗ invariant maintained `-(r * 4_000_000) <= t <= r * 4_000_000` |

A missing inner invariant can show up as an error in the outer loop (rows 4 and 5). In the exercise the
inner total is not added to a grand total but pushed.

---

## Part 2 · `newton3`

Statement: `net_force(x, n) == 0` for all `n = x.len()` bodies: the forces on all bodies add up to 0.
`net_force(x, k)` adds up `force_on(x, i)` for the first `k` bodies, and each `force_on(x, i)` is a sum
over all `n` bodies.

### Induction

**R4 · a call of the lemma inside its own proof** changes the **context**: it adds the lemma's `ensures`
for `m - 1`, the induction hypothesis. `decreases m` makes the recursion legal, and `if m > 0` keeps
`m - 1` in range. The verifier unfolds `row(p, r, m)` by one term by itself, because it appears in the
goal. Placeholders: `row(p, r, m) >= -(m * 40_000)`, one half of a bound like R2's, now for the spec fn.

| Experiment | Verifier |
|---|---|
| probe `assert(m > 0 ==> row(p, r, m) == row(p, r, m - 1) + seat(p[r] as int, m - 1));` | ✓ known |
| probe `assert(row(p, r, m) >= -(m * 40_000));` | ✗ unknown |
| off R4 `if m > 0 { r4_row_bound(p, r, m - 1); }` | ✗ postcondition `row(p, r, m) >= -(m * 40_000),` |

### A sum over a rectangle

**R5 · a double sum with two sizes, `hall(p, k, m)`** changes the **context** unevenly. `hall` peels off
rows, so "one more row" is one unfolding, which the verifier does by itself. "One more column" makes each
of the `k` rows longer by one seat, and no single unfolding says that. It is a lemma, by induction on the
rows. If a statement speaks about a square (`k` and `m` equal), an induction must change both sizes at
once, so state the lemma about the rectangle, where they move one at a time. Placeholders: `k` rows, `m`
columns; `column(p, k, c)` adds up column `c` over the first `k` rows.

| Experiment | Verifier |
|---|---|
| probe `assert(k > 0 ==> hall(p, k, m) == hall(p, k - 1, m) + row(p, k - 1, m));` | ✓ known |
| probe `assert(hall(p, k, m + 1) == hall(p, k, m) + column(p, k, m));` | ✗ unknown |
| off R5 `if k > 0 { r5_add_column(p, k - 1, m); }` | ✗ postcondition `hall(p, k, m + 1) == hall(p, k, m) + column(p, k, m),` |

The exercise needs no spec fn for a column: because of Newton's third law, a column of the force table is
minus a row.

---

## Part 3 · `kick`

Statement: add `f[i]` to `v[i]` in place, for every `i`. `requires` bounds every entry of `f` and every
entry of the old `v`, so no sum overflows.

**R6 · an in-place loop over a `&mut` Vec** adds to the **goal list** a split at `i`: entries before `i`
are done, entries from `i` on are untouched. Both parts are compared with `old(w)`, the Vec at the start
of the function. The loop changes `w`, so everything else about it is forgotten, even its length. A range
that `requires` gives for `old(w)` is restated about `old(w)`; with "untouched" it covers the entry that is
read next. Placeholders: `w: &mut Vec<i64>`, the update `w[j] - 5`, `n = w.len()`.

| Experiment | Verifier |
|---|---|
| off R6 `w.len() == n,` | ✗ precondition `let y = w[i] - 5;` · ✗ precondition `w.set(i, y);` · ✗ postcondition `final(w).len() == old(w).len(),` |
| off R6 `forall\|j: int\| 0 <= j < n ==> #[trigger] old(w)[j] >= -4_000_000,` | ✗ overflow `let y = w[i] - 5;` · ✘ `-9223372036854775808 <= tmp% - 5` |
| off R6 `forall\|j: int\| 0 <= j < i ==> #[trigger] w[j] == old(w)[j] - 5,` | ✗ postcondition `forall\|j: int\| 0 <= j < old(w).len() ==> #[trigger] final(w)[j] == old(w)[j] - 5` |
| off R6 `forall\|j: int\| i <= j < n ==> #[trigger] w[j] == old(w)[j],` | ✗ overflow `let y = w[i] - 5;` · ✗ invariant maintained `forall\|j: int\| 0 <= j < i ==> #[trigger] w[j] == old(w)[j] - 5` |
| probe `assert(w[i as int] >= -4_000_000);` | ✓ known |
| probe `assert(w[i as int] == old(w)[i as int] - 5);` | ✓ known |

---

## Part 4 · `step`

Statement: `forces`, then `kick`. Each velocity grows by the force on its body, and
`total(final(v)@) == total(old(v)@)`. `total` peels off the last entry of a sequence, while `net_force`
counts bodies from 0.

### A fact about every entry

**R7 · `assert forall|j| A(j) implies B(j) by { … }`** changes the **context**. Inside the braces `j` is
one arbitrary index with `A(j)` known, and a lemma can be called for it. Afterwards the forall is known,
here as the callee's `requires`. The verifier knows each entry exactly, but it does not find a bound on a
recursive spec fn by itself, since that takes an induction. Placeholders: `w[j] == row(p@, j, 100)`, the
lemma of R4, the callee of R6.

| Experiment | Verifier |
|---|---|
| probe `assert(w.len() > 0 ==> w[0] == row(p@, 0, 100));` | ✓ known |
| probe `assert(w.len() > 0 ==> w[0] >= -4_000_000);` | ✗ unknown |
| off R7 `r4_row_bound(p@, j, 100);` | ✗ assertion `assert forall\|j: int\| 0 <= j < w.len() implies #[trigger] w[j] >= -4_000_000 by {` |

### Sums over a prefix

**R8 · `assert(s.take(k).drop_last() =~= s.take(k - 1));`** and
**`assert(s.take(s.len() as int) =~= s);`** change the **context**. `s.take(k)` is the sequence of the
first `k` elements. The first line lets the verifier unfold a last-element spec fn on it; the second turns
the full prefix into `s`. `=~=` compares element by element, and afterwards the two are equal also as
arguments of `bill`. Placeholders: `s: Seq<i64>`; `bill(s)` adds up `s[i] + 3`.

| Experiment | Verifier |
|---|---|
| off R8 `assert(s.take(k).drop_last() =~= s.take(k - 1));` | ✗ postcondition `bill(s.take(k)) == bill(s.take(k - 1)) + s[k - 1] + 3,` |
| probe `assert(bill(s) >= 1000);` | ✗ unknown |
| off R8 `assert(s.take(s.len() as int) =~= s);` | ✗ postcondition `bill(s) >= 1000,` |

### Worked combination

**W2 · R4 + R8:** two sequences related entry by entry, `b[j] == a[j] - 5`. Their bills are related for the
first `k` entries, for every `k`, by induction on `k`. Each sequence needs its own `=~=` line.

| Experiment | Verifier |
|---|---|
| off W2 `w2_every_item_cheaper(a, b, k - 1);` | ✗ postcondition `bill(b.take(k)) == bill(a.take(k)) - 5 * k,` |
| off W2 `assert(a.take(k).drop_last() =~= a.take(k - 1));` | ✗ postcondition `bill(b.take(k)) == bill(a.take(k)) - 5 * k,` |
| off W2 `assert(b.take(k).drop_last() =~= b.take(k - 1));` | ✗ postcondition `bill(b.take(k)) == bill(a.take(k)) - 5 * k,` |
| probe `assert(bill(b.take(k)) == bill(a.take(k)) - 5 * k);` | ✓ known |
| probe `assert(bill(b) == bill(a) - 5 * a.len());` | ✗ unknown |

The last row is the claim about the whole sequences: it needs the lemma at `k = a.len()` and two R8 lines.
In the exercise the difference is not a constant per entry but another sum, `net_force`.

## Traps

- **"The first `k` bodies have net force 0" is false.** In the GOAL's example the force on body 0 alone is
  2048. Only a square of the force table adds up to 0, so an induction has to change both sizes (R5).
- **`requires` are forgotten in both loops** (R1, W1). The inner loop starts inside the outer body, so what
  it needs must be in the outer invariants as well.
- **A one-sided bound is not enough** for forces of both signs (R2).
- **`d as i64` widens after the subtraction.** `x[j] - x[i]` is computed in `i32`. Here it fits, since each
  position is within `±0x10_0000`; without `wf` in the inner loop it is an overflow error.
- **The range limit is included.** Two bodies exactly `RANGE` apart still pull at each other.
- **`v[i]` in `kick` is bounded by a fact about `old(v)`** (R6). A range for the current `v[k]` is not kept
  by the loop: a sum may lie outside it.
- **Exact is not bounded** (R7). `f[i] == force_on(x@, i)` says nothing about the size of `f[i]` until a
  lemma does.
- **In a proof block, `v@` is the Vec at that point**, and `old(v)@` the one at the start of the function.
  The lemma about the two totals can only be used after the call of `kick`.
- **A bare `x.len()` in `take` is a type error** (E0308, `usize` for `int`): write `x.len() as int`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a running total for a recursive sum | `invariant s == row(p@, r as int, c as int)` | R1 |
| the range of an index fixed outside the loop | restate it: `invariant r < p.len()` | R1 |
| a signed total cannot overflow | `invariant -(i * K) <= t <= i * K` | R2 |
| "every entry pushed so far is right" | `invariant w.len() == i, forall\|j: int\| 0 <= j < i ==> #[trigger] w[j] == …` | R3 |
| a loop in a loop | a total, an equation and a bound for each of the two | W1 |
| induction on `m` | `decreases m` and `if m > 0 { lemma(…, m - 1); }` | R4 |
| a double sum, one more row | nothing: it is one unfolding | R5 |
| a double sum, one more column | a lemma by induction on the rows | R5 |
| update a Vec in place | "done" before `i`, "untouched" from `i` on, both against `old(w)`; and `w.len() == n` | R6 |
| a range for every entry before a call | `assert forall\|j: int\| … implies #[trigger] w[j] >= … by { lemma(…, j, …); }` | R7 |
| unfold a last-element spec fn on a prefix | `assert(s.take(k).drop_last() =~= s.take(k - 1));` | R8 |
| the full prefix is the sequence | `assert(s.take(s.len() as int) =~= s);` | R8 |
| two sums related entry by entry | a lemma about the first `k` entries, for every `k` | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
