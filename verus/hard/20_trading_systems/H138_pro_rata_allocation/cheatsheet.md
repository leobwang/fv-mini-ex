# H138 · Pro-rata fill allocation with FIFO residual: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `for` loops with invariants and loop
isolation, `u32`/`u64` and widening, `Vec` with `push`, `v@`, `spec fn`, `proof fn`,
`old(v)`/`final(v)` for a `&mut` parameter, and M037's running total, which unfolds a `drop_last`
spec fn with `assert(s.subrange(0, i + 1).drop_last() =~= s.subrange(0, i));`. **New here:**
`nonlinear_arith` for a product bound, for `/` and `%` by a variable, and with its own
`requires`; narrowing casts; an induction lemma about `s.update(i, x)` for `v.set`, and the
`v@.push(x).drop_last() =~= v@` step for `v.push`; a guarded
budget invariant; an invariant over two indices.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H138` checks that.
To try a SKELETON checkpoint, delete the step from a copy of your file and run
`tools/check-file <copy>`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| possible division by zero | the divisor of an exec `/` or `%` is not known to be nonzero there. Inside a loop only the invariants are known (loop isolation), so a `0 < W` from `requires` is gone | restate `0 < W` (and the other `requires` the body uses) as an invariant |
| possible arithmetic underflow/overflow | an exec `+ - *` may leave its type's range. For `x * y` of two variables the bounds of `x` and `y` are not enough | a `by (nonlinear_arith)` bound on the product before it (R1), or a bound in the invariant |
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at that return does not imply that clause | the invariant or `assert` that supplies the missing fact |
| invariant not satisfied at end of loop body | invariant + guard at the start of the body, then the body, do not give the invariant for `i + 1` | a step in the body (R5, R6, a lemma call), or a stronger invariant |
| invariant not satisfied before loop | the invariant is false at the start | fix the start values or the invariant at `i = 0` |
| assertion failed | the asserted fact is not known there. For `assert(F) by (nonlinear_arith) requires A;`: `F` does not follow from `A` alone | add the missing fact to `A` (R5) |
| requires not satisfied | a `requires` of an `assert … by (nonlinear_arith)` is not known at that point | the step that proves it, before the assert |
| note: recommendation not met: value may be out of range of the target type | a narrowing cast (`q as u32`) whose value is not known to fit, printed beside the error it causes | make the bound known before the cast (R3) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |
| note: automatically chose triggers … low confidence | information about a `forall`, not an error; only the `verification results:: N verified, M errors` line counts | nothing |

In the trees Verus writes `v.len()` as `spec_vec_len(v)`, `v[k]` as `v.view().index(k)` and
`x as u128` as `clip(u128, x)`. `old(x)` is a parameter as passed. For a `&mut v` parameter,
`mut_ref_current(old(v))` is `old(v)` and `mut_ref_future(old(v))` is `final(v)`. `tmp%` is a
temporary that holds an operand already computed, such as `v[i]` in `v[i] + 1`.

---

## Part 1 · `allocate`

Statement: `resting` holds the sizes `w_i > 0` of the orders at one price level, oldest first,
with `1 <= n <= 64` orders and `W = sum(resting)`. A fill of `f <= W` lots is split pro rata:
order `i` gets its floor share `base_i = (f * w_i) / W` or one more, and the `f - sum(base)`
leftover lots go one each, FIFO, to the earliest orders whose share was rounded down
(`frac_i = (f * w_i) % W != 0`). `frac_sum(resting@, f, k)` is `frac_0 + ... + frac_(k-1)`, a
spec fn written just above `floor_shares`. The milestones split the work: `lemma_share_bound`,
`lemma_sum_update`, `total` (W), `floor_shares` (pass 1: the bases), then `allocate` (pass 2:
the leftover lots).

### Products that do not fit in u64

**R1 · `assert(a * b <= B) by (nonlinear_arith);`** changes the **context**: the bound on a
product of two variables becomes known. Exec `x * y` adds an overflow goal, and the default solver
does not multiply bounds: `pages < 2^64` and `size < 2^32` do not tell it `pages * size < 2^128`.
`nonlinear_arith` knows the type range of every machine-typed variable it mentions, so it proves
the bound without a `requires`. Write the bound over `int` (`(pages as int) * (size as int)`).
Placeholders: `pages: u64`, `size: u32`, the product in `u128`.

| Experiment | Verifier |
|---|---|
| probe `let bad: u64 = pages * (size as u64);` | ✗ overflow `let bad: u64 = pages * (size as u64);` · ✘ `pages * clip(u64, size) < 18446744073709551616` |
| off R1 `assert((pages as int) * (size as int) <= 0xFFFF_FFFF_FFFF_FFFF * 0xFFFF_FFFF) by (nonlinear_arith);` | ✗ overflow `(pages as u128) * (size as u128)` · ✘ `clip(u128, pages) * clip(u128, size) < 340282366920938463463374607431768211456` |

### Division by a variable

**R2 · `by (nonlinear_arith)` on `/` and `%`** changes the **goal**: it proves facts about `/`
and `%` by a variable that the default solver does not know. The solver knows only the bounds
`0 <= x % d < d`. The equation `x == d * (x / d) + x % d`, and inequalities such as
`(x * k) / d <= k` under `x <= d`, need `nonlinear_arith`. Placeholders: `x: int`, the divisor
`d > 0`.

| Experiment | Verifier |
|---|---|
| probe `assert(x % d < d);` | ✓ known |
| probe `assert(x == d * (x / d) + x % d);` | ✗ assertion `assert(x == d * (x / d) + x % d);` |
| off R2 `assert(x == d * (x / d) + x % d) by (nonlinear_arith) requires 0 < d;` | ✗ postcondition `x == d * (x / d) + x % d` |

**R3 · a narrowing cast `q as u16`** changes the **context** only where `q`'s bound is known:
then the result equals `q`. Otherwise its value is unknown, and the failure shows up later, at
whatever needs the value, with "note: recommendation not met: value may be out of range of the
target type" beside it. Here the bound `total / n <= 1000` needs R2. Placeholders: `total: u64`,
`n: u64` with `total <= 1000 * n`.

| Experiment | Verifier |
|---|---|
| probe `assert(q <= 1000);` | ✗ assertion `assert(q <= 1000);` |
| off R3 `assert(q <= 1000) by (nonlinear_arith) requires q == total / n, total <= 1000 * n, 0 < n;` | ✗ postcondition `a == total / n` |

In the exercise the bound comes from a lemma call: `lemma_share_bound` gives `q <= w` before
`q as u32`.

### One entry changes, or one is added: `=~=` steps

**R4 · a lemma about `s.update(i, x)`, proved by induction,** changes the **context** where it
is called. After `v.set(i, x)`, `v@` is the old `v@.update(i, x)`, and a recursive spec fn over
`v@` says nothing about it until a lemma does. `evens` peels the last entry, so the proof splits
on whether `i` is the last index. If it is, `s.update(i, x)` without its last entry is
`s.drop_last()`. If not, it is `s.drop_last().update(i, x)`, and the recursive call is the
induction hypothesis. Each `=~=` makes the verifier compare the two sequences entry by entry.
Placeholders: `s: Seq<u32>`, `ev(x)` = 1 for an even `x`, 0 for an odd one, `evens(s)` = how
many entries are even.

| Experiment | Verifier |
|---|---|
| off R4 `assert(s.update(i, x).drop_last() =~= s.drop_last());` | ✗ postcondition `evens(s.update(i, x)) == evens(s) - ev(s[i]) + ev(x)` |
| off R4 `assert(s.update(i, x).drop_last() =~= s.drop_last().update(i, x));` | ✗ postcondition `evens(s.update(i, x)) == evens(s) - ev(s[i]) + ev(x)` |
| off R4 `r4_evens_update(s.drop_last(), i, x);` | ✗ postcondition `evens(s.update(i, x)) == evens(s) - ev(s[i]) + ev(x)` |

Call the lemma with `v@` **before** `v.set` changes it (W1).

The same unfolding is needed after `v.push(x)`, without a lemma. Then `v@` is the old
`v@.push(x)`, and `evens` of it unfolds to `evens(v@.push(x).drop_last()) + ev(x)`. That
`drop_last` is the old `v@` only after the step `assert(v@.push(x).drop_last() =~= v@);`,
written before the push (guide function `r4_push`). M037's subrange step does not cover it: the
exercise's pass 1 needs both, the subrange step for the prefix sum of `resting` and the push step
for `sb == sum(out@)`. Placeholders: `v: &mut Vec<u32>`, `x: u32`.

| Experiment | Verifier |
|---|---|
| off R4 `assert(v@.push(x).drop_last() =~= v@);` | ✗ postcondition `evens(final(v)@) == evens(old(v)@) + ev(x)` |

### Keeping a nonlinear invariant

**R5 · `assert(F) by (nonlinear_arith) requires A;`** changes the **goal list**: each `A` is a
goal at that point, then `F` is proved from `A` alone, plus the type ranges. Invariants and
earlier facts are not visible inside, so every fact `F` depends on goes into `A`. Placeholders:
`k: u32`, `n: u32`, the total `t: u64` with invariant `t == k * i`.

| Experiment | Verifier |
|---|---|
| probe `assert(t + k == k * (i + 1)) by (nonlinear_arith);` | ✗ assertion `assert(t + k == k * (i + 1)) by (nonlinear_arith);` |
| off R5 `assert(t + k == k * (i + 1)) by (nonlinear_arith) requires t == k * i;` | ✗ invariant maintained `t == k * i` |

The exercise's pass 1 keeps `sb * W + frac_sum(.., i) == f * sum(resting@.subrange(0, i))`
(the SKELETON writes `sum(resting@.subrange(0, i))`, the sum of the first `i` sizes, as
`sum(resting[0..i))`). Its step
names that identity and `q == (f * w) / W` in `requires`, and R2 supplies the `/`/`%` equation
inside.

### The residual runs out

**R6 · a budget invariant `left > 0 ==> left * d <= rest`** changes the **goal list**. It shows
that a count `left` runs out before the loop does. Each pass that spends one unit lowers
`left * d` by `d` (one `nonlinear_arith` step, since `d` is a variable), and lowers `rest` (the
tail `psum(c, n) - psum(c, i)`) by `c[i] < d`, so the inequality survives. The guard `left > 0`
matters: once `left` is 0 nothing more is needed, while the unguarded inequality would need
`rest >= 0`, which nothing says. At the end `rest` is 0, and `left > 0 ==> left * d >= d` rules
out `left > 0`. Placeholders: `c: &Vec<u8>` with every `c[k] < d`, `psum(s, k)` = `s[0] + ... +
s[k - 1]` (it peels the last index), the budget `r` with `r * d <= psum(c, n)`.

| Experiment | Verifier |
|---|---|
| off R6 `left > 0 ==> left * d <= psum(c@, n as int) - psum(c@, i as int),` | ✗ postcondition `left == 0` |
| probe `left * d <= psum(c@, n as int) - psum(c@, i as int),` | ✗ invariant maintained `left * d <= psum(c@, n as int) - psum(c@, i as int),` |
| probe `assert(psum(c@, i + 1) == psum(c@, i as int) + c[i as int]);` | ✓ known |
| off R6 `assert((left - 1) * d == left * d - d) by (nonlinear_arith);` | ✗ invariant maintained `left > 0 ==> left * d <= psum(c@, n as int) - psum(c@, i as int)` |
| off R6 `assert(left > 0 ==> left * d >= d) by (nonlinear_arith) requires 0 < d;` | ✗ postcondition `left == 0` |

`psum` unfolds one index by itself (the `✓ known` probe), as `frac_sum` does in the exercise.

### Worked combination

**W1 · R4 + `v.set` + priority invariants:** make the first `r` odd entries of `v` even by adding
1 to each, in index order, and return `left`, the part of `r` not used. Invariant: the entries
from `i` on are untouched; each entry before `i` is old or old + 1, and only odd ones got + 1;
while `left > 0`, every odd entry before `i` got + 1; if a later entry `j` got + 1, every odd
entry before it did too (two indices, `k < j < i`); and `evens(v@) + left` is unchanged. Body:
call the R4 lemma with `v@` before `v.set`.

| Experiment | Verifier |
|---|---|
| off W1 `forall\|k: int\| i <= k < n ==> v[k] == old(v)[k],` | ✗ overflow `let x = v[i] + 1;` · ✗ invariant maintained `forall\|k: int\| 0 <= k < i ==> v[k] == old(v)[k] \|\| (v[k] == old(v)[k] + 1 && old(v)[k] % 2 == 1)` · ✘ `tmp% + 1 < 4294967296` |
| off W1 `forall\|k: int\| 0 <= k < i ==> v[k] == old(v)[k] \|\| (v[k] == old(v)[k] + 1 && old(v)[k] % 2 == 1),` | ✗ postcondition `final(v)[k] == old(v)[k] \|\| (final(v)[k] == old(v)[k] + 1 && old(v)[k] % 2 == 1)` · ✘ `(mut_ref_current(old(v))).view().index(k) % 2 == 1` |
| off W1 `forall\|k: int\| 0 <= k < i && left > 0 && old(v)[k] % 2 == 1 ==> v[k] == old(v)[k] + 1,` | ✗ invariant maintained `forall\|k: int, j: int\| 0 <= k < j < i && v[j] == old(v)[j] + 1 && old(v)[k] % 2 == 1 ==> v[k] == old(v)[k] + 1` · ✗ postcondition `==> final(v)[k] == old(v)[k] + 1` |
| off W1 `forall\|k: int, j: int\| 0 <= k < j < i && v[j] == old(v)[j] + 1 && old(v)[k] % 2 == 1 ==> v[k] == old(v)[k] + 1,` | ✗ postcondition `&& old(v)[k] % 2 == 1 ==> final(v)[k] == old(v)[k] + 1` · ✘ `(mut_ref_future(old(v))).view().index(k) == (mut_ref_current(old(v))).view().index(k) + 1` |
| off W1 `evens(v@) + left == evens(old(v)@) + r,` | ✗ postcondition `evens(final(v)@) + left == evens(old(v)@) + r` · ✘ `evens((mut_ref_future(old(v))).view()) + left == evens((mut_ref_current(old(v))).view()) + old(r)` |
| off W1 `proof { r4_evens_update(v@, i as int, (v[i as int] + 1) as u32); }` | ✗ invariant maintained `evens(v@) + left == evens(old(v)@) + r` |

The "while `left > 0`" invariant is what keeps the two-index one: when entry `i` gets + 1, `left`
was positive, so every odd entry before `i` already had its + 1.

The exercise is W1 with `base_k` in place of `old(v)[k]`, `frac_k != 0` in place of "odd", and
`out` a local `Vec` instead of a `&mut` parameter (that is pass 2, in `allocate`), plus R6's budget
(with `W` for `d` and the `frac_sum` tail for `rest`) to show that `left` ends at 0. Pass 1
(`floor_shares`) is not in W1: it combines R1, R2, R3 and R5 around M037's running total.

## Traps

- **Exec `x * y` of two variables overflows unless the product's bound is known** (R1), even in
  `u128` with both factors far below 2^64. `(f as u128) * (w as u128)` needs the bound first.
- **`nonlinear_arith` sees only its own `requires`** (R5). An invariant you rely on inside it is
  "not known" until you list it, and the failure is "assertion failed" on the step.
- **Division by a variable is nonlinear** (R2). `0 <= x % d < d` is free; `x == d * (x / d) + x % d`
  and `(f * w) / W <= w` are not.
- **A narrowing cast does not fail where it is written** (R3). `q as u32` with an unknown bound
  gives a value the verifier knows nothing about, and the error appears later.
- **The budget invariant needs its guard** (R6). `left * W <= tail` without `left > 0 ==>` is
  true (every `frac_i >= 0`), but it cannot be proved: once `left` is 0 it needs the tail to be
  `>= 0`, which no invariant says.
- **Call the update lemma before `out.set`**, with `out@` as it is before the change (W1).
- **`v.push(x)` needs its own `=~=` step** (R4, push form). M037's
  `subrange(0, i + 1).drop_last()` step unfolds the input's prefix sum, not `sum(out@)`; without
  `assert(out@.push(q as u32).drop_last() =~= out@);` the invariant `sb == sum(out@)` fails.
- **Exec `-` can underflow.** `f - sb` needs `sb <= f`, which pass 1 must ensure.
- **The rounding boundary is part of the spec.** `out[i] == base_i + 1` only when `frac_i != 0`;
  with `f == W` every `frac_i` is 0 and every order gets exactly `w_i`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| `x * y` of two variables without overflow | `assert((x as int) * (y as int) <= X_MAX * Y_MAX) by (nonlinear_arith);` | R1 |
| the `/`, `%` equation for a variable divisor | `assert(x == d * (x / d) + x % d) by (nonlinear_arith) requires 0 < d;` | R2 |
| an exact narrowing cast | make `q <= MAX` known first (a lemma or a `nonlinear_arith` assert), then `q as u32` | R3 |
| a spec fn after `v.set(i, x)` | a lemma about `s.update(i, x)` by induction on `s.len()`, called with `v@` before the set | R4 |
| a `drop_last` spec fn after `v.push(x)` | `assert(v@.push(x).drop_last() =~= v@);` before the push | R4 |
| a nonlinear step that needs an invariant | `assert(F) by (nonlinear_arith) requires inv;` | R5 |
| show a count runs out | `invariant left > 0 ==> left * d <= rest`, then `assert(left > 0 ==> left * d >= d) by (nonlinear_arith) requires 0 < d;` | R6 |
| "the first ones got it" over two indices | `forall\|k: int, j: int\| 0 <= k < j < i && got(j) && eligible(k) ==> got(k)` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
