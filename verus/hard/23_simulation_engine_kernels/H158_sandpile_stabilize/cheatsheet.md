# H158 · Abelian sandpile: stabilization conserves grains and terminates: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics, loops with invariants, loop isolation, overflow goals and recursive sum specs
(M037); `proof fn`s that call themselves; `by (nonlinear_arith) requires …` (E148). **New here:** `/` and
`%` by a variable, multiplying an equation, what an update of one entry does to a fold, `assert forall`
to use a lemma for every entry, a `loop` whose measure is a spec function, a ghost trace of what the loop
did, and an overflow bound that comes from a conserved total.

A **fold** over a sequence is a recursive function that combines all entries into one value (`total` adds
them up). A **potential** is a number attached to a state that every step lowers; when it cannot go
below 0, the steps must stop. A **trace** is the sequence of steps taken. `&&&` in a spec fn is "and"
written as a list. In the spec, `give(g, n, r, c)` is the grid `g` after one grain arrives at row `r`,
column `c`; `off(n, r, c)` is 1 when that place is not on the table, and 0 when it is.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H158` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| decreases not satisfied at end of loop (`✗ termination` in the tables) | after one pass the measure is not known to be smaller, or not known to be `>= 0`; the message does not say which | probe both facts at the end of the body (R8) |
| postcondition not satisfied, in a recursive `proof fn` | the fact about the shorter sequence is missing, or it is about a sequence the verifier does not recognize | the recursive call, or an `=~=` (R5, R6) |
| assertion failed, on a `by (nonlinear_arith)` | the block sees only its `requires`, the types and spec fn bodies | hand over the missing fact (R3) |
| requires not satisfied, on a `by (nonlinear_arith)` | a fact you handed over is not known at that point | prove it first |
| possible arithmetic underflow/overflow, on an index such as `k - n` | the flat index is not connected to its row and column | R1, W1 |
| possible arithmetic underflow/overflow, on a counter | nothing bounds the counter | the conserved total (W2) |
| invariant not satisfied at end of loop body, on a clause about the trace | the spec fn does not unfold on the longer trace | the `=~=` of R7 |
| note: … not all errors may have been reported | Verus stops after two errors in one loop or function | fix what is listed, then save again |

In the trees Verus writes `v.len()` as `spec_vec_len(v)`, `v[k]` as `v.view().index(k)`, `old(x)` for the
parameter `x` as passed in, and `tmp%`, `tmp%%` for values it has not named. For a `v: &mut Vec`,
`mut_ref_current(old(v))` is `old(v)`, the `Vec` at the start, and `mut_ref_future(old(v))` is `final(v)`,
the `Vec` at the return. Two `✘` lines that differ only in `4294967296` and `18446744073709551616` are
Verus checking both sizes of `usize` (32 and 64 bits).

---

## Part 1 · `stabilize`

Statement: topple cells with 4 or more grains until there are none. Return the number of grains in the
sink and the ghost trace of the toppled cells. The trace must be legal, it must lead from the old grid to
the new one, and table + sink must equal the starting total. The loop also needs a proof that it stops.

### Row and column of a flat index

**R1 · `lemma_fundamental_div_mod(k, w);`** changes the **context**: `k == w * (k / w) + k % w`. For a
literal divisor the solver knows this equation. For a variable `w` it knows only bounds, such as
`0 <= k % w < w`. The lemma does not say that `k / w < n` when `k < n * w`. That follows from the equation by
`nonlinear_arith` (R3). Placeholders: locker `k`, `w` places in each corridor, so locker `k` is in corridor
`k / w` at place `k % w`.

| Experiment | Verifier |
|---|---|
| probe `assert(0 <= k % w < w);` | ✓ known |
| off R1 `lemma_fundamental_div_mod(k, w);` | ✗ postcondition `k == w * (k / w) + k % w` |

**R2 · `lemma_fundamental_div_mod_converse(x, w, c, p);`** changes the **context** in the other direction:
from `x == c * w + p` and `0 <= p < w` (its `requires`) it gives `x / w == c` and `x % w == p`. Use it when
you start from a row and a column, and a spec fn takes `/` and `%` of the flat index. Placeholders:
corridor `c`, place `p`.

| Experiment | Verifier |
|---|---|
| off R2 `lemma_fundamental_div_mod_converse(c * w + p, w, c, p);` | ✗ postcondition `(c * w + p) / w == c` · ✗ postcondition `(c * w + p) % w == p` |

### Products

**R3 · `assert(a * p + b * p == …) by (nonlinear_arith) requires a + b == …;`** changes the **context** by
an equation multiplied by `p`. To the ordinary solver, `a * p`, `b * p` and `c * p` are three unrelated
numbers. The `nonlinear_arith` block can multiply, but it does not see the function's `requires` or earlier
asserts, only what you list after `requires`. Placeholders: integers with `a + b == 3 * c - 1`.

| Experiment | Verifier |
|---|---|
| probe `assert(a * p + b * p == 3 * (c * p) - p) by (nonlinear_arith);` | ✗ assertion `assert(a * p + b * p == 3 * (c * p) - p) by (nonlinear_arith);` |
| off R3 `assert(a * p + b * p == 3 * (c * p) - p) by (nonlinear_arith) requires a + b == 3 * c - 1;` | ✗ postcondition `a * p + b * p == 3 * (c * p) - p` |

**R4 · a spec fn inside `by (nonlinear_arith)`** changes the **context** by a fact about the spec fn's
values. Facts from outside are hidden in the block, but the bodies of (non-recursive) spec fns are not. So
an identity such as `frame(x + 1) == frame(x) + 4` needs no copy of the definition. Placeholders:
`frame(x) = (x + 2) * (x + 2) - x * x`, the tiles around an `x` by `x` square.

| Experiment | Verifier |
|---|---|
| off R4 `assert(frame(x + 1) == frame(x) + 4) by (nonlinear_arith);` | ✗ postcondition `frame(x + 1) == frame(x) + 4` |

### One entry and a fold

**R5 · an update inside a fold** changes the **context** by two `=~=` facts and one recursive call. The spec
fn peels off the last entry, so there are two cases. If the changed entry is the last one, the rest is
unchanged. If not, the change happens in the rest, and the recursive call covers it. In both cases the
verifier has to be told what `s.update(j, 0).drop_last()` is. Placeholders: `lit(s)`, the number of
burning candles in the row `s`; candle `j` is put out.

| Experiment | Verifier |
|---|---|
| off R5 `assert(s.update(j, 0).drop_last() =~= s.drop_last());` | ✗ postcondition `lit(s.update(j, 0)) == lit(s) - 1` |
| off R5 `assert(s.update(j, 0).drop_last() =~= s.drop_last().update(j, 0));` | ✗ postcondition `lit(s.update(j, 0)) == lit(s) - 1` |
| off R5 `r5_put_out(s.drop_last(), j);` | ✗ postcondition `lit(s.update(j, 0)) == lit(s) - 1` |

**R6 · one entry against the whole fold** changes the **context** by the recursive call: `s[k]` is bounded by
the fold of the shorter sequence. One unfolding then relates that to the fold of `s`. For a maximum this is
all, because a maximum never gets smaller when an entry is added. A sum has this property only when the
entries are not negative. Placeholders: `peak(s)`, the highest flame.

| Experiment | Verifier |
|---|---|
| probe `assert(s[k] <= peak(s.drop_last()));` | ✗ unknown |
| off R6 `r6_below_peak(s.drop_last(), k);` | ✗ postcondition `s[k] <= peak(s)` |

**R6 for every entry · `assert forall|k: int| A(k) implies B(k) by { lemma(k); }`** changes the
**context**: inside the block `k` is arbitrary and `A(k)` is known, and after it `forall|k| A(k) ==> B(k)`
is known. The verifier does not call a lemma by itself, so a plain `assert(forall…)` is not enough. Write
`implies` here, not `==>`: with `==>` the block does not know `A(k)`, and Verus only warns.

| Experiment | Verifier |
|---|---|
| probe `assert(forall\|k: int\| 0 <= k < s.len() ==> s[k] <= peak(s));` | ✗ unknown |
| off R6 `assert forall\|k: int\| 0 <= k < s.len() implies s[k] <= peak(s) by { r6_below_peak(s, k); }` | ✗ postcondition `forall\|k: int\| 0 <= k < s.len() ==> s[k] <= peak(s)` |

### The loop

**R7 · a ghost trace:** `let ghost mut tr`, `proof { tr = tr.push(x); }` and `Ghost(tr)` in the result. The
assert `tr.push(x).drop_last() =~= tr` changes the **context**: a spec fn that peels off the last entry now
unfolds from `tr.push(x)` to `tr`, where the invariant applies. Placeholders: `spot(m)`, the place of a robot
after the moves `m`; each pass moves it by 9.

| Experiment | Verifier |
|---|---|
| off R7 `assert(tr.push(9).drop_last() =~= tr);` | ✗ invariant maintained `at == spot(tr)` |

**R8 · `loop … decreases e`, where `e` is a spec expression** changes the **goal list**: at the end of each
pass, `e` is smaller than at its start, and `e >= 0`. A pass that returns has no such goal. No program
variable has to hold `e`. When `e` is an `int` from a recursive spec fn, neither half is automatic: the first
needs a lemma about what one step does (R5), the second an induction. Both failures give the same message.
Placeholders: a loop that puts out one candle per pass, with the measure `lit(v@)`.

| Experiment | Verifier |
|---|---|
| off R8 `r5_put_out(v@, k as int);` | ✗ termination `loop` |
| probe `assert(lit(v@) >= 0);` | ✗ unknown |
| off R8 `lit_nonneg(v@);` | ✗ termination `loop` |

### Worked combinations

**W1 · R1 + R3, one row further on:** the locker straight across from locker `k` is `k + w`. The program
tests the corridor (`k / w + 1 < rows`), but the goals are about the flat index: `k + w` must fit in `usize`
and be `< rows * w`. R1 rewrites `k` as corridor and place, and one product inequality does the rest.

| Experiment | Verifier |
|---|---|
| off W1 `lemma_fundamental_div_mod(k as int, w as int);` | ✗ overflow `v[k + w]` · ✗ precondition `v[k + w]` · ✘ `k + w < 4294967296` |
| probe `assert(k + w < rows * w);` | ✗ unknown |
| off W1 `assert(w * c + p + w < rows * w) by (nonlinear_arith) requires c + 1 < rows, 0 <= p < w;` | ✗ overflow `v[k + w]` · ✗ precondition `v[k + w]` · ✘ `k + w < 4294967296` |

**W2 · R7 + a conserved total:** water moves from `a` to `b`, and the trace holds the amounts. `b + x` does
not overflow, but no bound on `b` alone says so. The invariant `a + b == a0 + b0` does: what arrives in `b`
came out of `a`, and the total fitted from the start.

| Experiment | Verifier |
|---|---|
| off W2 `a0 + b0 <= 0xFFFF_FFFF,` | ✗ overflow `b = b + x;` · ✘ `b + x < 4294967296` |
| off W2 `a + b == a0 + b0,` | ✗ overflow `b = b + x;` · ✗ postcondition `r.0 == a0 + b0` |
| off W2 `b == b0 + spot(tr),` | ✗ postcondition `r.0 == b0 + spot(r.1@)` |

In W2 the solver knows by itself that `a >= 0`, because `a` is a `u32`. In the exercise the amount left on
the table is a fold over the grid, so "it is not negative" is a fact you have to supply.

## Traps

- **The total is not a measure.** A cell in the middle of the table gives 4 grains to 4 cells, and the total
  stays the same. The number of unstable cells is not a measure either: it can go up.
- **Do not split into corner, edge and middle cells.** `weight` is 0 one step outside the table, so a grain
  that falls into the sink and a grain that lands obey the same equation for `phi`. Only the lemma about one
  arriving grain needs a case split.
- **`n * (k / n)` and `(k / n) * n`.** The library lemma gives the first, the spec uses the second. The
  solver usually sees that they are equal, but not in every version of a file. State your helper with the
  order you need, and put the change into a `nonlinear_arith` assert.
- **`k - n` in the program, `(r - 1) * n + c` in the spec.** To the solver these are unrelated until a
  helper says `(r - 1) * n == r * n - n`, and the same for `r + 1`. Without it `topple_at` fails on its
  postcondition, and perhaps on a read further down (`grid[k + 1]`), although the program is right.
- **A `nonlinear_arith` assert that is slow now and then.** An identity about `arch(n, i - 1)`, `arch(n, i)` and
  `arch(n, i + 1)` usually passes at once, and then there is nothing to do. In a few versions of the file
  (4 of 144 measured) the same assert took 3 to 15 seconds. If that happens to you, write the products out
  in the assert (`i * (n - i + 1) + …`); the solver connects them with `arch` afterwards.
- **`< ` is not enough for termination.** The measure must also be `>= 0`, and `phi` is an `int` (R8).
- **`requires` are forgotten inside the loop.** Restate the bounds, and also what the ghost copy of the
  starting grid is: without `start == ints(old(grid)@)` the postconditions about `old(grid)` fail.
- **Toppling inside `stabilize` instead of in `topple_at`** needs one more step:
  `assert(ints(grid@) =~= topple(g, n as int, k as int));`. In `topple_at` the same equality stands in the
  `ensures`, and there Verus compares the sequences cell by cell without being asked.
- **`grid[j]` and `ints(grid@)[j]`.** The precondition of `topple_at` is about `grid[j]`. State your
  `assert forall` with `grid[j]` too, or the verifier does not use it.
- **Spec fns take `int`.** From exec code write `n as int`, `k as int`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| connect `k` with `k / w` and `k % w` | `lemma_fundamental_div_mod(k, w);` | R1 |
| `/` and `%` of `c * w + p` | `lemma_fundamental_div_mod_converse(c * w + p, w, c, p);` | R2 |
| multiply an equation | `assert(a * p + b * p == …) by (nonlinear_arith) requires a + b == …;` | R3 |
| an identity about a quadratic spec fn | `assert(f(x + 1) == …) by (nonlinear_arith);` | R4 |
| a fold after one update | two cases; `assert(s.update(j, v).drop_last() =~= …);` and the recursive call | R5 |
| one entry against a fold | the recursive call for `k < s.len() - 1` | R6 |
| a lemma for every entry | `assert forall\|k: int\| 0 <= k < s.len() implies B(k) by { lemma(s, k); }` | R6 |
| record what the loop did | `let ghost mut tr`, `proof { assert(tr.push(x).drop_last() =~= tr); tr = tr.push(x); }` | R7 |
| return a ghost value | `return (sink, Ghost(tr));` | R7 |
| a loop measure that is a spec fn | `decreases e`, a lemma for "smaller", a lemma for `>= 0` | R8 |
| the entry one row further on is in range | R1, then one product inequality | W1 |
| a counter cannot overflow | the invariant `rest + counter == start`, with `rest >= 0` | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
