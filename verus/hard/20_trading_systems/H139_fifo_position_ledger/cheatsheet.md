# H139 · FIFO position ledger: the books balance: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `while` loops with invariants and
`decreases`, `u32`/`u64`/`i128`, `Vec` and its view `v@`, `Seq`, `struct`, `spec fn`, `proof fn`.
From M037: unfolding a last-element spec fn with a `drop_last() =~=` step, and loop isolation
(the function's `requires` are not known inside a loop). From E142: `&mut` parameters with
`old`/`final`, and `Vec::remove(0)`. From M247: `by (nonlinear_arith)`. **New here:** an induction
lemma that peels the front of a sum defined from the back, a bound lemma for a recursive sum,
the invariant "what is left, finished off, gives the same end result" over a ghost snapshot,
`Vec::set` with `=~=` on the unchanged tail, and a nonlinear identity in an induction step.
Domain words: a **lot** is one purchase, `qty` shares bought at price `px` (in ticks); **FIFO**
(first in, first out) means a sale takes the oldest lots first; the **position** is the number of
shares held, and the **cost** (cost basis) what the held shares were bought for; `cash` is net
cash flow (0 at the start, negative after buys), and `realized` is the **realized PnL**, the
profit and loss locked in by sales (with a starting cash `C`, `realized` would be `C` plus it);
marking **to market** at a price `m` values the position at `m`, and the **unrealized PnL** is
that value minus the cost.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H139` checks that.
To try a step of the exercise on its own, copy the file and run `tools/check-file <copy>`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied, on `final(self).wf()`, ✘ on the balance clause `… cash + cost(…) == … realized` | the verifier does not know the new cost: a sum over the new lots was not unfolded | in `buy`, the `drop_last` step after the push; in `sell`, the books-balance invariant |
| postcondition not satisfied, on a lemma's `ensures` | the induction step is missing a fact: the recursive call, an `=~=` between two ways of cutting the sequence, or a nonlinear identity | R2, R3, R6 |
| invariant not satisfied at end of loop body | invariant + loop condition, then one pass, do not give the invariant again | a lemma call on the current lots at the top of the body (R2, W1), or R5's `=~=` after a `set` |
| invariant not satisfied before loop | the invariant is false or unknown on entry | the lemma call before the loop that makes it known (R3) |
| decreases not satisfied at end of loop | a pass may leave `rem` as it is | the invariant that every lot has `qty > 0` |
| possible arithmetic underflow/overflow, ✘ `clip(i128, x) * clip(i128, y) < 1701…` | an exec product of two variables, which the verifier does not bound by itself | an `assert(x * y <= K) by (nonlinear_arith);` first (R1) |
| possible arithmetic underflow/overflow, ✘ `tmp% + clip(i128, …) < 1701…` | a running total with no bound | a bound lemma on what the total is part of (R3) |
| precondition not satisfied, at `self.lots[0]` or at a lemma call | the lots may be empty | the invariant `rem <= position(…)`: there is a lot whenever `rem > 0` |
| requires not satisfied, at `by (nonlinear_arith) requires A` | `A` is not known at that point | test it first, or move the assert into the branch where it holds |

In the trees Verus writes `v.len()` as `spec_vec_len(v)`, `v@` as `v.view()`, `v[k]` as
`v.view().index(k)`, `x as i128` as `clip(i128, x)`, and `old(x)` for the parameter `x` as passed
in. `mut_ref_current(old(self))` is `old(self)` and `mut_ref_future(old(self))` is `final(self)`.
`tmp%` and `tmp%%` are temporaries: a value already computed, such as the current `consumed`, or the
two sides of a chained `<=`. `=~=` is a sequence equality compared element by element.

---

## Part 1 · `buy`

Statement: append `Lot { qty, px }` (both > 0, fewer than 1000 lots so far) and pay `qty * px` out
of `cash`. `realized` is unchanged, and `wf` holds afterwards: the new lot's cost moved from `cash`
into `cost(lots)`.

### A product of two variables in exec code

**R1 · `assert(x * y <= K) by (nonlinear_arith);`** changes the **context**, so an exec product's
**overflow** goal can be proved. The verifier does not multiply bounds by itself: from
`x, y < 2^32` it does not conclude `x * y < 2^64`, even in `i128`, whose range is far larger.
`nonlinear_arith` proves the bound from the types, and afterwards `(x as i128) * (y as i128)` is
safe. `0xFFFF_FFFE_0000_0001` is `(2^32 - 1)^2`. The type bounds `nonlinear_arith` uses are those of
every term in the assertion, not only of parameters: struct fields such as `f.qty * f.px` and
terms such as `s.last().qty * s.last().px` need no `requires 0 <= … <= 0xFFFF_FFFF`, and the
factors may have different types (`rem: u64` times `f.px: u32`). Only a fact that is not a type
bound, such as `rem < f.qty`, goes in a `requires` after `by (nonlinear_arith)`. For a `u64`
times a `u32` the bound is `0xFFFF_FFFF_FFFF_FFFF * 0xFFFF_FFFF` (below `2^96`), not the `u32`
literal. Placeholders: `w h: u32`, the result `a: i128`.

| Experiment | Verifier |
|---|---|
| probe `assert(w * h <= 0xFFFF_FFFE_0000_0001);` | ✗ unknown |
| off R1 `assert(w * h <= 0xFFFF_FFFE_0000_0001) by (nonlinear_arith);` | ✗ overflow `(w as i128) * (h as i128)` · ✘ `clip(i128, w) * clip(i128, h) < 170141183460469231731687303715884105728` |

`buy` is a push, the `drop_last` step of M037 on the new lots, and R1 before the payment.

## Part 2 · `sell`

Statement: sell `qty <= position(lots)` shares at `px`. `cash` grows by `qty * px`; the new lots are
`consume_front(lots, qty)`, the oldest shares taken first, the last lot touched split if needed
(its rest stays at the front, same `px`); `realized` grows by `qty * px - fifo_cost(lots, qty)`,
where `fifo_cost` is what those shares cost. `wf` holds afterwards. `fifo_cost` and
`consume_front` peel off the **first** lot; `cost` and `position` peel off the **last**.
`headroom` on `cash` and `realized` leaves `i128` room for the trade.

The guide works on a playlist of track lengths: `total(s)` (last-element sum), `scaled(s, m)` and
`skip(s, k)` (the playlist without its first `k` tracks, first-element recursion).

### Peeling the front of a sum defined from the back

**R2 · an induction lemma `total(s) == s[0] + total(s.subrange(1, len))`** changes the **context**
where it is called. The definition only relates `total(s)` to `total(s.drop_last())`, so the lemma
recurses on `s.drop_last()` and then says that "drop the first, then the last" is "drop the last,
then the first": `s.drop_last().subrange(1, len - 1) =~= s.subrange(1, len).drop_last()`. With one
element both short sides are empty, and the base case needs that said too. Placeholders:
`s: Seq<u32>` with `s.len() > 0`.

| Experiment | Verifier |
|---|---|
| off R2 `r2_total_front(s.drop_last());` | ✗ postcondition `total(s) == s[0] + total(s.subrange(1, s.len() as int)),` |
| off R2 `assert(s.drop_last().subrange(1, s.len() - 1) =~= s.subrange(1, s.len() as int).drop_last());` | ✗ postcondition `total(s) == s[0] + total(s.subrange(1, s.len() as int)),` |
| off R2 `assert(s.drop_last() =~= Seq::<u32>::empty());` | ✗ postcondition `total(s) == s[0] + total(s.subrange(1, s.len() as int)),` |
| off R2 `assert(s.subrange(1, 1) =~= Seq::<u32>::empty());` | ✗ postcondition `total(s) == s[0] + total(s.subrange(1, s.len() as int)),` |

The milestone `lemma_split_front` is R2 for two sums at once, `cost` and `position`.

### A bound for a recursive sum

**R3 · a bound lemma `0 <= total(s) <= s.len() * K`** changes the **context** where it is called.
A recursive sum has no bound by itself, not even `0 <= total(s)`; the lemma proves one by induction
(the recursive call is the whole proof). Write the bound as a variable times **one** literal, so
the step is linear: `s.len() * (0xFFFF_FFFF * 0xFFFF_FFFF)` is a nonlinear term and the induction
no longer goes through (see Traps). Placeholders: `s: Seq<u32>`, and `v: &Vec<u32>` with
`v.len() <= 1000` and `t: i64` equal to `total(v@)`.

| Experiment | Verifier |
|---|---|
| off R3 `r3_total_bound(s.drop_last());` | ✗ postcondition `0 <= total(s) <= s.len() * 0xFFFF_FFFF,` · ✘ `tmp%% <= tmp%%` |
| probe `assert(total(v@) >= 0);` | ✗ unknown |
| off R3 `proof { r3_total_bound(v@); }` | ✗ overflow `1000 * 0xFFFF_FFFF - t` · ✘ `clip(i64, 1000 * 4294967295) - t < 9223372036854775808` |

The milestone `lemma_cost_bound` is R3 for `cost`, with an R1 bound on the last lot's product in
the step.

### What is left, finished off, gives the same end result

**R4 · `let ghost s0 = v@;` and `invariant f(v@, left) == f(s0, k)`** changes the **goal list**.
The invariant says: what is still to do (`left`), applied to what is left (`v@`), gives the same
end result as the whole job applied to the start (`s0`). It holds on entry, a pass keeps it
because `f` unfolds one step on the front, and at `left == 0` it is the postcondition.
`v.remove(0)` makes `v@` the old `v@.subrange(1, len)`, the term `skip` unfolds to, so the pass
needs no step. Placeholders: `v: &mut Vec<u32>`, the count `k: usize`, the countdown `left`.

| Experiment | Verifier |
|---|---|
| off R4 `skip(v@, left as int) == skip(s0, k as int),` | ✗ postcondition `final(v)@ == skip(old(v)@, k as int),` |
| probe `assert(v@ == s0);` | ✗ unknown |

In `sell` this shape appears twice: with `consume_front` (a sequence) and with `fifo_cost` (a
number, so the part already done, `consumed`, is added on the left).

### Changing the front entry

**R5 · `v.set(0, x)`** changes the **context**: `v@` is the old `v@` with entry 0 replaced. The
tail `v@.subrange(1, n)` is unchanged entry by entry, but a spec fn applied to it,
`total(v@.subrange(1, n))`, is a different term until `=~=` shows that the two tails are the same
sequence. Placeholders: `v: &mut Vec<u32>` with `v.len() > 0`, `x: u32`, the ghost `before`.

| Experiment | Verifier |
|---|---|
| probe `assert(total(v@.subrange(1, v.len() as int)) == total(before.subrange(1, before.len() as int)));` | ✗ unknown |
| off R5 `assert(v@.subrange(1, v.len() as int) =~= before.subrange(1, before.len() as int));` | ✗ postcondition `total(final(v)@.subrange(1, final(v).len() as int)) == total(old(v)@.subrange(1, old(v).len() as int)),` · ✘ `total((mut_ref_future(old(v))).view().subrange(1, spec_vec_len((mut_ref_future(old(v)))))) == total((mut_ref_current(old(v))).view().subrange(1, spec_vec_len((mut_ref_current(old(v))))))` |

### A nonlinear step in an induction

**R6 · `assert((a + x) * m == a * m + x * m) by (nonlinear_arith);` in an induction step** changes
the **context**. After the recursive call the verifier knows the fact for `s.drop_last()`, but it
does not multiply out a product of two variables by itself. Placeholders: `s: Seq<u32>`, `m: int`,
`scaled(s, m)`, every length times `m`.

| Experiment | Verifier |
|---|---|
| off R6 `r6_scaled(s.drop_last(), m);` | ✗ postcondition `scaled(s, m) == total(s) * m,` |
| off R6 `assert((total(s.drop_last()) + s.last()) * m == total(s.drop_last()) * m + s.last() * m) by (nonlinear_arith);` | ✗ postcondition `scaled(s, m) == total(s) * m,` |

The same assert works outside an induction: in `sell`'s partial branch it multiplies out the
new front lot's cost, `(f.qty - rem) * f.px == f.qty * f.px - rem * f.px`.

### Worked combination

**W1 · R2 + R4:** play the first `k` tracks of a playlist and remove them, with a ghost count `p`
of the seconds played. Invariants: R4's "what is left" invariant, and conservation: the seconds
still queued plus the seconds played are the starting total. Each pass calls R2's lemma on the
current playlist before removing the front, so `total` of the shorter playlist is known.

| Experiment | Verifier |
|---|---|
| off W1 `total(v@) + p == total(s0),` | ✗ postcondition `total(final(v)@) + played@ == total(old(v)@),` · ✘ `total((mut_ref_future(old(v))).view()) + played == total((mut_ref_current(old(v))).view())` |
| off W1 `proof { r2_total_front(v@); }` | ✗ invariant maintained `total(v@) + p == total(s0),` |

The exercise is W1 with lots for tracks and `cost` for `total`, plus what W1 does not have: the
running total `consumed` is exec `i128`, so it needs R3's bound (on `cost(l0)` before the loop,
restated, and on the current lots in every pass) and R1 before each product; the front lot may be
only partly sold, which is R5's `set` followed by R2's lemma on the new lots and R6's identity
for `(f.qty - rem) * f.px`; and there are two R4 invariants, one with `consume_front`
and one with `fifo_cost`. After a partial sale `rem` is 0, and the invariant `rem <= position(…)`
asks only for `0 <= position(new lots)`: R2's lemma on the new lots and R5's tail `=~=` give it
from the old `rem <= position(lots)`, so no separate "position is never negative" lemma is needed.
The restated bound `cost(l0) <= 1000 * 0xFFFF_FFFE_0000_0001` follows from R3's
`l0.len() * 0xFFFF_FFFE_0000_0001` and `wf`'s `l0.len() <= 1000` with no step: one side is a
literal, so it is linear.

## Part 3 · `mark_to_market`

Statement: for a ledger with `wf`, `cash + position(lots) * m == realized + unrealized(lots, m)`,
where `unrealized` adds up `qty * (m - px)`.

The milestone `lemma_unrealized` is R6 (Part 2) with two identities: `qty * (m - px)` multiplied
out, and `(position + qty) * m` multiplied out. `mark_to_market` is then one call plus `wf`'s balance clause.

## Traps

- **A boundary is part of the spec.** A lot is sold whole when `f.qty <= rem`. With `<`, a sale
  that ends exactly at the end of a lot takes the partial branch: "invariant not satisfied at end
  of loop body" on the `consume_front` invariant, and "requires not satisfied" on the
  `rem < f.qty` of the nonlinear bound (it would leave a lot of qty 0, which `consume_front` does
  not have).
- **"Sell nothing" must fail.** The ensures pin `lots`, `cash` and `realized` exactly, so an empty
  body (the stub) fails them. Leaving out `- consumed` in the realized update gives "postcondition
  not satisfied" on the realized clause and on `final(self).wf()`.
- **An unassigned field keeps its old value.** The loop changes only `self.lots`, so after it
  `self.cash` and `self.realized` are still known to be the old values: no invariant needed.
- **Every lot must stay positive.** Without that invariant a lot of qty 0 would leave `rem`
  unchanged: "decreases not satisfied at end of loop".
- **Exec `-` can underflow.** `rem - f.qty as u64` is safe only in the `f.qty <= rem` branch, and
  `f.qty - rem as u32` only in the other one, where `rem < f.qty` also makes `rem as u32` exact.
- **One literal, not a product of literals, in a bound.** In `lemma_cost_bound`,
  `s.len() * (0xFFFF_FFFF * 0xFFFF_FFFF)` gives "postcondition not satisfied", ✘ `tmp%% <= tmp%%`,
  and the loop's bound invariant becomes "not satisfied before loop".
  `s.len() * 0xFFFF_FFFE_0000_0001` is proved.
- **The base case of a front split is not free** (R2): with one lot, both
  `s.drop_last() =~= Seq::<Lot>::empty()` and `s.subrange(1, 1) =~= Seq::<Lot>::empty()` are needed.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| an exec product of two `u32` in `i128` | `assert(x * y <= 0xFFFF_FFFE_0000_0001) by (nonlinear_arith); (x as i128) * (y as i128)` | R1 |
| a bound that needs a fact | `assert(r * p <= q * p) by (nonlinear_arith) requires r < q;` | R1 |
| peel the first element of a last-element sum | lemma: recurse on `s.drop_last()`, then `assert(s.drop_last().subrange(1, s.len() - 1) =~= s.subrange(1, s.len() as int).drop_last());` | R2 |
| the one-element base case | `assert(s.drop_last() =~= Seq::<T>::empty()); assert(s.subrange(1, 1) =~= Seq::<T>::empty());` | R2 |
| a recursive sum is bounded | lemma `ensures 0 <= f(s) <= s.len() * K` (K one literal), call it with `proof { lemma(x); }` | R3 |
| a loop that finishes a recursive job | `let ghost s0 = v@;` and `invariant f(v@, left) == f(s0, k)` | R4 |
| change entry 0 of a Vec | `v.set(0, x);` | R5 |
| a spec fn of the unchanged tail after `set` | `assert(v@.subrange(1, v.len() as int) =~= before.subrange(1, before.len() as int));` | R5 |
| multiply out a product in an induction step | `assert((a + x) * m == a * m + x * m) by (nonlinear_arith);` | R6 |
| a running total that is conserved | `invariant total(v@) + p == total(s0)`, with the front lemma on `v@` at the top of each pass | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
