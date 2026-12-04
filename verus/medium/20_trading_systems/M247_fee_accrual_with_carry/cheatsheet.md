# M247 · Fee accrual with remainder carry: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `for` loops with invariants, loop
isolation, `u32`/`u64`/`u128`, `Vec` and its view `v@`, tuples (`p.0`, `p.1`), `spec fn`,
`proof fn`, `let ghost`, `&mut` parameters with `old`/`final`, and M037's prefix unfolding
(`s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k)`). **New here:** `by (nonlinear_arith)`
for a bound on a product of two variables and for distributivity, its `requires` clause, `/` and
`%` by a literal, a narrowing cast that is known to fit, a carry invariant, and keeping a
"every prefix is right" invariant across a `push` with `assert forall` and `#[trigger]`.

**The fee model (frozen):** one fill is a pair `(px, qty)`.

| Name | Meaning | Unit |
|---|---|---|
| `px` | the fill's price, `u32` | ticks; one tick is one cent |
| `qty` | the fill's size, `u32` | shares |
| `px * qty` | the fill's notional | cents |
| `notional(s)` | `px * qty` added up over the fills `s` | cents |
| `bps` | the fee rate, at most `10_000` | basis points: 1 bp is 1/10_000 of the notional |
| `bps * notional(s) / 10_000` | the exact fee on the fills `s`, rounded down (spec `/` on `int` is floor division here, since both sides are `>= 0`) | cents |
| `fees[j]` | the fee charged on fill `j`, `u64` | cents |
| `sum(s)` | the entries of `s` added up | cents |

The ensures says: for every `i`, the first `i` fees add up to the exact fee on the first `i` fills,
rounded down. This pins every fee (`fees[i]` is the difference of two such floors), so charging
everything on the last fill fails, and so does rounding each fill on its own.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M247` checks that.
To try a step of the exercise on its own, copy the file and run `tools/check-file <copy>`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| possible arithmetic underflow/overflow, ✘ `clip(u128, px) * clip(u128, qty) < 340282366920938463463374607431768211456` | an exec product of two variables, with no known bound on the product | a `by (nonlinear_arith)` bound just above the line (R1) |
| possible arithmetic underflow/overflow, ✘ `clip(u128, bps) * pq < 340282366920938463463374607431768211456` | the same, for a rate times an amount | a `by (nonlinear_arith)` bound that gets `bps <= 10_000` through its `requires` (R2) |
| possible arithmetic underflow/overflow, ✘ `tmp% + clip(u128, clip(u128, bps) * pq) < 340282366920938463463374607431768211456` | the carry has no known bound inside the loop | `carry < 10_000` in the invariant |
| requires not satisfied, on the `A` of `assert(..) by (nonlinear_arith) requires A;` | `A` is not known at that point; inside a loop, a fact from the function's `requires` is not visible (loop isolation) | restate it in the invariant: `bps <= 10_000,` |
| assertion failed, on an `assert(..) by (nonlinear_arith)` | a fact it needs is only in the function's `requires` or an invariant, which it does not see | pass the fact in: `by (nonlinear_arith) requires bps <= 10_000;` (R2) |
| invariant not satisfied at end of loop body, on `sum(fees@) * 10_000 + carry == …` | one pass does not keep the carry equation | unfold `notional` one fill (R6), split `bps * (… + pq)` (R3), unfold `sum` one fee after the push with `assert(fees@.drop_last() =~= before);` (R7's second step); check that the carry is added to `t` |
| invariant not satisfied at end of loop body, on the prefix `forall` | the old prefixes, or the new one, are not connected to the pushed `fees` | the `assert forall … #[trigger] fees@.subrange(0, k) =~= …` step (R7) and the full-prefix step |
| note: recommendation not met: value may be out of range of the target type | a narrowing cast `e as u64` whose fit is not known, so its value is unknown (R5) | usually a missing bound above it (R1, R2, `carry < 10_000`); it is a note, the error is elsewhere |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |
| (N trigger-selection note(s) hidden; ./check -v shows them) | information about a `forall`, not an error; only the `verification results:: N verified, M errors` line counts | nothing, unless a `forall` fact is never used: then see R7 |

In the trees Verus writes `clip(u128, x)` for the cast `x as u128`, `tmp%` for a temporary (here
the value of `carry` or of `ms[i]`), `v.view()` for `v@`, `spec_vec_len(v)` for `v.len()`, and
`old(x)` for the argument `x` as passed. For a `&mut` parameter, `mut_ref_current(old(w))` is
`old(w)` and `mut_ref_future(old(w))` is `final(w)`.

---

## Part 1 · `accrue`

Statement: return one fee per fill, in cents, such that every prefix of the fees adds up to the
exact fee on the same prefix of the fills, rounded down:
`sum(fees@.subrange(0, i)) == bps * notional(fills@.subrange(0, i)) / 10_000` for every
`0 <= i <= fills.len()`. `bps <= 10_000` is the only `requires`: there is no bound on the number of
fills, so a running exact total `bps * notional` can pass `2^128` (`bps <= 10_000` times up to
`2^64` fills of up to `2^64` cents each, about `2^141`). Carry only the remainder, which stays below
`10_000`.

### Products of two variables

**R1 · `assert(w * h <= 0xFFFF_FFFF * 0xFFFF_FFFF) by (nonlinear_arith);`** changes the **goal**,
then the **context**. The exec product `(w as u128) * (h as u128)` has an overflow goal, and the
verifier does not prove it from the bounds of `w` and `h`: it does not multiply bounds, even when
the product is far below `2^128`. `nonlinear_arith` proves the bound. It knows the range of each
machine-typed variable in the assert (`w, h < 2^32`), so no `requires` is needed here. Afterwards
the bound is known and the product is safe. Placeholders: a rectangle's `w h: u32` (`px`, `qty` in
the exercise).

| Experiment | Verifier |
|---|---|
| probe `assert(w * h <= 0xFFFF_FFFF * 0xFFFF_FFFF);` | ✗ unknown |
| off R1 `assert(w * h <= 0xFFFF_FFFF * 0xFFFF_FFFF) by (nonlinear_arith);` | ✗ overflow `(w as u128) * (h as u128)` · ✘ `clip(u128, w) * clip(u128, h) < 340282366920938463463374607431768211456` |

**R2 · `assert(F) by (nonlinear_arith) requires A;`** changes the **goal list**: each `A` is first a
goal at that point, then `nonlinear_arith` proves `F` from `A` and the type ranges only. The
function's `requires`, the loop invariant and earlier asserts are **not** visible inside it, so a
bound such as `r <= 1000` has to be passed in as `A`. Placeholders: a rate `r: u64` with
`r <= 1000`, an amount `a: u128` below `2^64` (`bps <= 10_000` and `pq` in the exercise).

| Experiment | Verifier |
|---|---|
| probe `assert(r * a <= 1000 * a) by (nonlinear_arith);` | ✗ unknown |
| off R2 `assert(r * a <= 1000 * a) by (nonlinear_arith) requires r <= 1000;` | ✗ overflow `(r as u128) * a` · ✘ `clip(u128, r) * a < 340282366920938463463374607431768211456` |

**R3 · `assert(r * (a + b) == r * a + r * b) by (nonlinear_arith);`** changes the **context**. In
spec code a product of two variables is an opaque term for the verifier: it does not multiply it
out over a sum. When an amount grows by `b`, the scaled amount `r * (a + b)` has to be split by
hand before a linear equation about `r * a` can be carried on. Placeholders: `r a b: int`
(`bps`, `notional` of the first `i` fills, and `pq` in the exercise).

| Experiment | Verifier |
|---|---|
| off R3 `assert(r * (a + b) == r * a + r * b) by (nonlinear_arith);` | ✗ postcondition `r * (a + b) == r * a + r * b` |

### Quotient, remainder and the cast

**R4 · `/` and `%` by a literal** are known in the **context**: `t == 1000 * (t / 1000) + t % 1000`
and `0 <= t % 1000 < 1000`, in exec and in spec code. So `q * 1000 + c == x` with `0 <= c < 1000` is
enough for the verifier to know `q == x / 1000` and `c == x % 1000`: this is how a carry invariant
becomes a floor, with nothing to write. By a **variable** divisor `d` the same conclusion is unknown
(it would need a `vstd::arithmetic::div_mod` lemma). Placeholders: `t: u64`, `q c x: int`, the
literal `1000` (`10_000` in the exercise).

| Experiment | Verifier |
|---|---|
| probe `assert(t == 1000 * (t / 1000) + t % 1000);` | ✓ known |
| probe `assert(q == x / 1000 && c == x % 1000);` | ✓ known |
| probe `assert((q * d + c) / d == q);` | ✗ unknown |

**R5 · a narrowing cast `e as u64`** (from `u128`) is known in the **context** to equal `e` only
where the verifier knows that `e` fits in `u64`. Otherwise its value is unknown (not `e % 2^64`).
There is no error at the cast itself: the failure shows up at the clause that uses the value, with
"note: recommendation not met: value may be out of range of the target type". Placeholders:
`t: u128` with `t < 1000 * 2^64`, so `t / 1000` fits (in the exercise `t / 10_000 <= pq < 2^64`,
from `carry < 10_000` and R2's bound).

| Experiment | Verifier |
|---|---|
| probe `assert((t / 1000) as u64 == t / 1000);` | ✓ known |
| probe `assert(t as u64 == t);` | ✗ unknown |

### Unfolding a sum over pairs

**R6 · `assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k));`** changes the **context**,
as in M037: with it, `area` of the longer prefix unfolds one element to `area` of the shorter one,
and `s[k].0 * s[k].1` is the new term. Placeholders: rectangles `s: Seq<(u16, u16)>` and
`area(s)`, the sum of `w * h` (`fills@` and `notional` in the exercise).

| Experiment | Verifier |
|---|---|
| off R6 `assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k));` | ✗ postcondition `area(s.subrange(0, k + 1)) == area(s.subrange(0, k)) + s[k].0 * s[k].1` |

### Prefixes after a push

**R7 · `assert forall|k: int| 0 <= k <= before.len() implies #[trigger] w@.subrange(0, k) =~= before.subrange(0, k) by {}`**
changes the **context**. After `w.push(x)`, a fact about a spec fn of a prefix of the old `w@`
(`whole(before.subrange(0, k))`) says nothing about the same prefix of the new `w@`: inside a spec
fn's argument, `==` of two sequences is not compared element by element. `let ghost before = w@;`
before the push names the old contents. The `assert forall` proves every old prefix is still a
prefix, and the `#[trigger]` goes on the **new** side, `w@.subrange(0, k)`, the term the goal
mentions. Left to itself Verus picks `before.subrange(0, k)`, a term only the old fact mentions, so
the new fact is never used (the probe). The second step, `assert(w@.drop_last() =~= before);`, lets
`whole(w@)` unfold to `whole(before) + x`. Placeholders: `w: &mut Vec<u64>`, `whole(s)` the sum of
`s`, the old fact `whole(prefix k) <= 9 * k` (`fees`, `sum`, and the prefix invariant in the
exercise).

| Experiment | Verifier |
|---|---|
| probe `assert forall\|k: int\| 0 <= k <= before.len() implies w@.subrange(0, k) =~= before.subrange(0, k) by {} assert forall\|k: int\| 0 <= k <= before.len() implies whole(w@.subrange(0, k)) <= 9 * k by {}` | ✗ unknown |
| off R7 `assert forall\|k: int\| 0 <= k <= before.len() implies #[trigger] w@.subrange(0, k) =~= before.subrange(0, k) by {}` | ✗ postcondition `forall\|k: int\| 0 <= k <= old(w).len() ==> whole(final(w)@.subrange(0, k)) <= 9 * k` · ✘ `whole((mut_ref_future(old(w))).view().subrange(0, k)) <= 9 * k` |
| off R7 `assert(w@.drop_last() =~= before);` | ✗ postcondition `whole(final(w)@) == whole(old(w)@) + x` · ✘ `whole((mut_ref_future(old(w))).view()) == whole((mut_ref_current(old(w))).view()) + old(x)` |

The probe states the same fact without `#[trigger]`, then asks for the goal: it is not known.

### Worked combination

**W1 · R4 + R6 + R7 + a carry invariant:** report durations in milliseconds as whole seconds, one
entry per duration, carrying the leftover milliseconds `left < 1000` to the next one. The
invariant is the carry equation: the whole seconds reported so far, times 1000, plus the carry,
are exactly the milliseconds seen so far, `whole(secs@) * 1000 + left == total(ms@.subrange(0, i))`.
In the body: unfold `total` one element (R6), and `whole` one element after the push (R7). After the
loop the scanned part is all of `ms`, and R4 turns the equation into the floor
`whole(secs@) == total(ms@) / 1000`.

| Experiment | Verifier |
|---|---|
| off W1 `left < 1000,` | ✗ overflow `let t: u64 = left + ms[i] as u64;` · ✗ postcondition `whole(secs@) == total(ms@) / 1000` · ✘ `tmp% + clip(u64, tmp%) < 18446744073709551616` |
| off W1 `whole(secs@) * 1000 + left == total(ms@.subrange(0, i as int)),` | ✗ postcondition `whole(secs@) == total(ms@) / 1000` · ✘ `whole(secs.view()) == total(old(ms).view()) / 1000` |
| off W1 `assert(ms@.subrange(0, i + 1).drop_last() =~= ms@.subrange(0, i as int));` | ✗ invariant maintained `whole(secs@) * 1000 + left == total(ms@.subrange(0, i as int))` |
| off W1 `assert(secs@.drop_last() =~= before);` | ✗ invariant maintained `whole(secs@) * 1000 + left == total(ms@.subrange(0, i as int))` |
| probe `assert(whole(secs@) == total(ms@) / 1000);` | ✗ unknown |
| off W1 `assert(ms@.subrange(0, ms.len() as int) =~= ms@);` | ✗ postcondition `whole(secs@) == total(ms@) / 1000` · ✘ `whole(secs.view()) == total(old(ms).view()) / 1000` |

Without `left < 1000` the carry has no bound, so `left + ms[i]` may overflow, and the floor no longer
follows from the equation.

The exercise is W1 with three changes. Each step adds a product, `bps * (px * qty)`, so it needs the
bounds of R1 and R2 (in `u128`) and R3's split. The fee is narrowed to `u64` (R5). And the ensures
speaks about **every** prefix, not only the whole list, so it needs an invariant W1 does not have:
the second ensures with `fills.len()` replaced by `i`, kept across the push by R7 (with the
`#[trigger]`) and by W1's full-prefix step `fees@.subrange(0, i + 1) =~= fees@`, used inside the
loop for the new prefix.

## Traps

- **Rounding each fill on its own is wrong**, and the ensures catches it: with `t = bps * pq` and no
  carry, the carry invariant fails at the end of the loop body. Charging everything on the last fill
  is wrong too: it fails the prefix ensures, which pins every fee.
- **No running exact total.** There is no bound on `fills.len()` beyond `usize`, so `bps * notional`
  of a long list can pass `2^128`. The carry stays below `10_000`, so `carry + bps * pq` fits
  `u128`.
- **Products of two variables are not bounded by themselves** (R1, R2), even in `u128`. A variable
  times a literal is fine.
- **`nonlinear_arith` sees nothing but its own `requires` and the type ranges** (R2): restating
  `bps <= 10_000` in the invariant is not enough, pass it in. It is also needed: the `requires A`
  is a goal at that point, and without the restated invariant it fails with "requires not
  satisfied".
- **The verifier does not distribute a product over a sum** (R3), so the carry equation for
  `i + 1` needs `bps * (n + pq) == bps * n + bps * pq` written out.
- **The trigger of the prefix `assert forall` goes on the new `fees@.subrange(0, k)`** (R7).
  Without it the step verifies, but the prefix invariant does not. With the trigger, its case
  `k = i` is `fees@.drop_last() =~= before` (vstd's `drop_last` is `subrange(0, len - 1)`), so it
  also unfolds `sum(fees@)`, and R7's `drop_last` step is optional in the exercise (the solution
  keeps it to make the unfolding explicit). If the trigger is missing and so is that step, the
  carry invariant fails too.
- **Exec `-` can underflow.** Computing `fee` as `t / 10_000` from the carry needs no subtraction;
  `exact / 10_000 - charged` would need a proof that it is not negative.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a product of two `u32`s in `u128` | `assert(w * h <= 0xFFFF_FFFF * 0xFFFF_FFFF) by (nonlinear_arith);` then `(w as u128) * (h as u128)` | R1 |
| a bound that needs a `requires` fact | `assert(r * a <= 1000 * a) by (nonlinear_arith) requires r <= 1000;` | R2 |
| multiply out a scaled sum | `assert(r * (a + b) == r * a + r * b) by (nonlinear_arith);` | R3 |
| quotient and remainder of a literal | `t / 1000`, `t % 1000`: `t == 1000 * (t / 1000) + t % 1000` is known | R4 |
| a floor from a carry equation | `q * 1000 + c == x` and `0 <= c < 1000` give `q == x / 1000` (automatic) | R4 |
| narrow a value that fits | `(t / 1000) as u64`, with the bound known above it | R5 |
| unfold a last-element spec fn one step | `assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k));` | R6 |
| old prefixes survive a push | `let ghost before = w@;` … `assert forall\|k: int\| 0 <= k <= before.len() implies #[trigger] w@.subrange(0, k) =~= before.subrange(0, k) by {}` | R7 |
| a spec fn of the pushed Vec | `assert(w@.drop_last() =~= before);` | R7 |
| the carry invariant | `invariant left < 1000, whole(secs@) * 1000 + left == total(ms@.subrange(0, i as int))` | W1 |
| the full prefix is the whole sequence | `assert(ms@.subrange(0, ms.len() as int) =~= ms@);` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
