# H009 · Newton integer square root for every u64: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, loops with invariants and `decreases`,
`u32`/`u64`, `as int`, `spec fn` (also recursive, with `decreases`), `proof fn`; spec `/` and `%`
on `int` (for `d > 0`: `0 <= x % d < d`); E010 (a lemma that calls itself is an induction); M019
(`assert … by (nonlinear_arith) requires …`, and the integer square root by a linear search). R1
and R3 recall those. **New here:** one `nonlinear_arith` assert that unfolds a spec fn with a
division by a variable (R1); a sign that the context knows but a `nonlinear_arith` block does not
(R2); an induction on a fuel argument, with the general requirement `fuel >= r` (R3); a lemma
call that pays for an exec overflow goal (R4); a loop that walks a guess down and returns from
inside (R5); a ghost fuel that keeps an exec loop in step with a recursive spec fn (R6); the
overflow budget of a whole iteration (`r <= 2^32` keeps `r + n / r` inside `u64`).

Notation: `x^2` is `x * x` (in Rust code `^` is XOR). `floor(x / d)` is what `/` computes on
non-negative integers, in exec and in spec code alike. `floor(sqrt(n))` is the largest `r` with
`r^2 <= n`, which is the `r` with `r^2 <= n < (r + 1)^2`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree. For a postcondition, fix the clause under `failed this postcondition`, not every `✘` |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H009` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | at that return (or at the end of a proof fn), the context does not imply that clause | the step that supplies it: a milestone's `nonlinear_arith` assert (R1), the recursive call (R3), or a milestone call at the `return` (W2) |
| assertion failed (on a `by (nonlinear_arith)` assert) | the listed `requires` do not imply the assertion: the block sees nothing else | add the missing fact to the list, often a sign such as `s >= 0` (R2) |
| requires not satisfied (on a fact in a `by (nonlinear_arith)` `requires` list) | that fact is not known at this point | establish it first: a milestone call (`lemma_newton_upper`) or an invariant |
| precondition not satisfied (on a lemma call) | a `requires` of that lemma is not known there | for the recursive call: `s > 0` (R2); for `lemma_quot_bound`: the invariant `n < (r + 1) * (r + 1)` |
| recursive function must have a decreases clause | a proof fn calls itself with no measure | `decreases fuel,` below `END SPEC`, before the body (R3) |
| possible arithmetic underflow/overflow | an exec `+ - *` may leave `u64` | a lemma call before it that bounds the operands (R4), or an invariant bound such as `r <= 0x1_0000_0000` |
| possible division by zero | the divisor of an exec `/` is not known to be nonzero | keep `0 < r` in the invariant, and return early when `n == 0` |
| invariant not satisfied before loop | an invariant is false at the start | the start values `r = 0x1_0000_0000` and `fuel = 0x1_0000_0000`, and `n > 0` from the early return |
| invariant not satisfied at end of loop body | a pass that goes round again does not re-prove the invariant | before `r = s`: `lemma_newton_upper`, the `s > 0` step and `fuel = (fuel - 1) as nat` (R6) |
| decreases not satisfied at end of loop | a pass that goes round again does not make the measure smaller | the fact that rules out "no progress" in that pass (R5's restated `t > 0`) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts | for a postcondition, fix the clause under `failed this postcondition`; the tree can mark ✘ clauses that hold |

In the trees Verus writes every parameter as `old(x)`, which is just `x` as passed in, and
`clip(u32, e)` is `e as u32`. `tmp%` is a temporary holding an operand computed just before, such
as `d` in `d + x / d`, and `tmp%% <= tmp%%` is one half of a chained comparison such as
`0 <= y <= fuel`. Literals are decimal: `4294967296` is 2^32 and `18446744073709551616` is 2^64.
`✗ overflow` is this file's short name for Verus's "possible arithmetic underflow/overflow", and
`✗ termination` for both "decreases not satisfied at end of loop" and "recursive function must
have a decreases clause".

---

## Part 1 · `lemma_newton_converges` (milestones `lemma_newton_upper`, `lemma_stop`, `lemma_quot_bound`)

Statement: `newton_step(n, r) = (r + n / r) / 2` is Newton's step for the square root of `n` from
the guess `r`, with both divisions rounded down. `newton_iter(n, r, fuel)` takes steps from `r`
while a step makes the guess smaller, at most `fuel` of them, and returns the last guess. The
lemma: if `n > 0`, `r > 0`, `n < (r + 1)^2` (the guess is at or above `floor(sqrt(n))`) and
`fuel >= r`, the iteration ends exactly at `floor(sqrt(n))`.

Two facts about one step carry it. **A step never lands below `floor(sqrt(n))`:** with
`s = newton_step(n, r)`, `(s + 1)^2 > n` for every `r > 0` (milestone `lemma_newton_upper`). Over
the reals, `(r + n/r) / 2 >= sqrt(n)` is AM-GM; on integers both floors lose a little, and `s + 1`
wins it back. **A step that does not go down means the guess is the root:** `s >= r` gives
`r * r <= n` (milestone `lemma_stop`); otherwise, with `r * r > n`, `n / r < r` and the step goes
down. So each step either stops at the answer or lowers the guess by at least 1 while keeping it
at or above the root, and `fuel >= r` steps are enough.

### One nonlinear step for a spec fn with a division

**R1 · `assert(F) by (nonlinear_arith) requires A, B;`** changes the **goal**: `F` is proved from
`A` and `B` alone, with reasoning about products. The block sees nothing else: not the
function's `requires`, not a lemma's ensures. It does unfold an open spec fn named in `F`, and it
knows the floor facts of `/` by a variable divisor, so one such assert proves a product fact
about a spec fn with a division in it. Each of the three milestones closes this way, with the
lemma's own `requires` as the list. Placeholders: `x d: int`, `x >= 0`, `d > 0`; the guide's
`ceil_div(x, d) = (x + d - 1) / d`.

| Experiment | Verifier |
|---|---|
| probe `assert(d * ceil_div(x, d) >= x);` | ✗ unknown |
| probe `assert(d * ceil_div(x, d) >= x) by (nonlinear_arith);` | ✗ unknown |
| off R1 `assert(d * ceil_div(x, d) >= x) by (nonlinear_arith) requires x >= 0, d > 0;` | ✗ postcondition `d * ceil_div(x, d) >= x` |

The first probe: without `nonlinear_arith` the solver does not compare products. The second: with
`nonlinear_arith` but an empty `requires`, the block knows nothing about `x` and `d`.

### A sign the block does not see

**R2 · a sign in the `requires` list** changes the **goal**: inside a `nonlinear_arith` block a
value of type `int` can be anything, even when the context knows it is `>= 0`. From
`(k + 1)^2 > x > 0` alone, `k > 0` does not follow (`k = -3` squares to `4 > 1`); with `k >= 0`
listed it does. In the exercise this is the `s > 0` step of the induction, where
`s = newton_step(n, r)` is an `int`; the exec `s` of Part 2 is a `u64`, and there its sign is
known inside the block. Placeholders: `x y d: int`, `x > 0`, `y >= 0`, `d > 0`,
`k = ceil_div(y, d)` with `(k + 1)^2 > x`.

| Experiment | Verifier |
|---|---|
| probe `assert(k >= 0);` | ✓ known |
| probe `assert(k > 0) by (nonlinear_arith) requires (k + 1) * (k + 1) > x, x > 0;` | ✗ unknown |
| off R2 `assert(k > 0) by (nonlinear_arith) requires (k + 1) * (k + 1) > x, x > 0, k >= 0;` | ✗ postcondition `ceil_div(y, d) > 0` |

### Induction on fuel

**R3 · a recursive proof fn with `decreases fuel`** changes the **goal list**: the call of the
lemma on a smaller fuel is the induction hypothesis, and fuel must go down on every such call. The
measure goes on its own line below `END SPEC`, before the body. One unfolding of a recursive spec
fn is known by itself (the first probe); the call gives the rest (the second probe fails without
it). The `requires` carry the general form `fuel >= y` rather than an exact count: each pass
lowers both `y` and `fuel`, so the call's own `requires` hold. Placeholders: `t y: int`,
`fuel: nat`, `t > 0`, `0 <= y <= fuel`; the guide's `halve_down(t, y, fuel)` halves `y` while
`y >= t`, at most `fuel` times.

| Experiment | Verifier |
|---|---|
| off R3 `decreases fuel,` | ✗ termination `proof fn r3_halve_below(t: int, y: int, fuel: nat)` |
| probe `assert(halve_down(t, y, fuel) == halve_down(t, y / 2, (fuel - 1) as nat));` | ✓ known |
| probe `assert(halve_down(t, y / 2, (fuel - 1) as nat) < t);` | ✗ unknown |
| off R3 `r3_halve_below(t, y / 2, (fuel - 1) as nat);` | ✗ postcondition `halve_down(t, y, fuel) < t` |

### Worked combination

**W1 · R3 + R1:** an induction whose step needs a nonlinear fact. `down_to(x, d, y, fuel)` counts
`y` down by one while `d * y > x`; the lemma says the result `y'` has `d * y' <= x`. The call on
`y - 1` needs `y - 1 >= 0`, which follows from `d * y > x >= 0` and `d > 0` only with products, so
one R1 assert comes first.

| Experiment | Verifier |
|---|---|
| off W1 `assert(y > 0) by (nonlinear_arith) requires d * y > x, x >= 0, d > 0;` | ✗ termination `w1_down_to_fits(x, d, y - 1, (fuel - 1) as nat);` · ✗ precondition `0 <= y <= fuel` · ✘ `tmp%% <= tmp%%` |

Without it, Verus cannot show the call's `y - 1 >= 0` (the precondition) or that `fuel` was
positive, so `(fuel - 1) as nat` is smaller (the termination error).

`lemma_newton_converges` is the same shape. If `s >= r`, `newton_iter` stops at `r` (one
unfolding) and `lemma_stop` gives `r * r <= n`. Otherwise `lemma_newton_upper` gives
`(s + 1)^2 > n`, an R2 step gives `s > 0` (with `s >= 0` in the list), and the call on `s` with
`fuel - 1` is the induction hypothesis: `fuel - 1 >= s` because `s < r <= fuel`.

## Part 2 · `isqrt_newton`

Statement: return `r` with `r * r <= n < (r + 1) * (r + 1)` for every `n: u64`, and for `n > 0`
exactly `newton_iter(n, 2^32, 2^32)`. The loop keeps a guess `r` at or above the root,
`n < (r + 1)^2`, and replaces it with `s = (r + n / r) / 2` while that is smaller. When `s >= r`,
`r` is the answer (`lemma_stop`). Every exec step must stay inside `u64` for every `n`, including
`u64::MAX = 2^64 - 1`. The start `r = 2^32` is above every root: `(2^32 + 1)^2 > 2^64 > n`.

### Paying for an overflow goal

**R4 · `proof { lemma(…); }` right before an exec expression** changes the **goal list**: the
lemma's ensures is known when the expression's overflow goal is checked. Exec `d + x / d` on `u32`
fits only if `x / d` is small, which Verus cannot see from `x < d * 16` (a product). The guide's
`lemma_quot_small` turns that into `x / d < 16`. Exec `/` on unsigned integers is the spec `/`, so
the result equals the same formula in spec code, with no step (the probe): in the exercise, the
exec `s` is `newton_step(n as int, r as int)`. Placeholders: `x d: u32`, `0 < d <= 0xFFFF_0000`,
`x < d * 16`.

| Experiment | Verifier |
|---|---|
| off R4 `lemma_quot_small(x as int, d as int);` | ✗ overflow `let r = (d + x / d) / 2;` · ✘ `tmp% + clip(u32, x / d) < 4294967296` |
| probe `assert(r == ((d as int) + (x as int) / (d as int)) / 2);` | ✓ known |

In the exercise the overflow goal is `r + n / r < 2^64`. Milestone `lemma_quot_bound` gives
`n / r <= r + 2` from the invariant `n < (r + 1)^2`, and the invariant `r <= 2^32` then bounds the
sum by `2^33 + 2`. At `r = 1` and `n = u64::MAX`, `r + n / r` would be `2^64`: the invariant is
what rules that out.

### A guess that walks down

**R5 · `loop` with `invariant`, `decreases r` and a `return` inside** changes the **goal list**.
The invariant must hold on entry and after every pass that goes round again; `r` must be smaller
at the end of those passes and stay `>= 0` (automatic for an unsigned `r`); the `ensures` must
hold at the `return`, from the invariant and the branch condition. Inside the loop the
`requires` and the code before it are forgotten, so a fact the loop needs is restated in the
invariant. In the guide, without `t > 0` the halving reaches `r = 0`, where `r / 2` is not smaller.
Placeholders: `x t: u32`, `t > 0`; the loop halves `r` from `x` until `r < t`.

| Experiment | Verifier |
|---|---|
| off R5 `t > 0,` | ✗ termination `loop` |
| off R5 `r <= x,` | ✗ postcondition `r <= x` · ✘ `r <= old(x)` |

In the exercise the restated fact is `n > 0`, which the early `return 0` for `n == 0` provides.

### A ghost fuel

**R6 · `let ghost mut k: nat = …;`** changes the **context**: `k` exists only for the proof, is
updated inside `proof { … }`, and an invariant can tie it to a recursive spec fn. In the guide
`k` is the fuel `halve_down` still has, and the invariant
`halve_down(t, r, k) == halve_down(t, x, x)` says the halving from the current `r` ends where the
whole halving from `x` ends. Each pass that goes round again takes one step of `halve_down`, so it
lowers `k` by one; `r <= k` keeps `k > 0` whenever `r` can still go down. At the `return`, one
unfolding gives `halve_down(t, r, k) == r`. Placeholders: `x t: u32`, `t > 0`.

| Experiment | Verifier |
|---|---|
| off R6 `r <= k,` | ✗ invariant maintained `halve_down(t as int, r as int, k) == halve_down(t as int, x as int, x as nat)` |
| off R6 `k = (k - 1) as nat;` | ✗ invariant maintained `halve_down(t as int, r as int, k) == halve_down(t as int, x as int, x as nat)` |

In the exercise the fuel starts at `0x1_0000_0000`, equal to the start guess, and the invariant
`newton_iter(n, r, fuel) == newton_iter(n, 2^32, 2^32)` gives the third ensures at the `return`.

### Worked combination

**W2 · R4 + R5:** halve `r` from `x` until `r <= x / d`, then a lemma call at the `return` turns
that exec test into the ensures `d * r <= x`, a product the exec code never computes. This is how
`lemma_stop` is used at the exercise's `return`.

| Experiment | Verifier |
|---|---|
| off W2 `lemma_fits(x as int, d as int, r as int);` | ✗ postcondition `d * r <= x` |

## Traps

- **Starting at `r = n` overflows.** At `n = u64::MAX`, `r + n / r` is `2^64`. Start at
  `r = 0x1_0000_0000 = 2^32`: `(2^32 + 1)^2 > 2^64 > n`, so the invariant `n < (r + 1)^2` holds at
  once, and `r <= 2^32` caps `r + n / r`. The start must also match the third ensures, which is
  about `newton_iter(n, 2^32, 2^32)`.
- **`n == 0` drives `r` to 0.** The steps go down to `r = 1`, then `s = (1 + 0) / 2 = 0`, and the
  next `n / r` divides by zero. Return 0 before the loop, and restate `n > 0` in the invariant.
  That is also why the third ensures and the lemma ask for `n > 0`.
- **Testing `r * r <= n` in exec code overflows** at `r = 2^32`. Test `s >= r` instead, and get
  `r * r <= n` from milestone `lemma_stop` at the return (W2).
- **`r + n / r` needs a bound on `n / r`.** `n / r <= n` is known, but that is far too weak at
  `r = 1`. Call `lemma_quot_bound` before the line (R4).
- **List the sign of an `int` in `nonlinear_arith`.** In the lemma, `s = newton_step(n, r)` is an
  `int`; `s > 0` needs `s >= 0` in the list (R2), although the context knows it.
- **`s > 0` in the loop: state it.** For the exec `s` (a `u64`), the finished solution verifies
  without the step, but with `lemma_newton_upper`'s body still empty Verus reports "invariant
  not satisfied at end of loop body" on `0 < r <= 0x1_0000_0000`. With the step it verifies in
  both files, so work on the milestones does not break the loop.
- **Fuel, not an exact count.** `newton_iter` takes at most `fuel` steps, and the lemma asks for
  `fuel >= r`: an exact step count is not known in advance, while `fuel >= r` survives every step
  (R3). In the loop the same fact is the invariant `r <= fuel` (R6).
- **`nonlinear_arith` sees only its `requires`.** Each listed fact must be known at that point:
  call the milestone that supplies it first (R1).
- **The third ensures pins the algorithm.** A binary search finds the same `r`, but then
  `r == newton_iter(n, 2^32, 2^32)` needs `lemma_newton_converges` and a proof that the root is
  unique; the Newton loop gets it from the ghost fuel invariant (R6).
- **`u128`, `i128` and the `nonlinear` attribute are banned.** A wider type removes the overflow
  budget, which is part of the lesson. `u64::isqrt` is not supported at this Verus version.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a product fact about a spec fn with `/` | `assert(F) by (nonlinear_arith) requires <the lemma's requires>;` | R1 |
| `k > 0` from a square, for an `int` `k` | `assert(k > 0) by (nonlinear_arith) requires (k + 1) * (k + 1) > x, x > 0, k >= 0;` | R2 |
| an induction on fuel | `decreases fuel,` before the body; `lemma(…, (fuel - 1) as nat);` in the step | R3 |
| one unfolding of a recursive spec fn | nothing: it is known by itself | R3 |
| an exec `+` that needs a nonlinear bound | `proof { lemma_bound(…); }` on the line before | R4 |
| exec `/` equals a spec fn's `/` | nothing (unsigned): `s == newton_step(n as int, r as int)` is known | R4 |
| a guess that walks down | `loop invariant … decreases r, { … if done { return r; } r = s; }` | R5 |
| keep a loop in step with a recursive spec | `let ghost mut fuel: nat = …;`, invariant `r <= fuel` and `iter(r, fuel) == iter(start, start)`, `proof { fuel = (fuel - 1) as nat; }` | R6 |
| the ensures at a `return` from an exec test | a lemma call before the `return` | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
