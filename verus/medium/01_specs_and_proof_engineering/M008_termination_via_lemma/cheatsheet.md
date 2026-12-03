# M008 · Digits: termination by a lemma: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `spec fn` with `decreases`, `proof fn` with `requires`/`ensures`,
`assert`, a lemma call, and a recursive `proof fn` with `decreases n` as an induction (M006, M007).
**New here:** `decreases … when … via …` with `#[via_fn]`, `by (nonlinear_arith)` with its own
`requires`, a recursive lemma whose decrease is nonlinear, unfolding a product-shaped spec fn at 1.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M008` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| could not prove termination (on a recursive call) | the call's argument is not shown smaller than the `decreases` measure | in a spec fn with `via f`: prove it in `f`'s body, under the call's branch (R2); in a lemma: assert the decrease before the call (R3) |
| requires not satisfied (on a `by (nonlinear_arith) requires …` list) | a fact listed for the nonlinear block is not known at that point | establish it first, or open the branch where it holds (`if n >= b`) |
| assertion failed (on a `by (nonlinear_arith)` assert) | the listed facts do not imply the assertion | list the missing fact in its `requires` (R1); the block sees nothing else |
| recursive function must have a decreases clause | a recursive `proof fn` has no `decreases`; nothing is verified | add `decreases n,` after the `ensures` (R3) |
| precondition not satisfied (on a lemma call) | the callee's `requires` at these arguments is not known | assert it first (for the recursive call: `1 <= m`) |
| postcondition not satisfied | what the verifier knows at the end does not imply that clause | the missing step: a recursive call, an unfolding assert (R4), a nonlinear step |
| same proof function used for two different decreases_by/recommends_by | one `#[via_fn]` named in two `via` clauses; nothing is verified | one via fn per function; a lemma proves its own decrease (R3) |
| decreases_by/recommends_by function cannot have requires clauses | a via fn got a `requires`; nothing is verified | put the condition in the spec fn's `when` instead |

---

## Part 1 · `ndigits_decreases`

Statement: `ndigits(n, b)` counts the digits of `n` in base `b` (1 for `n < b`, else one more than
`ndigits(n / b, b)`). Its definition says `decreases n when b >= 2 via ndigits_decreases`. Write the
body of the proof fn `ndigits_decreases` so that Verus accepts the termination of the recursive
call `ndigits(n / b, b)`.

### Facts about products and division

**R1 · `assert(F) by (nonlinear_arith) requires A, B;`** changes the **goal**: `F` is proved with
nonlinear reasoning (products and divisions of variables), which Verus does not do otherwise, but
only from `A, B`: the block does not see the function's `requires` or any earlier fact. Each listed
fact becomes a goal at that point; `F` is known afterwards. Placeholders: `x y z: nat` with
`requires x <= y`.

| Experiment | Verifier |
|---|---|
| probe `assert(x * z <= y * z);` | ✗ unknown |
| probe `assert(x * z <= y * z) by (nonlinear_arith);` | ✗ unknown |
| off R1 `assert(x * z <= y * z) by (nonlinear_arith) requires x <= y;` | ✗ postcondition `x * z <= y * z` |

The second probe fails although `x <= y` is a `requires` of the function: the nonlinear block does
not see it.

### Termination proved in a via fn

**R2 · `decreases n when C via f` with `#[via_fn] proof fn f`** changes the **goal list**. The
termination goal of each recursive call ("the argument is smaller than `n`") is not proved in the
spec fn but at the **end of `f`'s body**, under that call's branch condition. `f` has the spec fn's
parameters and no `requires`, `ensures` or `decreases`. Its body knows `C` (the `when` condition)
but not the branch condition, so it opens the same branch with an `if` and proves the decrease
there. For arguments where `C` is false the spec fn's value is left unspecified, so facts about it
need `C`. Placeholders: `rounds(n, k)`, rounds of an elimination where each round keeps
`floor(n * k / (k + 1))` of the `n` players, with `when k >= 1`; the via fn `rounds_dec`.

| Experiment | Verifier |
|---|---|
| probe `assert(k >= 1);` | ✓ known |
| probe `assert(n >= 1);` | ✗ unknown |
| off R2 `assert(n * k / (k + 1) < n) by (nonlinear_arith) requires n >= 1, k >= 1;` | ✗ termination `rounds(n * k / (k + 1), k)` |

The termination error points at the recursive call in the spec fn, not at the via fn: the via fn
is where the missing fact goes.

## Part 2 · `lemma_ndigits_bound`

Statement: for `b >= 2` and `n >= 1`, with `d = ndigits(n, b)`: `pow(b, d - 1) <= n < pow(b, d)`,
where `pow(b, k)` is `b` to the power `k`. So `n` has exactly `d` digits in base `b`. (For `n == 0`
the left bound fails: `ndigits(0, b) == 1` but `pow(b, 0) == 1 > 0`; hence `n >= 1`.)

### Induction along a via-terminated function

**R3 · a recursive lemma that follows a via-terminated spec fn** has its **own** termination goal.
With `decreases n`, every recursive call adds the goal "argument `< n`" to the **goal list**, and
the via fn does not supply it: a via fn serves one spec fn only. Assert the decrease before the
call. The call itself is the induction hypothesis: it changes the **context** with the lemma's
`ensures` at the smaller argument. Where the `when` condition is known, the spec fn unfolds as
usual. Placeholders: `rounds(n, k) <= n` with `requires k >= 1`, the next argument
`m = n * k / (k + 1)`.

| Experiment | Verifier |
|---|---|
| probe `assert(rounds(n, k) == 1 + rounds(m, k));` | ✓ known |
| off R3 `assert(m < n) by (nonlinear_arith) requires n >= 1, k >= 1, m == n * k / (k + 1);` | ✗ termination `r3_rounds_le(m, k);` · ✗ postcondition `rounds(n, k) <= n` |
| off R3 `r3_rounds_le(m, k);` | ✗ postcondition `rounds(n, k) <= n` |

Without the assert there are two failures: the call's termination, and the postcondition, which
needed `m < n` as well.

### Unfolding at 1

**R4 · `assert(f(x, 0) == v0);` then `assert(f(x, 1) == <f's body at 1, inner call replaced by v0>);`**
change the **context**. The verifier unfolds a recursive spec fn one level at the terms a goal
mentions, but at `k == 1` that leaves a product of a variable with the inner call, and the plain
value is not proved. Assert the levels from the inside out, writing the body's form with the inner
value filled in: `(a + 1) * 1`, not `a + 1`. The outer assert is the one the goal needs. Whether it
verifies alone depends on the rest of the function: it does in W1, it does not in `r4_unfold`. So
assert the inner level first. Placeholders: `rise(a, k) = (a + 1) * … * (a + k)`, the rising
product, with `rise(a, 0) == 1`.

| Experiment | Verifier |
|---|---|
| probe `assert(rise(a, 1) == a + 1);` | ✗ unknown |
| off R4 `assert(rise(a, 0) == 1);` | ✗ assertion `assert(rise(a, 1) == (a + 1) * 1);` |
| off R4 `assert(rise(a, 1) == (a + 1) * 1);` | ✗ postcondition `a < rise(a, 1)` |

### Worked combination

**W1 · R4 + R3 + R1:** `a < rise(a, k)` for `k >= 1`, by induction on `k` with the base case at 1.
The base case asserts `rise(a, 1)` in its body's form (R4). The step calls the lemma at `k - 1`
(the induction hypothesis), then one nonlinear step whose `requires` list the unfolding of
`rise(a, k)`, the hypothesis and `k >= 1` (R1). The exercise's lemma has the same shape: a base
case at `n < b`, one call, one nonlinear step.

| Experiment | Verifier |
|---|---|
| off W1 `assert(rise(a, 1) == (a + 1) * 1);` | ✗ postcondition `a < rise(a, k)` |
| probe `assert(a < rise(a, k));` | ✗ unknown |
| off W1 `assert(a < rise(a, k)) by (nonlinear_arith) requires rise(a, k) == (a + k) * rise(a, (k - 1) as nat), a < rise(a, (k - 1) as nat), k >= 1;` | ✗ postcondition `a < rise(a, k)` |

The probe shows that the call alone does not give the goal: the step from the hypothesis to
`rise(a, k)` multiplies by `a + k`, which needs `nonlinear_arith`.

## Traps

- **The via fn does not know the branch condition** (R2). `assert(n / b < n) by (nonlinear_arith)
  requires n >= b, b >= 2;` at the top of the body fails with "requires not satisfied"; inside
  `if n >= b { … }` it verifies. The implication form `assert(n >= b ==> n / b < n) by
  (nonlinear_arith) requires b >= 2;` at the top also verifies: what counts is that the fact holds
  under the branch condition at the end of the body.
- **`nonlinear_arith` sees only its own `requires`** (R1). `b >= 2` holds in the via fn and in the
  lemma, yet the blocks that prove `n / b < n` and `1 <= m < n` need it listed. The same for
  `pow(b, d) == b * pow(b, (d - 1) as nat)`: known outside after unfolding, invisible inside until
  listed. List what the step uses, no more: the final step of the lemma does not use `b >= 2`.
- **A via fn serves one function.** Writing `via ndigits_decreases` on the lemma too gives "same
  proof function used for two different decreases_by/recommends_by". The lemma uses `decreases n`
  and asserts `n / b < n` itself (R3).
- **A via fn takes no `requires`.** Verus rejects it ("cannot have requires clauses"); the condition
  belongs in the spec fn's `when`.
- **`pow(b, 1) == b` is not proved directly** (R4): it fails with "assertion failed". The goal
  needs `pow(b, 1) == b * 1`, the body's form. Assert `pow(b, 0) == 1` before it: the finished
  lemma verifies without that line, but the `pow(b, 1)` assert alone then fails as soon as the
  step case is incomplete (for example, step 5 missing the bound `pow(b, d - 1) <= m`).
- **`(ndigits(n, b) - 1) as nat`** is an `int` subtraction cast to `nat` (`--expand-errors` prints
  `clip(nat, …)`). For `b >= 2`, `ndigits(n, b) >= 1`, so the cast gives the true `d - 1`; for
  `b < 2` the value of `ndigits` is unspecified.
- **`rlimit` is banned:** `#[verifier::rlimit(N)]` on a function would override the checker's limit.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a nonlinear fact (product, division by a variable) | `assert(F) by (nonlinear_arith) requires A, B;` | R1 |
| a spec fn whose decrease needs a proof | `decreases n when C via f` and `#[via_fn] proof fn f(same params) { … }` | R2 |
| the via fn's body | `if <branch of the call> { assert(arg < n) by (nonlinear_arith) requires …; }` | R2 |
| a lemma recursing at a nonlinear smaller argument | `decreases n,` then `assert(m < n) by (nonlinear_arith) requires …;` before the call | R3 |
| the induction hypothesis | the recursive call `lemma(m, b);` | R3 |
| the value of a product-shaped spec fn at 1 | `assert(f(x, 0) == v0); assert(f(x, 1) == x * v0);` (body's form) | R4 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
