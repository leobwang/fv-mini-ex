# M019 · Integer square root: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `while` loops with invariants, `u32`/`u64`,
`assert`, `proof fn`; loop isolation (a `requires` the loop needs is restated in the invariant).
**New here:** a product computed in a wider type and the bound its overflow check needs,
`decreases` on a `while` loop that counts up, and `assert … by (nonlinear_arith) requires …` in
both directions (a factor bound from a product bound, and a product bound from a factor bound).

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M019` checks that.

## Reading the verifier output

In the prose below, `a^b` is `a` to the power `b` (in Rust code `^` is XOR).

| Verus says | It means | Usual fix |
|---|---|---|
| possible arithmetic underflow/overflow (on a u64 product of widened values) | the solver cannot show the product stays below 2^64: it does not multiply the factors' bounds | a known fact bounding the same product: in `requires`, an invariant, or a `by (nonlinear_arith)` assert (R1) |
| possible arithmetic underflow/overflow (on a u32 product) | the product may not fit in 32 bits | compute it in `u64` (R1) |
| loop must have a decreases clause | every `while` loop needs a termination measure | `decreases K - i` for a counter `i` that grows (R2) |
| decreases not satisfied at end of loop | the measure is not shown to shrink, or to stay `>= 0` | a bound `i < K` known in the body, from the guard or an invariant (R2) |
| assertion failed (on a plain `assert` about a product) | Verus does not do nonlinear reasoning by itself | `by (nonlinear_arith)` (R3, R4) |
| assertion failed (on a `by (nonlinear_arith)` assert) | the prover's own `requires` and the variables' types do not imply it | list in `requires` the facts it needs (R4) |
| requires not satisfied (pointing at a `by (nonlinear_arith) requires A`) | `A` is not known at the assert | an earlier step that supplies `A` |
| invariant not satisfied at end of loop body | invariant + guard, then one pass of the body, do not give the invariant again | a step in the body (R3, R4) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees Verus writes `clip(u64, x)` for `x` cast to `u64` (for a `u32` `x` its value equals
`x`), `tmp%` for a temporary that holds an already computed operand (in the exercise's loop test,
`tmp% * clip(u64, clip(u64, r) + 1)`, it is the left factor `r as u64 + 1`),
`18446744073709551616` for 2^64, `4294967296` for 2^32, and `old(n)` for the argument `n`.

---

## Part 1 · `isqrt`

Statement: for `n: u32`, return the integer square root `r`, rounded down: `r * r <= n` and
`n < (r + 1) * (r + 1)`, over unbounded `int`. Since `n < 2^32`, `r < 2^16`, but the test
"does `(r + 1)^2` still fit under `n`" squares a `u32`, which can need 64 bits.

### The loop test

**R1 · widening `x as u64` before a product** changes the **goal**: the overflow goal of the
`u64` product is "the `int` product is below 2^64". The solver does not multiply bounds, so the
types of the factors (each below 2^32) do not give it, even though it is true. A known fact that
bounds the **same** product (in `requires`, or in a loop an invariant) discharges it. Computed in
`u32`, the product would have to stay below 2^32, which nothing guarantees. Placeholders: `w, h:
u32`, the product `a: u64` with the bound `w * h <= 0xFFFF_FFFF_FFFF` in `requires`.

| Experiment | Verifier |
|---|---|
| off R1 `w * h <= 0xFFFF_FFFF_FFFF,` | ✗ overflow `(w as u64) * (h as u64)` · ✘ `clip(u64, w) * clip(u64, h) < 18446744073709551616` |
| probe `let bad: u32 = w * h;` | ✗ overflow `let bad: u32 = w * h;` · ✘ `w * h < 4294967296` |

In the exercise the product is the loop test's `(r + 1)^2`, and the fact that bounds it is an
invariant, since the test is checked at the top of every pass.

### Termination

**R2 · `decreases K - i`** on a `while` loop that counts `i` up changes the **goal list**: every
pass must make `K - i` smaller and keep it `>= 0`. Smaller is automatic, since `i` grows. `>= 0`
needs a bound `i < K` that is known in the body, from the guard or the invariant. A loop without
`decreases` is rejected outright. Placeholders: `n: u32` with `requires n <= 1000`, the counter
`i`, the measure `1000 - i`.

| Experiment | Verifier |
|---|---|
| off R2 `n <= 1000,` | ✗ termination `while i != n` |
| off R2 `decreases 1000 - i,` | ✗ termination `while i != n` |

The first is "decreases not satisfied at end of loop" (loop isolation hides the `requires`, so
`i < 1000` is unknown); the second is "loop must have a decreases clause".

### Two nonlinear bounds

**R3 · a contradiction-style bound** `assert(x <= B) by (nonlinear_arith) requires x * x <= B * B;`
changes the **goal**: from a bound on a product it proves a bound on a factor, because a bigger `x`
would make `x * x` too big. A plain `assert` cannot, since that needs nonlinear reasoning. The
nonlinear prover sees **only** its `requires` and the types of the variables. Afterwards the factor
bound is known; in the guide it makes `x * 4_000_000` safe (a variable times a literal is linear).
Placeholders: `x: u32` with `x * x <= 1_000_000`.

| Experiment | Verifier |
|---|---|
| probe `assert(x <= 1000);` | ✗ unknown |
| off R3 `assert(x <= 1000) by (nonlinear_arith) requires x * x <= 1_000_000;` | ✗ overflow `x * 4_000_000` · ✘ `x * 4000000 < 4294967296` |

**R4 · a forward bound** `assert((x + 1) * (x + 1) <= C) by (nonlinear_arith) requires x < B;`
changes the **goal**: from a bound on `x` it proves a bound on a product of `x`. A plain `assert`
fails, and so does `by (nonlinear_arith)` without `requires`: the prover does not see the
function's `requires`, only the type of `x` (below 2^32), which is too weak. The type helps only
for a variable with a machine type: a name bound by `let` inside `proof { }` is a ghost `int` with
no bound at all, so a sign fact such as `r1 > 0` must be listed in `requires` as well.
Placeholders: `x: u32` with `x < 1000`.

| Experiment | Verifier |
|---|---|
| probe `assert((x + 1) * (x + 1) <= 1_000_000);` | ✗ unknown |
| probe `assert((x + 1) * (x + 1) <= 1_000_000) by (nonlinear_arith);` | ✗ unknown |
| off R4 `assert((x + 1) * (x + 1) <= 1_000_000) by (nonlinear_arith) requires x < 1000;` | ✗ postcondition `(x + 1) * (x + 1) <= 1_000_000,` |

### Worked combinations

**W1 · R1 + R2 + R3 + R4:** the quotient `n / m` by counting, the largest `k` with `k * m <= n`.
The test `(k + 1) * m <= n` is computed in `u64` (R1), and an invariant bounds its product, so the
test cannot overflow. In the body, a contradiction-style bound `k + 1 <= n` (R3) keeps the measure
`n - k` non-negative (R2) and makes `k + 1` safe; then a forward bound on the next test's product
(R4) keeps the invariant. After the loop the negated test is the second postcondition.

| Experiment | Verifier |
|---|---|
| off W1 `k * m <= n,` | ✗ postcondition `k * m <= n` · ✘ `k * old(m) <= old(n)` |
| off W1 `(k + 1) * m <= 0x2_0000_0000,` | ✗ overflow `while (k as u64 + 1) * (m as u64) <= n as u64` · ✘ `clip(u64, clip(u64, k) + 1) * clip(u64, m) < 18446744073709551616` |
| off W1 `assert(k + 1 <= n) by (nonlinear_arith) requires (k + 1) * m <= n, m >= 1;` | ✗ overflow `k = k + 1;` · ✗ termination `k = k + 1;` · ✘ `k + 1 < 4294967296` |
| off W1 `assert((k + 2) * m <= 0x2_0000_0000) by (nonlinear_arith) requires (k + 1) * m <= n, m < 0x1_0000_0000;` | ✗ invariant maintained `(k + 1) * m <= 0x2_0000_0000` |
| probe `assert(n < (k + 1) * m);` | ✓ known |

The exercise has the same shape with a square instead of `k * m`: the product bound in the
invariant, a contradiction-style bound on `r + 1` from `(r + 1)^2 <= n < 2^32`, and a forward
bound on the next square.

## Traps

- **The loop test is overflow-checked using only the invariant.** It runs at the top of every
  pass, so the bound on its product must be an invariant, not a fact proved in the body (R1).
- **Widening alone is not enough.** `(r as u64 + 1) * (r as u64 + 1)` always fits in 64 bits, but
  the solver does not multiply bounds: it still reports an overflow until a fact bounds that
  product (R1).
- **The nonlinear prover sees only its own `requires`** (and the variables' types). Facts from the
  invariant, the guard or earlier asserts must be listed there (R3, R4).
- **`requires` of a `by (nonlinear_arith)` assert are goals at that point.** If an earlier step
  that supplies them is missing, Verus reports "requires not satisfied" on them.
- **A counting-up loop needs `decreases K - r` and a bound `r < K`** known in the body (R2). In the
  exercise the R3 step already proves `r + 1 < K` in the body, so an invariant `r < K` keeps the
  bound visible but is not strictly needed.
- **After the loop, the negated test is known in `int` terms**: `!((r + 1)^2 <= n)` computed in
  `u64` is `n < (r + 1) * (r + 1)`, the second postcondition.
- **A `let` inside `proof { }` is an `int`.** In the exercise `let r1 = r + 1;` in a proof block
  gives a ghost `int` with no type bound, unlike the `u32` `x` of R3 and R4. The nonlinear prover
  then does not know `r1 > 0`; leave it out of the R4 step's `requires` and the result is
  "assertion failed". List the sign fact in `requires` (R4).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the square of a `u32` in exec code | `(r as u64 + 1) * (r as u64 + 1)` | R1 |
| a u64 product that cannot overflow | a known bound on the same product, e.g. `invariant (k + 1) * m <= C` | R1 |
| a while loop that counts up terminates | `decreases K - i` with `i < K` known in the body | R2 |
| a factor bound from a product bound | `assert(x <= B) by (nonlinear_arith) requires x * x <= B * B;` | R3 |
| a product bound from a factor bound | `assert((x + 1) * (x + 1) <= C) by (nonlinear_arith) requires x < B;` | R4 |
| facts the nonlinear prover needs | list them all in its `requires` | R3, R4 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
