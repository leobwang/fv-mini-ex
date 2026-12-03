# M020 · Integer log2: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `while` loops with invariants and
`decreases`, `u32`/`u64`, `spec fn`, `proof fn`; E016 (`assert(F) by (nonlinear_arith)` bounds a
product). **New here:** products of a spec value and a variable in an invariant, unfolding a
spec fn at its start value, what the nonlinear prover cannot see (the function's `requires`,
earlier asserts), `let ghost`, and what survives a loop.

`pow2(n)` is the exercise's `2^n` and `pow3(n)` the guide's `3^n`, both defined by recursion
(`pow3(0) == 1`, `pow3(n) == 3 * pow3(n - 1)`). floor(log2 n) is the `r` with `2^r <= n < 2^(r+1)`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M020` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| invariant not satisfied before loop | the invariant is false at the start, or the verifier cannot evaluate it there | state the spec fn's start value, `assert(pow2(0) == 1);` (R1) |
| invariant not satisfied at end of loop body | invariant + guard, then the body, do not give the invariant again; with products, usually a missing nonlinear step | one `by (nonlinear_arith)` step per product clause, before the update (R4) |
| possible arithmetic underflow/overflow | an exec `+` may leave its type's range (here the counter's `r + 1`) | a bound on the counter in the invariant (R3) |
| requires not satisfied (at a `by (nonlinear_arith) requires …` assert) | a fact listed after `requires` is not known at that point | make it known first (often an invariant that survives the loop, R2) |
| assertion failed (on a `by (nonlinear_arith)` assert) | the listed `requires` and the variables' types do not imply the fact | list the missing fact after `requires` (R4) |
| postcondition not satisfied | what the verifier knows at the end does not imply that clause; the ✘ part of the tree is the half not proved | after a loop: a stronger invariant (R2) or a step that turns a product into a linear term (R5) |
| decreases not satisfied | a pass may not make the measure smaller | an invariant such as `m >= 1`, so `m / 3 < m` |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees Verus writes the spec values it evaluates as `tmp%%`, and `old(n)` for the parameter
`n`; `clip(nat, r + 1)` is `r + 1` as a `nat`.

---

## Part 1 · `ilog2`

Statement: for `n: u64` with `n >= 1`, return `r: u64` with `pow2(r) <= n < pow2(r + 1)`, the floor
of `log2 n`. The intended code halves `m = n` until it reaches 1, counting the halvings in `r`.

### The start value

**R1 · `assert(pow3(0) == 1);`** changes the **context**: it adds the value of the spec fn at the
start value. Where `pow3(k)` sits inside a product with a variable (`pow3(k) * n`), the verifier
does not work out `pow3(0)` by itself, so an invariant or postcondition of that shape is not proved
at `k = 0`. One unfolding at a symbolic argument, `pow3(j + 1) == 3 * pow3(j)`, it does find by
itself. Placeholders: `n j: u64`, the result `k = 0`.

| Experiment | Verifier |
|---|---|
| probe `assert(pow3(0) * n == n);` | ✗ unknown |
| probe `assert(pow3(j as nat + 1) == 3 * pow3(j as nat));` | ✓ known |
| off R1 `assert(pow3(0) == 1);` | ✗ postcondition `pow3(k as nat) * n == n,` |

### Invariants for the halving loop

**R2 · an invariant that survives the loop** changes the **goal list**: after the loop the verifier
knows only the invariants and the negated guard. `while m >= 10` ends with `m < 10`, so a lower
bound on `m` after the loop must come from an invariant (here `m >= 1`, kept because `m >= 10`
gives `m / 10 >= 1`). In the exercise `m >= 1` and `!(m > 1)` give `m == 1`. Placeholders:
`n: u32` with `n >= 1`, the running value `m: u32`.

| Experiment | Verifier |
|---|---|
| off R2 `m >= 1,` | ✗ postcondition `1 <= d < 10,` |

**R3 · a bound on a step counter** changes the **goal list**: it adds "the bound holds and is kept",
and in exchange the counter's `c + 1` cannot overflow. When every pass takes at least 1 off `m`,
`c + m <= n` is kept (c grows by 1, m drops by at least 1), and it gives `c <= n`. Halving
`m >= 2` takes at least 1 off it too. Placeholders: `n: u32`, the counter `c: u32`, the shrinking
`m: u32`.

| Experiment | Verifier |
|---|---|
| off R3 `c + m <= n,` | ✗ overflow `c = c + 1;` · ✗ postcondition `c <= n,` · ✘ `c + 1 < 4294967296` |

### Nonlinear steps

**R4 · `assert(F) by (nonlinear_arith) requires A;`** changes the **goal**: `F` is proved by the
nonlinear prover, which sees **only** the listed `requires` and the types of `F`'s variables (so
`p: nat` gives `p >= 0` for free), not the function's `requires` or earlier asserts. Afterwards
`F` is known. `let ghost p = pow3(k as nat);` names a spec value for the proof only (a ghost
variable does not exist in the compiled code), so the assert stays short; `p` is just `pow3(k)`.
Without any step the verifier does not multiply inequalities by a variable at all. Placeholders:
`k m: u64` with `m >= 4`, `p = pow3(k)`.

| Experiment | Verifier |
|---|---|
| probe `assert(4 * p <= p * m);` | ✗ unknown |
| probe `assert(4 * p <= p * m) by (nonlinear_arith);` | ✗ unknown |
| off R4 `assert(4 * p <= p * m) by (nonlinear_arith) requires m >= 4;` | ✗ postcondition `4 * pow3(k as nat) <= pow3(k as nat) * m,` |

The second probe fails although `m >= 4` is the function's own `requires`: the nonlinear prover
does not see it.

### After the loop: a pinned factor

**R5 · a product with a pinned compound factor** changes the **context**: with `k` known to be 3,
the verifier rewrites `p * k` to `3 * p` by itself, but not `p * (k + 1)` to `4 * p`. One
`assert(p * (k + 1) == 4 * p) by (nonlinear_arith) requires k == 3;` adds it. In the exercise the
pinned value is `m == 1` after the loop, and the product is `p * (m + 1)`. Placeholders: `p n: nat`,
`k: nat` with `3 <= k < 4`.

| Experiment | Verifier |
|---|---|
| probe `assert(k + 1 == 4);` | ✓ known |
| probe `assert(p * k == 3 * p);` | ✓ known |
| probe `assert(p * (k + 1) == 4 * p);` | ✗ unknown |
| off R5 `assert(p * (k + 1) == 4 * p) by (nonlinear_arith) requires k == 3;` | ✗ postcondition `n < 4 * p,` |

### Worked combinations

**W1 · R1 + R2 + R3 + R4:** strip every factor 3 from `n >= 1`, returning `(k, m)` with
`pow3(k) * m == n` and `m % 3 != 0`. Before the loop: `pow3(0) == 1` (R1). Invariant: `m >= 1`, so
a pass takes at least 1 off `m` (R2's lower bound, used inside the loop here); the counter bound
`k + m <= n` (R3); and the product invariant `pow3(k) * m == n`, an equation where the exercise has
two inequalities. Body: one nonlinear step shows that tripling `pow3(k)` and dividing `m` by 3 keeps
the product (R4).

| Experiment | Verifier |
|---|---|
| off W1 `assert(pow3(0) == 1);` | ✗ invariant on entry `pow3(k as nat) * m == n,` |
| off W1 `m >= 1,` | ✗ invariant maintained `k + m <= n,` · ✗ termination `while m % 3 == 0` |
| off W1 `k + m <= n,` | ✗ overflow `k = k + 1;` · ✘ `k + 1 < 18446744073709551616` |
| off W1 `pow3(k as nat) * m == n,` | ✗ postcondition `pow3(res.0 as nat) * res.1 == n,` · ✘ `pow3(res.0) * res.1 == old(n)` |
| off W1 `assert(3 * p * (m / 3) == p * m) by (nonlinear_arith) requires m % 3 == 0;` | ✗ invariant maintained `pow3(k as nat) * m == n,` |

Without `m >= 1`, `m == 0` would stay 0 forever (`0 % 3 == 0`), and `k + m <= n` breaks.

The exercise uses the same loop shape with `m / 2`, but `m / 2` rounds down when `m` is odd, so
`pow2(r) * m == n` is not kept; the equation becomes the two inequalities
`pow2(r) * m <= n < pow2(r) * (m + 1)`: two nonlinear steps in the body (R4), and one after the
loop (R5).

## Traps

- **Products of two variables are nonlinear** (`pow2(r) * m`, `p * (m + 1)`). The verifier does not
  move them by itself; each change needs a `by (nonlinear_arith)` step (R4, R5).
- **Inside `by (nonlinear_arith)` only the listed `requires` are known** (R4), plus the variables'
  types: a `nat` or `u64` is already `>= 0`. Listing `p >= 0, m >= 0` is harmless but adds
  nothing; listing a fact that is only in the context (`m == 1`) is what makes a step work.
- **The start value of `pow2`** is not worked out inside `pow2(r) * m` (R1). Without
  `assert(pow2(0) == 1);` both sandwich clauses are "not satisfied before loop", though they are
  true.
- **`r + 1` is an exec addition on `u64`** and needs a bound (R3). `r + m <= n` is the simplest:
  it holds at the start (`0 + n <= n`) and each pass takes at least 1 off `m`.
- **The loop forgets `m >= 1`** unless it is an invariant (R2); then `m == 1` after the loop is not
  known, and the final step's `requires m == 1` fails.
- **`p * (m + 1)` with `m == 1` is not `2 * p` to the verifier** (R5), even though `p * m` with
  `m == 1` is `p`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the spec fn's start value inside a product invariant | `assert(pow2(0) == 1);` before the loop | R1 |
| a fact after the loop that the guard does not give | an invariant, e.g. `m >= 1` (with `!(m > 1)`: `m == 1`) | R2 |
| a step counter cannot overflow | `invariant r + m <= n` (m drops by at least 1 per pass) | R3 |
| name a spec value for asserts | `let ghost p = pow2(r as nat);` | R4 |
| a product fact the verifier does not find | `assert(F) by (nonlinear_arith) requires A, B;` | R4 |
| a product with a pinned compound factor | `assert(p * (k + 1) == 4 * p) by (nonlinear_arith) requires k == 3;` | R5 |
| an exact product invariant for a dividing loop | `invariant pow3(k as nat) * m == n` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
