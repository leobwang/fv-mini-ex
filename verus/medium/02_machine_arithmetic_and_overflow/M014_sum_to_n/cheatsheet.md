# M014 · Sum 0..n by a loop: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `u32`/`u64`, `assert`, and that
arithmetic in spec code (`ensures`, `invariant`, `assert`) is on `int` while exec arithmetic must
stay in its type's range. E016 (*Square of a u32*): `assert(F) by (nonlinear_arith) requires A;`.
**New here:** `while` loops with `invariant` and `decreases`, loop isolation, a linear overflow
bound in an invariant, and `by (nonlinear_arith)` for a product identity inside a loop.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M014` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows after the loop (the invariant and the negated guard) does not imply that clause | an invariant that supplies the missing fact (R1) |
| invariant not satisfied at end of loop body | invariant + guard at the start of the body, then the body, do not give the invariant again | a step in the body (R4), or a stronger invariant |
| invariant not satisfied before loop | the invariant is false at the start | fix the start values or the invariant at `i = 0` |
| possible arithmetic underflow/overflow | an exec `+ - *` may leave its type's range | a bound in the invariant (R3), with the `requires` it rests on restated (R2) |
| loop must have a decreases clause | a `while` loop without `decreases` (this is reported before verification starts) | `decreases n - i,` after the invariants (R1) |
| assertion failed (on a `by (nonlinear_arith)` assert) | the nonlinear prover could not prove it from its own `requires` alone | restate the facts it needs in `requires` (R4) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed check split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees `4294967296` is 2^32 (the u32 range ends below it) and `18446744073709551616` is 2^64.

---

## Part 1 · `sum_to_n`

Statement: compute `r = 0 + 1 + ... + n` with a loop (no closed formula in the code) and prove
`r == n * (n + 1) / 2`. `n <= 1_000_000` makes every partial sum fit in `u64`
(at most about `5 · 10^11`).

### The loop

**R1 · `while g invariant J decreases e { … }`** changes the **goal list**. The verifier proves `J`
before the loop, proves that one pass of the body keeps `J` (assuming `J` and the guard `g`), and
proves the code after the loop from `J` and **not** `g` only. So an invariant `c <= n` is what turns
"not `c < n`" into `c == n` after the loop. A `while` loop also needs `decreases e`: `e` stays `>= 0`
and every pass makes it smaller. Placeholders: `n: u32`, the counter `c: u32`.

| Experiment | Verifier |
|---|---|
| off R1 `c <= n,` | ✗ postcondition `c == n` |
| off R1 `decreases n - c,` | ✗ termination `while c < n` |
| probe `assert(c < n);` | ✓ known |

The `decreases` error is "loop must have a decreases clause", reported on the `while` line before
any verification runs.

**R2 · loop isolation** changes the **context** inside a loop: the function's `requires` are **not**
known there. The body and the invariant see only the invariant and the guard. A bound the loop needs
is restated in the invariant, where it holds trivially before the loop. Placeholders: `n: u32` with
`requires n <= 1000`, the total `c: u32` with `c == 5 * i`.

| Experiment | Verifier |
|---|---|
| off R2 `n <= 1000,` | ✗ overflow `c = c + 5;` · ✘ `c + 5 < 4294967296` |

### Arithmetic that cannot overflow

**R3 · a bound in the invariant** changes the **goal list**: it adds "the bound holds and is kept",
and in exchange the running total's next `+` is safe. A bound `t <= i * K`, a variable times a
literal, is linear, so the verifier keeps it without help: from `t <= i * 6` and `i % 7 <= 6` it
gets `t + i % 7 <= (i + 1) * 6`. Pick `K` as the most one pass can add, and check that
`(largest i + 1) * K` fits the type. An exact invariant that is a product of variables
(`2 * s == i * (i + 1)`, `p == i * m`) gives **no** bound by itself: the solver does not reason
about such products (W1 shows it). Placeholders: `n: u32` with `n <= 1000`, the total `t: u32`.

| Experiment | Verifier |
|---|---|
| off R3 `t <= i * 6,` | ✗ overflow `t = t + i % 7;` · ✗ postcondition `t <= 6 * n` |

### Products of variables

**R4 · `assert(F) by (nonlinear_arith);`** changes the **goal**: `F` is proved by the nonlinear
prover, and afterwards `F` is known. The default solver treats `x * y` of two variables as opaque,
so it does not multiply out `(x + 1) * (x + 1)`, and a plain `assert` of that identity fails. The
nonlinear prover sees **only** `F`, its own `requires` and the types of `F`'s variables, not the
function's `requires` or facts known earlier. A ring identity needs nothing more; a fact that uses a
hypothesis (here `t == x * x`) needs it restated with `requires`. Placeholders: `x, t: int` with
`requires t == x * x`.

| Experiment | Verifier |
|---|---|
| probe `assert((x + 1) * (x + 1) == x * x + 2 * x + 1);` | ✗ unknown |
| probe `assert(t + 2 * x + 1 == (x + 1) * (x + 1)) by (nonlinear_arith);` | ✗ unknown |
| probe `assert(t + 2 * x + 1 == (x + 1) * (x + 1)) by (nonlinear_arith) requires t == x * x;` | ✓ known |
| off R4 `assert((x + 1) * (x + 1) == x * x + 2 * x + 1) by (nonlinear_arith);` | ✗ postcondition `t + 2 * x + 1 == (x + 1) * (x + 1)` |

In a loop, the identity to state is the one that links the exact invariant at `i` to the same
invariant at `i + 1`: multiply out the new right-hand side so it becomes the old one plus a linear
term.

### Worked combinations

**W1 · R1 + R2 + R3 + R4:** multiply by repeated addition, `p == n * m` in `u32`, with
`n, m <= 1000`. Invariant: `i <= n` and the restated bounds on `n` and `m` (R1, R2); `p == i * m`,
the exact value; `p <= i * 1000`, the linear bound for `+ m` (R3). Body, before the updates: the
product identity `(i + 1) * m == i * m + m` (R4).

| Experiment | Verifier |
|---|---|
| off W1 `n <= 1000,` | ✗ overflow `p = p + m;` · ✘ `p + m < 4294967296` |
| off W1 `m <= 1000,` | ✗ invariant maintained `p <= i * 1000,` · ✗ overflow `p = p + m;` · ✘ `p + m < 4294967296` |
| off W1 `p == i * m,` | ✗ postcondition `p == n * m` |
| off W1 `p <= i * 1000,` | ✗ overflow `p = p + m;` · ✘ `p + m < 4294967296` |
| probe `assert(p + m <= (i + 1) * 1000);` | ✓ known |
| off W1 `assert((i + 1) * m == i * m + m) by (nonlinear_arith);` | ✗ invariant maintained `p == i * m,` |

Without `p <= i * 1000` the overflow comes back even though `p == i * m` and `m <= 1000` are both
known: getting `p <= i * 1000` from them is nonlinear. The exercise has the same shape, with the
exact invariant `2 * s == i * (i + 1)` and the bound `s <= i * K`.

## Traps

- **Loops only see their invariant** (R2). Restate the bound on `n` inside it; without it the bound
  on `s` cannot be kept and `s + i` may overflow.
- **The exact invariant does not bound `s`.** `2 * s == i * (i + 1)` is a product of variables, so
  the solver gets no upper bound on `s` from it. Keep a separate linear bound `s <= i * K` (R3).
- **A plain `assert` of a product identity fails** (R4). `(i + 1) * (i + 2)` is not multiplied out
  by the default solver; state the identity `by (nonlinear_arith)` before the updates.
- **`by (nonlinear_arith)` sees nothing from around it.** It proves its fact from its own `requires`
  only. A pure identity needs none; anything else needs its hypotheses restated (R4).
- **Avoid division in the invariant where you can.** `2 * s == i * (i + 1)` keeps the step a plain
  identity; the `/ 2` of the postcondition is by a literal, which the solver handles after the loop.
- **Order of the updates matters for the identity.** If `i` is incremented before `s = s + i`, the
  new `s` is the old `s` plus the new `i`; the identity must match that order.
- **`while` needs `decreases`** (R1). Without it Verus stops with "loop must have a decreases
  clause" before it verifies anything; `decreases n - i,` goes after the invariants.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a loop with a counter | `while i < n invariant i <= n, … decreases n - i, { … }` | R1 |
| `i == n` after the loop | keep `i <= n` in the invariant | R1 |
| a `requires` fact inside the loop | restate it in the invariant | R2 |
| a running total cannot overflow | `invariant s <= i * K` (K a literal) | R3 |
| multiply out a product of variables | `assert((x + 1) * y == x * y + y) by (nonlinear_arith);` | R4 |
| a nonlinear fact from hypotheses | `assert(F) by (nonlinear_arith) requires A, B;` | R4 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
