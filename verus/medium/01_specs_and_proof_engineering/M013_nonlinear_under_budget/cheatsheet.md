# M013 · Modular product under the rlimit: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `proof fn` with `requires`/`ensures`, `assert`, calling a lemma; calling a
vstd lemma (E030); `assert(F) by (nonlinear_arith) requires A, B;` sees only `A, B` (M008).
**New here:** the solver's budget per query (the rlimit) and the error "Resource limit (rlimit)
exceeded"; splitting a `%` identity into a nonlinear step that only multiplies out plus vstd
lemmas for every property of `%` (`lemma_fundamental_div_mod`, `lemma_mod_multiples_vanish`,
`lemma_mod_twice`); reusing a proved lemma at chosen arguments.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M013` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| assert_nonlinear_by: Resource limit (rlimit) exceeded (on a `by (nonlinear_arith)` assert; the row kind is `out of resource`) | the solver used up its budget on that one query without an answer. The fact may well be true. Typical cause: the step needs what `%` or `/` by a variable means, such as `(m * k + r) % m == r % m` (a `%` term it only carries along is fine) | split it: a multiply-out identity for nonlinear_arith (R1), the `%` facts from vstd lemmas (R2, R3, R4) |
| function body check: Resource limit (rlimit) exceeded (on the function's name, not on one assert) | the query for the whole function body ran out of budget: every fact in its context, including all lemmas brought in by `broadcast use` and, under `#[verifier::nonlinear]`, nonlinear reasoning over the whole body | remove the `broadcast use` of a large arithmetic group or the attribute; prove the nonlinear part in its own `by (nonlinear_arith)` step (R1) and call the `%` lemmas you need by name |
| postcondition not satisfied | what the verifier knows at the end does not imply the `ensures` | the missing step: a lemma call or the nonlinear identity |
| assertion failed (on a `by (nonlinear_arith)` assert) | the listed `requires` do not imply the assertion | list the missing fact (for a named value such as `k`, its definition) |
| requires not satisfied (on a fact in a nonlinear_arith `requires` list) | that fact is not known at this point | establish it first, here with a `lemma_fundamental_div_mod` call (R2) |
| precondition not satisfied (on a lemma call) | the callee's `requires` is not known at these arguments | assert it first (`m > 0`, a value `>= 0`) |

In the ✔/✘ tree Verus writes the function's parameters as `old(a)`, and `x * y % m` means
`(x * y) % m`: `*`, `/` and `%` bind equally tight, from the left.

---

## Part 1 · `lemma_mod_mul`

Statement: for `m > 0` and `a, b >= 0`, `(a * b) % m == ((a % m) * (b % m)) % m`: reducing both
factors mod `m` first gives the same remainder. One `by (nonlinear_arith)` on this goal runs out of
budget.

### The budget of a nonlinear step

**R1 · `assert(F) by (nonlinear_arith) requires A;` where `F` only needs multiplying out** changes
the **goal**: `F` is proved by the nonlinear solver from `A` alone, within a fixed budget per query
(the rlimit; `./check` uses 10, solutions must pass at 5). Multiplying out and collecting terms
fits easily, even when a term such as `x % m` appears in `F`: the step treats it as a plain value.
A step that needs what `%` or `/` by a variable *means* (that `x % m` is the remainder of `x` by
`m`) usually does not fit: Verus reports "Resource limit (rlimit) exceeded" on the assert. That
says nothing about truth, only that this query is too hard. So state the product identity, list
the link (`x == m * q + r`) in `requires`, and get every property of `%` from a vstd lemma (R2,
R3, R4). Names for the quotient and the remainder (`q`, `r`) make the step easier to read; they
do not change its cost. Placeholders: `x y q r: int`, `m > 0`, `x == m * q + r`.

| Experiment | Verifier |
|---|---|
| probe `assert(x * y == m * (q * y) + r * y);` | ✗ unknown |
| probe `assert((x * y) % m == (r * y) % m) by (nonlinear_arith) requires m > 0, x == m * q + r;` | ✗ out of resource `assert((x * y) % m == (r * y) % m) by (nonlinear_arith) requires m > 0, x == m * q + r;` |
| probe `assert((x % m) * (m * q + r) == m * ((x % m) * q) + (x % m) * r) by (nonlinear_arith);` | ✓ known |
| off R1 `assert(x * y == m * (q * y) + r * y) by (nonlinear_arith) requires x == m * q + r;` | ✗ postcondition `x * y == m * (q * y) + r * y` |

The first probe: without nonlinear_arith, Verus does not multiply out `(m * q + r) * y`. The second
asks for a true fact that needs what `%` means: out of budget. The third has `x % m` in it three
times but only multiplies out, so it verifies at once: the `%` term is just a value there.

### From `%` to plain arithmetic

**R2 · `lemma_fundamental_div_mod(x, d);`** (vstd, `requires d != 0`) changes the **context**:
afterwards `x == d * (x / d) + x % d` is known. Verus does not link `/` and `%` by a variable
divisor by itself. This gives the names of R1 something to stand for: with `q = x / d` and
`r = x % d` the fact reads `x == d * q + r`. Placeholders: `x: int`, `d > 0`.

| Experiment | Verifier |
|---|---|
| probe `assert(x == d * (x / d) + x % d);` | ✗ unknown |
| off R2 `lemma_fundamental_div_mod(x, d);` | ✗ postcondition `x % d == x - d * (x / d)` |

### Dropping a multiple of m

**R3 · `lemma_mod_multiples_vanish(q, r, m);`** (vstd, `requires 0 < m`) changes the **context**:
`(m * q + r) % m == r % m`. Adding a multiple of `m` does not change the remainder. When
`x == m * q + r` is known, `x % m` and `(m * q + r) % m` are the same term to the verifier, so
`x % m == r % m` follows with no further step. Mind the argument order: the multiplier `q`, then the
rest `r`, then `m`; the ensures has `m * q`, with `m` on the left. This is the `%` step that
nonlinear_arith cannot afford. Placeholders: `x q r: int`, `m > 0`, `x == m * q + r`.

| Experiment | Verifier |
|---|---|
| probe `assert(x % m == r % m) by (nonlinear_arith) requires m > 0, x == m * q + r;` | ✗ out of resource `assert(x % m == r % m) by (nonlinear_arith) requires m > 0, x == m * q + r;` |
| off R3 `lemma_mod_multiples_vanish(q, r, m);` | ✗ postcondition `x % m == r % m` |

### Worked combination

**W1 · R2 + R1 + R3:** `(u + v) % m == ((u % m) + (v % m)) % m`, the same statement for a sum.
Split `u` and `v` (R2). One nonlinear step collects the multiples of `m` into one multiplier,
`u + v == m * (u / m + v / m) + (u % m + v % m)` (R1: `m * (u / m) + m * (v / m)` is
`m * (u / m + v / m)` by distributivity; `u % m` and `v % m` are plain values to the step). Drop
the multiple (R3). The probe asks for the whole identity at once.

| Experiment | Verifier |
|---|---|
| probe `assert((u + v) % m == ((u % m) + (v % m)) % m) by (nonlinear_arith) requires m > 0;` | ✗ out of resource `assert((u + v) % m == ((u % m) + (v % m)) % m) by (nonlinear_arith) requires m > 0;` |
| off W1 `assert(u + v == m * (u / m + v / m) + (u % m + v % m)) by (nonlinear_arith) requires u == m * (u / m) + u % m, v == m * (v / m) + v % m;` | ✗ postcondition `(u + v) % m == ((u % m) + (v % m)) % m` |
| off W1 `lemma_mod_multiples_vanish(u / m + v / m, u % m + v % m, m);` | ✗ postcondition `(u + v) % m == ((u % m) + (v % m)) % m` |

The exercise has the same three moves. What changes is the multiplier: in `(m * qa + ra) * (m * qb + rb)`
every term but `ra * rb` has a factor `m`, and the multiplier is their sum divided by `m`. Any
expression equal to that sum works, since the step only multiplies out.

## Part 2 · `lemma_mod_mul3`

Statement: for `m > 0` and `a, b, c >= 0`, `(a * b * c) % m == ((((a % m) * (b % m)) % m) * c) % m`,
where `a * b * c` is `(a * b) * c`: reduce `a` and `b`, multiply, reduce, then multiply by `c`.
Prove it from `lemma_mod_mul`, with no new nonlinear step. Proving it afresh would need a second
split, of the product `(a % m) * (b % m)`, so calling the proved lemma is the short way.

### Removing a doubled `% m`

**R4 · `lemma_mod_twice(x, m);`** (vstd, `requires m > 0`) changes the **context**:
`(x % m) % m == x % m`. Verus does not know it by itself. After the call, any term containing
`(x % m) % m` can be read with `x % m` in its place. Placeholders: `x y: int`, `m > 0`.

| Experiment | Verifier |
|---|---|
| probe `assert((x % m) % m == x % m);` | ✗ unknown |
| off R4 `lemma_mod_twice(x, m);` | ✗ postcondition `((x % m) % m + y) % m == (x % m + y) % m` |

### Worked combination

**W2 · W1 reused + R4:** `(u + v + w) % m == (((u + v) % m) + w) % m`. Call W1 at `(u + v, w)`: the
left side equals `(((u + v) % m) + (w % m)) % m`. Call W1 at `((u + v) % m, w)`: the right side
equals `((((u + v) % m) % m) + (w % m)) % m`. The two differ only in `((u + v) % m) % m`, which R4
turns into `(u + v) % m`. Every call is needed. The exercise needs one call more: its right side
has `((a % m) * (b % m)) % m` where W2 has `(u + v) % m`, and `lemma_mod_mul(a, b, m)` links the
two.

| Experiment | Verifier |
|---|---|
| off W2 `w1_mod_add(u + v, w, m);` | ✗ postcondition `(u + v + w) % m == (((u + v) % m) + w) % m` |
| off W2 `w1_mod_add((u + v) % m, w, m);` | ✗ postcondition `(u + v + w) % m == (((u + v) % m) + w) % m` |
| off W2 `lemma_mod_twice(u + v, m);` | ✗ postcondition `(u + v + w) % m == (((u + v) % m) + w) % m` |

## Traps

- **"Resource limit (rlimit) exceeded" is not "false".** The query ran out of budget. Splitting it
  helps; repeating it does not. What costs budget is a step that needs what `%` means, not a step
  that merely contains `%`. The whole goal of either lemma, the drop step `(m * k + r) % m == r % m`,
  and the sum identity of W1 all run out of budget as one nonlinear_arith assert.
- **`rlimit` and `nonlinear` are banned.** `#[verifier::rlimit(N)]` on a function overrides the
  checker's limit, and `#[verifier::nonlinear]` turns the whole function into a nonlinear query
  (which also runs out of budget here). The `nonlinear_arith` prover is allowed: the ban matches
  whole words only.
- **The vstd lemmas that state the identity are banned** (`lemma_mul_mod_noop` and its `_general`,
  `_left`, `_right` forms, `lemma_mod_mul_equivalent`). vstd also has broadcast groups: named sets
  of lemmas that `broadcast use vstd::arithmetic::mul::group_mul_properties;` (or
  `group_mod_properties`, …) makes available to every query in the function. They do not prove
  the identity either, and with a vstd split call they can push the whole function over budget
  ("function body check: Resource limit (rlimit) exceeded").
- **nonlinear_arith sees only its own `requires`** (M008). The splits from R2 are known outside the
  block and must be listed inside it; a `let`-named value such as the multiplier needs its
  definition listed too, or the step gives "assertion failed".
- **Argument order of `lemma_mod_multiples_vanish(a, b, m)`**: its ensures is
  `(m * a + b) % m == b % m`. The multiplier comes first, `m` last.
- **Write the multiplier as one term.** `lemma_mod_multiples_vanish` needs `m * k`, so the
  nonlinear step must state `a * b == m * k + …` with every multiple of `m` collected into `k`.
- **`a * b * c` parses as `(a * b) * c`**, so `lemma_mod_mul` applies to it at `(a * b, c)`. The
  `requires` of each call holds without a step: at `(a * b, c)` it needs `a * b >= 0` (known from
  `a, b >= 0`), at `(((a % m) * (b % m)) % m, c)` it needs that remainder `>= 0` (known for
  `m > 0`), at `(a, b)` it is the lemma's own `requires`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a product identity (multiply out only) | `assert(x * y == m * (q * y) + r * y) by (nonlinear_arith) requires x == m * q + r;` | R1 |
| read "Resource limit (rlimit) exceeded" | the query is too hard, not false: split it; nonlinear_arith only multiplies out, `%` facts come from vstd lemmas | R1 |
| quotient and remainder as plain arithmetic | `lemma_fundamental_div_mod(x, d);` gives `x == d * (x / d) + x % d` | R2 |
| drop a multiple of m inside `%` | `lemma_mod_multiples_vanish(q, r, m);` gives `(m * q + r) % m == r % m` | R3 |
| remove a doubled `% m` | `lemma_mod_twice(x, m);` gives `(x % m) % m == x % m` | R4 |
| a `%` identity, the whole recipe | split (R2), one multiply-out nonlinear step (R1), drop the multiple (R3) | W1 |
| a longer identity from a proved one | call the proved lemma at the sub-terms, then R4 | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
