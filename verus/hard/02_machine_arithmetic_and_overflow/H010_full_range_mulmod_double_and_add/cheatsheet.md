# H010 · Modular multiplication for any 64-bit modulus without wider types: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `u32`/`u64`, `as int`, `as nat`,
`while` loops with `invariant` and `decreases`, `spec fn`, `proof fn`, a lemma call in a
`proof { }` block; spec `/` and `%` on `int` (for `d > 0`: `0 <= x % d < d`); M019
(`assert … by (nonlinear_arith) requires …`); M021 (compare against a difference so that nothing
overflows). R1 and R6 recall those two. **New here:** naming a remainder with
`lemma_fundamental_div_mod_converse` (R2) and `lemma_small_mod` (R3); the mod no-op lemmas
`lemma_add_mod_noop` (R4) and `lemma_mul_mod_noop_left` (R5); splitting a product along a
division by a literal, one case at a time (R6); a loop on a halving counter whose invariant is a
congruence (W3).

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree. For a postcondition, the clause to fix is the one under `failed this postcondition`, not every `✘` |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed; for a postcondition, again the clause under `failed this postcondition` |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H010` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the return does not imply that clause | fix that clause, not every `✘` in the tree: usually a missing lemma that names a remainder (R2, R3) or reduces a term mod `m` (R4, R5) |
| possible arithmetic underflow/overflow | an exec `+ - *` may leave `u64` (or `u32`) | test against a difference instead of computing a sum (R1); double with `add_mod`, never `x + x` |
| assertion failed | the fact is not known at that point | the step that supplies it: a lemma call (R2–R5) or a `nonlinear_arith` step (R6) |
| assertion failed (on a `by (nonlinear_arith)` assert) | the listed `requires` do not imply the assertion: the block sees nothing else | add the missing fact to its `requires`, such as the division equation `k == 2 * (k / 2) + 1` (R6) |
| precondition not satisfied (on a lemma call or an `add_mod` call) | the callee's `requires` is not known at these arguments | for `lemma_fundamental_div_mod_converse`, the remainder must be in `[0, d)` (R2's second probe); for `add_mod`, keep `r < m` and `x < m` as loop invariants |
| invariant not satisfied before loop | the invariant is not known at loop entry | the lemma call that establishes it before the loop (W3's first step; `lemma_absorb` in the exercise) |
| invariant not satisfied at end of loop body | invariant + guard, then one pass, do not give the invariant again | the facts that carry it over one pass: the split (R6) and the mod no-op lemmas (R4, R5) |
| error[E0308]: mismatched types, expected `int`, found `u64` | an `int` expression meets a `u64` with `%` (or `==`) in spec code | write `% (m as int)` after an `int` such as `r + x * k` |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is a part not proved | for a postcondition, start from the clause under `failed this postcondition` |

How the tree prints things. Verus writes the function's parameters as `old(x)`, `old(m)`.
Decimal literals are powers of two: `4294967296` is 2^32 and `18446744073709551616` is 2^64, so
an overflow tree such as `x + x < 18446744073709551616` is the range test that failed. `0 <= t - y`
is the test of an **underflow**: `✗ overflow` in this file is short for Verus's "possible
arithmetic underflow/overflow", which covers both directions. `2 * old(x) * (old(k) / 2)` means
`(2 * x) * (k / 2)`: `*` and `/` bind equally tight, from the left. In a precondition tree,
`let tmp%% = …` names an argument already computed, and `tmp%% < tmp%%` is the lemma's
`r < d` with both sides in temporaries (`0 <= r < d` is a chained comparison, split in two).

---

## Part 1 · `add_mod`

Statement: for `x, y < m`, return `(x + y) % m` (as an `int`, so the spec has no overflow). `m` may
be up to `u64::MAX`, so `x + y` itself can be as large as `2^65 - 4`: the code may not compute it
unless it is known to be below `m`.

### Testing a sum without computing it

**R1 · test `x >= t - y`, not `x + y >= t`** changes the **goal list**. Exec `x + y` adds the
overflow goal `x + y < 2^32` (for `u32`), false for large `x` and `y`. `t - y` adds only the
underflow goal `y <= t`, which `y <= t` (in the exercise, `y < m`) gives. Both tests mean the
same. Placeholders: `x y t: u32` with `requires y <= t`; result `x + y >= t`.

| Experiment | Verifier |
|---|---|
| off R1 `y <= t,` | ✗ overflow `x >= t - y` · ✘ `0 <= t - y` |
| probe `let bad: bool = x + y >= t;` | ✗ overflow `let bad: bool = x + y >= t;` · ✘ `x + y < 4294967296` |

The off-R1 row is an underflow: `t - y` below 0, the tree's `0 <= t - y`.

### Naming the remainder when the quotient is known

**R2 · `lemma_fundamental_div_mod_converse(n as int, d as int, q, s as int);`** (vstd, `use
vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse;`; requires `d != 0`,
`0 <= s < d`, `n == q * d + s`) changes the **context**: afterwards `s == n % d` and
`q == n / d` are known. Use it when you know how many copies of `d` the value holds (here 2; in
the exercise's wrap branch 1) and what is left over. The arguments are `int`s, and the call
goes in a `proof { }` block. Placeholders: `n d: u32`, `0 < d`, `2 * d <= n < 3 * d`,
`s = n - d - d`.

| Experiment | Verifier |
|---|---|
| probe `assert(s == n % d);` | ✗ unknown |
| probe `proof { lemma_fundamental_div_mod_converse(n as int, d as int, 1, (n - d) as int); }` | ✗ precondition `lemma_fundamental_div_mod_converse(n as int, d as int, 1, (n - d) as int);` · ✘ `tmp%% < tmp%%` |
| off R2 `lemma_fundamental_div_mod_converse(n as int, d as int, 2, s as int);` | ✗ postcondition `s == n % d` |
| probe `assert(n / d == 2);` | ✓ known |

The first probe sits before the call, the last one after it. The second probe gives a wrong
quotient: `n - d` is not below `d`, so the lemma's `0 <= r < d` fails (`tmp%% < tmp%%` in the tree).

### A value already below the modulus

**R3 · `lemma_small_mod(s as nat, d as nat);`** (vstd, `use
vstd::arithmetic::div_mod::lemma_small_mod;`; requires `s < d`, `0 < d`) changes the **context**:
afterwards `s % d == s` is known. With a variable `d`, Verus knows by itself only that `s % d` is
in `[0, d)`, not that a value already below `d` is its own remainder. The parameters are `nat`,
so cast with `as nat`. Placeholders: `s d: u32`, `s < d`.

| Experiment | Verifier |
|---|---|
| probe `assert(s % d < d);` | ✓ known |
| probe `assert(s % d == s);` | ✗ unknown |
| probe `assert(0int % (d as int) == 0);` | ✓ known |
| off R3 `lemma_small_mod(s as nat, d as nat);` | ✗ postcondition `r == s % d` |

Two remainders Verus does know by itself: `d % d == 0`, and `0 % d == 0` (third probe), so entering
`mul_mod`'s loop with `r = 0` needs no R3. The exercise needs R3 in four places: `add_mod`'s other
branch (`x + y < m`), `lemma_absorb` (`(r % m) % m == r % m`: `r % m` is below `m`), and twice in
`mul_mod` (`r % m == r` for `r < m`).

### Worked combination

**W1 · R1 + R2 + R3:** subtraction mod `t`, `(x - y) % t` for `x, y < t` (no addition mod `t`).
When `x >= y` the difference is already reduced (R3). Otherwise the answer is `x - y + t`,
computed as `x + (t - y)` so that no step leaves `u32` (R1's idea; `x + t - y` overflows on
`x + t`), and it is the remainder for the quotient `-1` (R2).

| Experiment | Verifier |
|---|---|
| off W1 `lemma_small_mod((x - y) as nat, t as nat);` | ✗ postcondition `r == (x - y) % (t as int)` |
| probe `let bad: u32 = x + t - y;` | ✗ overflow `let bad: u32 = x + t - y;` · ✘ `x + t < 4294967296` |
| off W1 `lemma_fundamental_div_mod_converse(x - y, t as int, -1, r as int);` | ✗ postcondition `r == (x - y) % (t as int)` |

`add_mod` is the same shape for a sum: the wrap test is R1's, the wrap value is `x - (m - y)`
with quotient `1`, and the other branch is R3.

## Part 2 · `mul_mod` (with the milestones `lemma_halve` and `lemma_absorb`)

Statement: for `m > 0` and any `a, b`, return `(a * b) % m`. Double-and-add keeps `r` (the result
so far), `x` (`a` times a power of 2, mod `m`) and `k` (the bits of `b` not yet used). One pass:
if `k` is odd, `r` becomes `(r + x) % m`; then `x` becomes `(2 * x) % m` and `k` becomes `k / 2`.
The quantity `r + x * k`, taken mod `m`, never changes; at the start it is `a * b` and at
`k == 0` it is `r`.

### Reducing terms mod m inside a sum

**R4 · `lemma_add_mod_noop(t, u, p);`** (vstd, `use vstd::arithmetic::div_mod::lemma_add_mod_noop;`;
requires `p > 0`) changes the **context**: afterwards `((t % p) + (u % p)) % p == (t + u) % p`
is known. A sum taken mod `p` depends only on its terms mod `p`. Placeholders: `t t2 u p: int`,
`p > 0`, `t % p == t2 % p` (two clocks that agree mod `p`, both moved on by `u`).

| Experiment | Verifier |
|---|---|
| probe `assert((t + u) % p == (t2 + u) % p);` | ✗ unknown |
| off R4 `lemma_add_mod_noop(t, u, p);` | ✗ postcondition `(t + u) % p == (t2 + u) % p` |
| off R4 `lemma_add_mod_noop(t2, u, p);` | ✗ postcondition `(t + u) % p == (t2 + u) % p` |

The lemma always speaks about both terms reduced. To use it where only one side is reduced, call
it twice, once on the reduced sum and once on the plain one, and compare.

### Reducing a factor mod m inside a product

**R5 · `lemma_mul_mod_noop_left(t, u, p);`** (vstd, `use
vstd::arithmetic::div_mod::lemma_mul_mod_noop_left;`; requires `p > 0`) changes the **context**:
afterwards `(t % p) * u % p == t * u % p` is known. The left factor of a product taken mod `p`
may be reduced first. Placeholders: `t t2 u p: int`, `p > 0`, `t % p == t2 % p` (both scaled by
`u`).

| Experiment | Verifier |
|---|---|
| probe `assert((t * u) % p == (t2 * u) % p);` | ✗ unknown |
| off R5 `lemma_mul_mod_noop_left(t, u, p);` | ✗ postcondition `(t * u) % p == (t2 * u) % p` |
| off R5 `lemma_mul_mod_noop_left(t2, u, p);` | ✗ postcondition `(t * u) % p == (t2 * u) % p` |

In the exercise R5 is what lets `x` be `a % m` instead of `a` at the start, and `(2 * x) % m`
instead of `2 * x` after each pass.

### Splitting a product along a division

**R6 · `assert(F) by (nonlinear_arith) requires j == 3 * (j / 3) + 2;`** changes the **goal**:
`F` is proved from the listed equation alone, with reasoning about products. For the literal `3`
Verus knows `j == 3 * (j / 3) + j % 3` by itself (first probe), but not how a product `y * j`
splits along it (second probe). The block sees nothing else, not even the function's
`requires`, so with an empty `requires` it fails too (third probe). Give it the equation of the
case at hand, with the remainder as a number. Placeholders: `y j: int`, `j % 3 == 2`.

| Experiment | Verifier |
|---|---|
| probe `assert(j == 3 * (j / 3) + 2);` | ✓ known |
| probe `assert(y * j == (3 * y) * (j / 3) + 2 * y);` | ✗ unknown |
| probe `assert(y * j == (3 * y) * (j / 3) + 2 * y) by (nonlinear_arith);` | ✗ unknown |
| off R6 `assert(y * j == (3 * y) * (j / 3) + 2 * y) by (nonlinear_arith) requires j == 3 * (j / 3) + 2;` | ✗ postcondition `y * j == (3 * y) * (j / 3) + 2 * y` |

`lemma_halve` is this for 2: one step in the branch `k % 2 == 1` (equation `k == 2 * (k / 2) + 1`)
and one in the other branch (`k == 2 * (k / 2)`). Its `ensures` says `+ x` and `+ 0` per case
rather than `+ x * (k % 2)` (see Traps).

### Worked combinations

**W2 · R5 + R4:** a sum of two products mod `p`, with the left factor of each reduced first.
R5 reduces each product; R4 (twice) compares the two sums term by term. `lemma_absorb` has one
product and one plain term, and that plain term `r % m` is already reduced (R3).

| Experiment | Verifier |
|---|---|
| off W2 `lemma_mul_mod_noop_left(t, u, p);` | ✗ postcondition `((t % p) * u + (v % p) * w) % p == (t * u + v * w) % p` |
| off W2 `lemma_mul_mod_noop_left(v, w, p);` | ✗ postcondition `((t % p) * u + (v % p) * w) % p == (t * u + v * w) % p` |
| off W2 `lemma_add_mod_noop((t % p) * u, (v % p) * w, p);` | ✗ postcondition `((t % p) * u + (v % p) * w) % p == (t * u + v * w) % p` |
| off W2 `lemma_add_mod_noop(t * u, v * w, p);` | ✗ postcondition `((t % p) * u + (v % p) * w) % p == (t * u + v * w) % p` |

**W3 · R6 + a loop on a halving counter:** Russian peasant multiplication with no modulus, on
`u16` inputs with `u64` registers. The invariant `r + x * k == x0 * k0` is kept by one pass
because of R6's split for 2, one step per branch of `k % 2`. Two more nonlinear facts keep the
additions in range: `x0 * k0 <= 0xFFFE_0001` (that is `(2^16 - 1)^2`) before the loop, and
`x <= x * k` for `k >= 1` inside it, so `r + x` and `x + x` are at most `2 * x0 * k0`. `decreases k`
with `k = k / 2` needs no step: `/` by a literal is known.

| Experiment | Verifier |
|---|---|
| off W3 `assert(x0 * k0 <= 0xFFFE_0001) by (nonlinear_arith) requires x0 <= 0xFFFF, k0 <= 0xFFFF;` | ✗ invariant on entry `x0 * k0 <= 0xFFFE_0001` |
| off W3 `assert(x <= x * k) by (nonlinear_arith) requires k >= 1;` | ✗ overflow `x = x + x;` · ✘ `x + x < 18446744073709551616` |
| off W3 `assert(x * k == (2 * x) * (k / 2) + x) by (nonlinear_arith) requires k == 2 * (k / 2) + 1;` | ✗ invariant maintained `r + x * k == x0 * k0` |
| off W3 `assert(x * k == (2 * x) * (k / 2)) by (nonlinear_arith) requires k == 2 * (k / 2);` | ✗ invariant maintained `r + x * k == x0 * k0` |

In the exercise the registers cannot be wider than the modulus, so the bound facts are replaced
by `r < m` and `x < m` (invariants), every addition goes through `add_mod`, and the invariant is
taken mod `m`. Carrying it over one pass is `lemma_halve` then `lemma_absorb`, in each branch of
`k % 2`.

## Traps

- **`x + y >= m` overflows** when `m > 2^63`: "possible arithmetic underflow/overflow" on
  `x + y`. So do `(x + y) % m` and the wrap value `x + y - m`. Test `x >= m - y` and return
  `x - (m - y)` (R1).
- **Doubling is an addition too.** `x = (x + x) % m` overflows on `x + x` for the same reason;
  write `x = add_mod(x, x, m)`.
- **`% m` after an `int` is a type error.** In an invariant, `(r + x * k) % m` gives
  error[E0308] "mismatched types" (expected `int`, found `u64`), because `r + x * k` is an `int`
  in spec code. Write `% (m as int)`, as the frozen `ensures` do.
- **`x * (k % 2)` does not simplify to `x`.** With the halving fact stated as
  `x * k == (2 * x) * (k / 2) + x * (k % 2)`, the loop does not verify: inside `if k % 2 == 1`,
  `assert(x * (k % 2) == x)` fails for the `u64` locals of `mul_mod`. So `lemma_halve` states the
  two cases separately, with `+ x` and with nothing.
- **A remainder below the modulus is not known by itself** for a variable modulus: not
  `s % m == s` for `s < m`, nor `(r % m) % m == r % m`. Name it with R2 or R3. The exceptions are
  `0 % m == 0` (R3's third probe) and `m % m == 0`, which are known.
- **The function's `requires` are not known inside the loop.** `m > 0` must come from an
  invariant. In `mul_mod` it already does: `x < m` with `x: u64` gives it, so it needs no
  invariant of its own (adding one does no harm).
- **`lemma_small_mod` takes `nat`.** Call it as `lemma_small_mod(r as nat, m as nat)`.
- **`nonlinear_arith` sees only its `requires`.** Inside a branch of `k % 2` the block does not
  know which branch it is in: give it `k == 2 * (k / 2) + 1` or `k == 2 * (k / 2)` (R6).
- **`u128` and `i128` are banned**, and so is the `nonlinear` attribute. With a 128-bit
  intermediate the whole problem is one widening multiply. The ban covers every spelling that
  reaches a 128-bit value: `as u128`, a suffixed literal such as `0u128`, and a cast `as _` or
  `.into()` whose target is inferred from one.
- **A loop that runs `b` times verifies too.** Adding `a` to `r` once per unit of `b`, with the
  invariant `r == (a * i) % m`, meets the `ensures`: a spec says nothing about running time. It
  takes up to 2^64 passes, so it is not accepted. The loop must halve `k` each pass (W3).

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| test `x + y >= m` without overflow (`y < m`) | `x >= m - y` | R1 |
| `s == n % d` when `n == q * d + s`, `0 <= s < d` | `proof { lemma_fundamental_div_mod_converse(n as int, d as int, q, s as int); }` | R2 |
| `s % d == s` for `s < d` | `proof { lemma_small_mod(s as nat, d as nat); }` | R3 |
| reduce the terms of a sum mod `p` | `lemma_add_mod_noop(t, u, p);` gives `((t % p) + (u % p)) % p == (t + u) % p` | R4 |
| reduce the left factor of a product mod `p` | `lemma_mul_mod_noop_left(t, u, p);` gives `(t % p) * u % p == t * u % p` | R5 |
| split `x * k` along `k / 2` | per branch: `assert(x * k == (2 * x) * (k / 2) + x) by (nonlinear_arith) requires k == 2 * (k / 2) + 1;` | R6 |
| `(x - y) mod t` without overflow | `if x >= y { x - y } else { x + (t - y) }` | W1 |
| a loop on a halving counter | `while k > 0 invariant … decreases k, { …; k = k / 2; }` | W3 |
| spec `%` by a `u64` after an `int` | `% (m as int)` | Traps |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
