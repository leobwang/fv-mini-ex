# M028 · Fast modular exponentiation: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `while` and `for` loops with invariants,
loop isolation (restate `requires` in the invariant), `u64`, `spec fn`, `proof fn`, recursive spec
fns with `decreases`, a lemma call inside `proof { }`. **New here:** induction lemmas, unfolding a
spec fn a second level, `by (nonlinear_arith)`, the vstd `div_mod` lemmas (`lemma_mul_mod_noop_left`,
`lemma_mul_mod_noop_right`, `lemma_small_mod`), a halving loop, overflow bounds on products.

Notation: `x % m` is the remainder of `x` divided by `m` (for `m > 0` it lies in `0 .. m - 1`);
`a ≡ b (mod m)` means `a % m == b % m`; `b^e` is `pow(b, e)`, `b` multiplied by itself `e` times.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M028` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | the missing lemma call (R4, R7), induction hypothesis (R1), unfolding (R2) or `nonlinear_arith` assert (R3) |
| invariant not satisfied before loop | the invariant is false at the start | a lemma call before the loop that makes it true (W2) |
| invariant not satisfied at end of loop body | invariant + guard at the start of the body, then the body, do not give the invariant again | the proof steps after the update: an exact identity, then noop calls (R4) |
| possible arithmetic underflow/overflow | an exec `+ - *` may leave its type's range | a bound in the invariant and a `nonlinear_arith` assert that the product fits (R6) |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| requires not satisfied (on an `assert … by (nonlinear_arith) requires …`) | the context does not give the assert's own `requires` | a bound missing from the invariant (`r < m`, `base < m`) |
| could not prove termination (at a recursive call) | a recursive call's argument is not shown to be smaller | call the lemma at `k - 1`, not at `k` (R1) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |
| note: automatically chose triggers for this expression … low confidence | information about a `forall`, not an error; only the `verification results:: N verified, M errors` line counts | nothing |

In the trees Verus writes `old(b)` for the value of `b` at the start of the function.

---

## Part 1 · `pow_mod`

Statement: for `1 < m <= 2^32 - 1`, return `r == pow(b, e) % m`, where `pow(x, k)` multiplies `x`
by itself `k` times (`pow(x, 0) == 1`, peeling one factor per level). The intended code squares:
`r` collects the factors for the odd bits of `e`, `base` is squared every pass, and `k` halves, so
there are about `log2(e)` passes. `r` and `base` stay below `m`, so a product of two of them is below
`m * m <= (2^32 - 1)^2 < 2^64` and fits in `u64`.

### Helper lemmas by induction

**R1 · induction: a `proof fn` that calls itself on a smaller argument** changes the **context**.
The call puts the `ensures` at that argument (the induction hypothesis) into the context, and the
lemma's `decreases j` adds the goal that the argument shrank. The verifier unfolds `rep` one level by
itself, so the hypothesis is the only missing piece. A call on `j` itself fails the decreases goal.
Placeholders: `rep(a, n)` = `a + a + … + a` (`n` copies), the statement
`rep(a, i + j) == rep(a, i) + rep(a, j)` by induction on `j`.

| Experiment | Verifier |
|---|---|
| probe `r1_split(a, i, j);` | ✗ termination `r1_split(a, i, j);` |
| off R1 `r1_split(a, i, (j - 1) as nat);` | ✗ postcondition `rep(a, i + j) == rep(a, i) + rep(a, j)` |

**R2 · `assert(f(.., n + 1) == <one level of f's body>);`** changes the **context**. The verifier
unfolds a recursive spec fn **one** level, at the calls it sees. Unfolding `rep(a, n + 2)` gives
`a + rep(a, n + 1)`, and that new call is not unfolded again. Asserting its unfolding (proved by the
same one-level rule, since the assert mentions the call) adds the next level. In the exercise,
`pow(x, 2 * k)` must be unfolded twice. Placeholders: `a: int`, `n: nat`.

| Experiment | Verifier |
|---|---|
| probe `assert(rep(a, n + 2) == a + rep(a, n + 1));` | ✓ known |
| off R2 `assert(rep(a, n + 1) == a + rep(a, n));` | ✗ postcondition `rep(a, n + 2) == a + a + rep(a, n)` |

**R3 · `assert(F) by (nonlinear_arith) requires A, B;`** changes the **goal**: `F` is proved from `A`
and `B` **only**, with the algebra of products of variables (distributing, regrouping, multiplying
inequalities) that the ordinary solver does not do. Nothing else in the context is visible inside,
and a spec fn call such as `rep(a, n)` is just an unknown number there: its definition is not
visible. A fact about it (here `rep`'s one-level unfolding, which the verifier knows outside) goes
into the `requires`. Placeholders: `a b: int`, `n: nat` with `n > 0`.

| Experiment | Verifier |
|---|---|
| probe `assert(b * rep(a, n) == b * a + b * rep(a, (n - 1) as nat));` | ✗ unknown |
| probe `assert(b * rep(a, n) == b * a + b * rep(a, (n - 1) as nat)) by (nonlinear_arith);` | ✗ unknown |
| off R3 `assert(b * rep(a, n) == b * a + b * rep(a, (n - 1) as nat)) by (nonlinear_arith) requires rep(a, n) == a + rep(a, (n - 1) as nat);` | ✗ postcondition `b * rep(a, n) == b * a + b * rep(a, (n - 1) as nat)` |

The first probe fails because distributing `b` is nonlinear; the second because inside the block the
unfolding of `rep` is not known.

### Moving `% m` through a product

**R4 · `lemma_mul_mod_noop_left(x, y, m)` and `lemma_mul_mod_noop_right(x, y, m)`** (from
`vstd::arithmetic::div_mod`, both requiring `0 < m`) change the **context**. A call adds, at the
arguments given:

- left: `(x % m) * y % m == x * y % m`
- right: `x * (y % m) % m == x * y % m`

The solver does not move `%` with a variable modulus through a product by itself, so every "reduce
mod `m`, then multiply" step is one of these calls. Pick `x` and `y` so that the product in the lemma
is literally the term you have. Placeholders: `x y m: int` with `m > 0`.

| Experiment | Verifier |
|---|---|
| probe `assert(((x % m) * (y % m)) % m == (x * y) % m);` | ✗ unknown |
| off R4 `lemma_mul_mod_noop_left(x, y % m, m);` | ✗ postcondition `((x % m) * (y % m)) % m == (x * y) % m` |
| probe `assert(((x % m) * (y % m)) % m == (x * (y % m)) % m);` | ✓ known |
| off R4 `lemma_mul_mod_noop_right(x, y, m);` | ✗ postcondition `((x % m) * (y % m)) % m == (x * y) % m` |

The middle probe is what the first call gave; the second call finishes the chain.

### The halving loop

**R5 · `while k > 0 invariant J decreases k { …; k = k / 2; }`** changes the **goal list** as any
loop does (ANNOTATION_EFFECTS.md). What is particular to halving: division and remainder by a
literal are linear, so the verifier knows `k == 2 * (k / 2) + k % 2` and `k / 2 < k` (for `k > 0`)
by itself, which settles `decreases k`. The invariant has the shape "what is done, combined with what
is left, gives the answer for the starting value": in the guide the count so far plus `nbits` of what
is left; in the exercise `r` times `base^k`, mod `m`. Placeholders: `nbits(k)` = the number of binary
digits of `k`, the counter `n: u64`.

| Experiment | Verifier |
|---|---|
| off R5 `n + nbits(k as nat) == nbits(k0 as nat),` | ✗ postcondition `n == nbits(k0 as nat)` |
| probe `assert(k == 2 * (k / 2) + k % 2);` | ✓ known |

### Products that cannot overflow

**R6 · an overflow bound by `nonlinear_arith`.** An exec `w * h` adds an **overflow** goal to the
**goal list** (below `2^64` for `u64`). Bounds on each factor give it only through R3's assert:
`assert(w * h < K) by (nonlinear_arith) requires <the bounds>;`. The function's `requires` are not
visible inside, so they are repeated. The plain assert fails: the solver does not multiply
inequalities. Placeholders: `w h: u64`, each below `2^32`.

| Experiment | Verifier |
|---|---|
| probe `assert(w * h < 0x1_0000_0000 * 0x1_0000_0000);` | ✗ unknown |
| probe `assert(w * h < 0x1_0000_0000 * 0x1_0000_0000) by (nonlinear_arith);` | ✗ unknown |
| off R6 `assert(w * h < 0x1_0000_0000 * 0x1_0000_0000) by (nonlinear_arith) requires w < 0x1_0000_0000, h < 0x1_0000_0000;` | ✗ overflow `w * h` · ✘ `w * h < 18446744073709551616` |

In the exercise, write `r0`, `base0`, `m0` for the values of `r`, `base`, `m` (as `int`) at the top
of the loop body. The bound is a chain: `r0 * base0 < m0 * m0` (from `r0 < m0`, `base0 < m0`) and
`m0 * m0 <= 0xFFFF_FFFF * 0xFFFF_FFFF`, each its own `nonlinear_arith` assert.

### A value below `m` is its own remainder

**R7 · `lemma_small_mod(x, m)`** (`x m: nat`, requires `x < m` and `0 < m`) changes the **context**:
it adds `x % m == x`. The solver knows `0 <= x % m < m` by itself, but not that a value already below
`m` is its own remainder when `m` is a variable. Placeholders: `x m: nat` with `x < m`.

| Experiment | Verifier |
|---|---|
| probe `assert(x % m < m);` | ✓ known |
| probe `assert(x % m == x);` | ✗ unknown |
| off R7 `lemma_small_mod(x, m);` | ✗ postcondition `x % m == x` |

### Worked combinations

**W1 · R1 + R3:** `rep(a * c, n) == a * rep(c, n)` by induction on `n`. The hypothesis at `n - 1`
(R1) and `rep`'s one-level unfolding on both sides leave `a * c + a * rep(c, n - 1)` on one side and
`a * (c + rep(c, n - 1))` on the other. One `nonlinear_arith` assert distributes `a` (R3). The
exercise's `lemma_pow_square` has the same two kinds of step, plus R2's second unfolding.

| Experiment | Verifier |
|---|---|
| off W1 `w1_scale(a, c, (n - 1) as nat);` | ✗ postcondition `rep(a * c, n) == a * rep(c, n)` |
| off W1 `assert(a * (c + rep(c, (n - 1) as nat)) == a * c + a * rep(c, (n - 1) as nat)) by (nonlinear_arith);` | ✗ postcondition `rep(a * c, n) == a * rep(c, n)` |

**W2 · R7 + R6 + R4:** `fact(n) % m` (`fact(n) = 1 * 2 * … * n`) by a loop that keeps `r` reduced,
`r = x * r % m` with `x = i + 1`. Before the loop, `r = 1` is `fact(0) % m` because `1 < m` (R7): a
lemma call that makes the invariant true on entry. The invariant restates the bounds on `m` and
says `r == fact(i) % m`, which also gives `r < m`. In the body, `x * r < 2^64` (R6), and one noop
call (R4) gives `x * (fact(i) % m) % m == x * fact(i) % m`; `x * fact(i)` is `fact(i + 1)` by
unfolding.

| Experiment | Verifier |
|---|---|
| off W2 `proof { lemma_small_mod(1, m as nat); }` | ✗ invariant on entry `r == fact(i as nat) % (m as int)` |
| off W2 `assert(x * r < 0x1_0000_0000 * 0x1_0000_0000) by (nonlinear_arith) requires x < 0x1_0000_0000, r < 0x1_0000_0000;` | ✗ overflow `r = x * r % m;` · ✘ `x * r < 18446744073709551616` |
| off W2 `proof { lemma_mul_mod_noop_right(x as int, fact(i as nat), m as int); }` | ✗ invariant maintained `r == fact(i as nat) % (m as int)` |

The exercise's loop differs in two ways: its invariant is a congruence (`r` is not itself the reduced
answer, so `r < m` and `base < m` must be separate invariants), and the counter halves (R5).

## Traps

- **vstd's own `pow` is opaque.** The exercise defines its own `pow` in the spec region; prove facts
  about that one with your own lemmas, not vstd's power lemmas.
- **`pow` peels one factor per level, not a halving.** For a count `n: nat`, nothing relates
  `pow(x, 2 * n)` to `pow(x * x, n)` until you prove it (`lemma_pow_square`, by induction: R1, R2,
  R3).
- **The verifier unfolds a spec fn one level only** (R2). `pow(x, 2 * k)` needs a second unfolding,
  asserted at `pow(x, 2 * k - 1)`.
- **Inside `by (nonlinear_arith)` only its `requires` are known** (R3, R6): not the function's
  `requires`, not the invariant, not the definition of `pow`. Repeat what the step needs.
- **Every exec `*` has an overflow goal.** `r * base` and `base * base` fit only because both are
  `< m <= 2^32 - 1`: keep `r < m` and `base < m` in the invariant. Without them, the overflow asserts
  report "requires not satisfied" (and, without `r < m`, the `lemma_small_mod` call after the loop
  reports "precondition not satisfied").
- **`r < m` is not a consequence of the congruence invariant.** The invariant speaks about
  `(r * …) % m`, not about `r`; and at the end `r % m == r` needs `lemma_small_mod` (R7).
- **The values before the update.** After `r = …; base = …; k = k / 2;` the proof talks about the
  old `r`, `base`, `k`. Name them first with `let ghost (r0, base0, k0) = (r as int, base as int, k as nat);`
  (or make the lemma calls before the update).
- **Casts:** `k as nat` for `pow`'s exponent, `(k0 / 2) as nat` for the halved one, `m as int` for the
  modulus in spec code.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a fact for every `k` about a recursive spec fn | `proof fn l(.., k: nat) ensures … decreases k { if k > 0 { l(.., (k - 1) as nat); … } }` | R1 |
| unfold a spec fn a second level | `assert(f(.., n + 1) == <its body at n + 1>);` | R2 |
| regroup or distribute products | `assert(a * (b * c) == (a * b) * c) by (nonlinear_arith);` | R3 |
| a nonlinear step that needs facts | `assert(F) by (nonlinear_arith) requires A, B;` (only `A, B` are known inside) | R3 |
| `(x % m) * y % m == x * y % m` | `lemma_mul_mod_noop_left(x, y, m);` | R4 |
| `x * (y % m) % m == x * y % m` | `lemma_mul_mod_noop_right(x, y, m);` | R4 |
| a loop over the bits of `k` | `while k > 0 invariant … decreases k { …; k = k / 2; }` | R5 |
| invariant of a halving loop | done combined with what is left = the answer for the start value | R5 |
| a product of two `u64` values cannot overflow | `assert(x * y < K) by (nonlinear_arith) requires x < B, y < B;` with `K <= 2^64` | R6 |
| `x % m == x` for `x < m` | `lemma_small_mod(x as nat, m as nat);` | R7 |
| the invariant true on entry | a lemma call before the loop | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
