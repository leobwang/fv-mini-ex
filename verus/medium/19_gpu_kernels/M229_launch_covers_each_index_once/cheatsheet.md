# M229 · Each element owned by exactly one thread: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `spec fn`, `proof fn` with `requires`/`ensures`, `int`; spec `/` and `%`
on `int`; `exists` (E014); `lemma_fundamental_div_mod` (E030). R4 recalls it. **New here:**
proving an `exists` by mentioning its trigger term at a witness (R3); the vstd multiplication
lemmas `lemma_mul_inequality` (R1), `lemma_mul_is_distributive_add_other_way` (R2) and
`lemma_mul_is_commutative` (R5); the vstd division lemmas for a variable divisor (R6–R8); and the
CUDA launch model this topic uses: a thread is a pair (block `b`, thread `t`), and its global
index is `b * bd + t`. **Banned:** `nonlinear_arith` and the `nonlinear` attribute. Given the
`requires`, one `nonlinear_arith` call proves each of the three lemmas, so the exercise builds
the same facts from named vstd lemmas instead (`./check` reports a banned name as FAIL).

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M229` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | the missing lemma call (R1, R2, R4–R8) or the witness term (R3) |
| postcondition not satisfied on an `exists` | no witness was tried, or the body fails at the one tried | assert the trigger term at your witness (R3), and supply the facts the body needs there |
| assertion failed (on a plain `assert`) | the fact is not known at that point | the lemma call that supplies it, placed above the assert |
| precondition not satisfied (on a lemma call) | the callee's `requires` are not known at the call | supply them; the ✔/✘ tree lists them with the arguments filled in |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` marks a part not proved | look at the `✘` part only |
| `banned for this problem: nonlinear_arith` (from `./check`) | the proof uses a banned name | replace that step by vstd lemma calls |

In the trees Verus writes every parameter as `old(x)`, also for a by-value parameter: `old(b1)` is
just `b1`.

---

## Part 1 · `lemma_gid_bound`

Statement: in a launch of `g` blocks of `bd` threads, thread `t` of block `b` (with `0 <= b < g`
and `0 <= t < bd`) has global index `gid(b, t, bd) = b * bd + t < g * bd`. So no thread of the grid
reaches past the `g * bd` slots the grid was sized for. Why it holds: `b + 1 <= g`, so
`b * bd + t < b * bd + bd = (b + 1) * bd <= g * bd`.

### Products of unknowns

**R1 · `lemma_mul_inequality(x, y, z);`** (vstd::arithmetic::mul, requires `x <= y` and `z >= 0`)
adds its `requires` to the **goal list** and then changes the **context**: afterwards
`x * z <= y * z` is known. To the verifier a product of two unknowns is an opaque number, so it
cannot compare `x * z` with `y * z` by itself. Placeholders: `x y z: int` with `x <= y`, `z >= 0`.

| Experiment | Verifier |
|---|---|
| probe `assert(x * z <= y * z);` | ✗ unknown |
| off R1 `lemma_mul_inequality(x, y, z);` | ✗ postcondition `x * z <= y * z` |

**R2 · `lemma_mul_is_distributive_add_other_way(x, y, z);`** (vstd::arithmetic::mul) changes the
**context**: afterwards `(y + z) * x == y * x + z * x` is known. The sum stands on the left of the
product, and `x`, the factor on the right, is the first argument. `(p + 1) * s` is one opaque
product; the lemma at `(s, p, 1)` splits it into `p * s + 1 * s`, and `1 * s == s` the verifier
does know. Placeholders: `p s: int`.

| Experiment | Verifier |
|---|---|
| probe `assert((p + 1) * s == p * s + s);` | ✗ unknown |
| off R2 `lemma_mul_is_distributive_add_other_way(s, p, 1);` | ✗ postcondition `(p + 1) * s == p * s + s` |

### Worked combination

**W1 · R1 + R2:** page `p` ends no later than a later page `q` starts:
`page_start(p, s) + s <= page_start(q, s)` for `p < q`, `s >= 0`. One page more still fits below
page `q`: `(p + 1) * s <= q * s` (R1 at `p + 1 <= q`), and `(p + 1) * s` is `p * s + s` (R2).

| Experiment | Verifier |
|---|---|
| off W1 `lemma_mul_inequality(p + 1, q, s);` | ✗ postcondition `page_start(p, s) + s <= page_start(q, s)` |
| off W1 `lemma_mul_is_distributive_add_other_way(s, p, 1);` | ✗ postcondition `page_start(p, s) + s <= page_start(q, s)` |

The exercise is W1 with `b`, `g`, `bd` for `p`, `q`, `s`, plus `t < bd`, which is linear.

## Part 2 · `lemma_covered`

Statement: launching `cdiv(n, bd) = (n + bd - 1) / bd` blocks (`n / bd` rounded up, the host's
`blocksPerGrid`) gives every element `i` in `[0, n)` an owner: some thread `t` of some launched
block `b` with `gid(b, t, bd) == i`. The owner is block `i / bd`, thread `i % bd`.

### Proving an exists

**R3 · `assert(f(w) == …);` for `ensures exists|k| … #[trigger] f(k) …`** changes the **context**.
The verifier never guesses a witness: it tries an `exists` only at the values where its trigger
term `f(…)` already appears. Asserting something about `f(w)` makes the term appear at `w`; if the
body then holds at `w`, the `exists` is proved. In the exercise the trigger is `gid(b, t, bd)`, so
the step mentions `gid` at the owner. Placeholders: `page_start(p, s) = p * s`, the witness `3`.

| Experiment | Verifier |
|---|---|
| probe `assert(exists\|p: int\| 0 <= p && page_start(p, s) == 3 * s);` | ✗ unknown |
| off R3 `assert(page_start(3, s) == 3 * s);` | ✗ postcondition `exists\|p: int\| 0 <= p && #[trigger] page_start(p, s) == 3 * s,` |

### The owner's gid

**R4 · `lemma_fundamental_div_mod(a, d);`** (vstd::arithmetic::div_mod, requires `d != 0`) changes
the **context**: afterwards `a == d * (a / d) + a % d` is known. For a divisor that is a variable
the verifier knows only bounds by itself (`0 <= a % d < d`, and `0 <= a / d` for `a >= 0`), not this
link between `/` and `%`. Placeholders: `a d: int` with `d > 0`.

| Experiment | Verifier |
|---|---|
| probe `assert(0 <= a % d < d);` | ✓ known |
| probe `assert(d * (a / d) <= a);` | ✗ unknown |
| off R4 `lemma_fundamental_div_mod(a, d);` | ✗ postcondition `d * (a / d) <= a` |

**R5 · `lemma_mul_is_commutative(x, y);`** (vstd::arithmetic::mul) changes the **context**:
afterwards `x * y == y * x` is known. R4 gives the product as `d * (a / d)`, while `gid` writes
`b * bd`, the block index first. Whether the verifier reorders such a product by itself is not
reliable: after the R4 call it does not (first probe). Placeholders: `a d: int` with `d > 0`, the
goal `(a / d) * d + a % d == a`.

| Experiment | Verifier |
|---|---|
| probe `assert(d * (a / d) == (a / d) * d);` | ✗ unknown |
| probe `assert((a / d) * d + a % d == a);` | ✗ unknown |
| off R5 `lemma_mul_is_commutative(d, a / d);` | ✗ postcondition `(a / d) * d + a % d == a` |

### The owner's block is launched

**R6 · `lemma_div_plus_one(x, d);`** (vstd::arithmetic::div_mod, requires `0 < d`) changes the
**context**: afterwards `1 + x / d == (d + x) / d` is known. One more `d` is one more in the
quotient. Placeholders: `x d: int` with `d > 0`.

| Experiment | Verifier |
|---|---|
| probe `assert(x / d < (d + x) / d);` | ✗ unknown |
| off R6 `lemma_div_plus_one(x, d);` | ✗ postcondition `x / d < (d + x) / d` |

**R7 · `lemma_div_is_ordered(x, y, d);`** (vstd::arithmetic::div_mod, requires `x <= y` and
`0 < d`) changes the **context**: afterwards `x / d <= y / d` is known. Dividing by the same
positive `d` keeps `<=`. Placeholders: `x y d: int` with `x <= y`, `d > 0`.

| Experiment | Verifier |
|---|---|
| probe `assert(x / d <= y / d);` | ✗ unknown |
| off R7 `lemma_div_is_ordered(x, y, d);` | ✗ postcondition `x / d <= y / d` |

### Worked combinations

**W2 · R4 + R5 + R3:** every byte `a >= 0` lies in some page of `s` bytes. The witness is page
`a / s`: the division identity (R4), turned round to the order `page_start` writes (R5), then the
trigger term at the witness (R3). The bound `a < page_start(a / s, s) + s` needs no step: it
follows from R4's identity and `a % s < s`.

| Experiment | Verifier |
|---|---|
| off W2 `lemma_fundamental_div_mod(a, s);` | ✗ assertion `assert(page_start(a / s, s) <= a);` · ✗ postcondition `exists\|p: int\| 0 <= p && #[trigger] page_start(p, s) <= a < page_start(p, s) + s,` |
| off W2 `lemma_mul_is_commutative(s, a / s);` | ✗ assertion `assert(page_start(a / s, s) <= a);` · ✗ postcondition `exists\|p: int\| 0 <= p && #[trigger] page_start(p, s) <= a < page_start(p, s) + s,` |
| off W2 `assert(page_start(a / s, s) <= a);` | ✗ postcondition `exists\|p: int\| 0 <= p && #[trigger] page_start(p, s) <= a < page_start(p, s) + s,` |

**W3 · R6 + R7:** an address at least one page further on lies in a later page:
`x + d <= y` gives `x / d < y / d`. One page more is one quotient more (R6), and the rest of the
distance cannot lower the quotient (R7, at `d + x <= y`).

| Experiment | Verifier |
|---|---|
| off W3 `lemma_div_plus_one(x, d);` | ✗ postcondition `x / d < y / d` |
| off W3 `lemma_div_is_ordered(d + x, y, d);` | ✗ postcondition `x / d < y / d` |

The exercise is W2 with a second index (`t = i % bd`) plus W3 for the bound on the block:
`i < n` gives `i + bd <= n + bd - 1`, so `i / bd < (n + bd - 1) / bd`.

## Part 3 · `lemma_unique`

Statement: two threads `(b1, t1)` and `(b2, t2)`, with thread indices in `[0, bd)`, that have the
same global index are the same thread. So no two threads share an element. (That the threads may
then run in any order with the same result needs one more fact: each thread writes only its own
element `gid(b, t, bd)`. A launch that writes through a write counter proves that separately, as
M230 does.) Why it holds: both pairs split the same number `x = gid(b1, t1, bd)` into a quotient
and a remainder in `[0, bd)`, and that split is unique.

### A unique split

**R8 · `lemma_fundamental_div_mod_converse(x, d, q, r);`** (vstd::arithmetic::div_mod) adds its
`requires` to the **goal list** (`d != 0`, `0 <= r < d`, `x == q * d + r`, each a goal at the
call), then changes the **context**: `q == x / d` and `r == x % d`. Its `requires` writes `q * d`,
the order `gid` uses. Two calls at the same `x` give `q1 == x / d == q2` and `r1 == x % d == r2`.
Placeholders: `q r d: int` with `d > 0` and `0 <= r < d`.

| Experiment | Verifier |
|---|---|
| probe `assert((q * d + r) / d == q);` | ✗ unknown |
| off R8 `lemma_fundamental_div_mod_converse(q * d + r, d, q, r);` | ✗ postcondition `(q * d + r) / d == q` |

## Traps

- **`nonlinear_arith` is banned here.** It would close each lemma in one line, which is why the
  card bans it: `./check` reports FAIL with `banned for this problem: nonlinear_arith`. Every
  product and division fact comes from a named vstd lemma (R1, R2, R4–R8).
- **An `exists` needs its trigger term at the witness** (R3). Facts that make `i / bd` and
  `i % bd` a valid owner are not enough: until `gid(i / bd, i % bd, bd)` appears, the verifier
  tries no witness, and the error is "postcondition not satisfied" on the `exists`.
- **Argument order in the vstd product lemmas.** `lemma_mul_inequality(x, y, z)` compares
  `x * z` with `y * z`, the common factor on the right, as in `gid`'s `b * bd`.
  `lemma_mul_is_distributive_add_other_way(x, y, z)` is about `(y + z) * x`: the common factor
  comes first (R2). `lemma_mul_is_distributive_add` is the other shape, `x * (y + z)`.
- **`d * q` and `q * d` may not be matched** (R5): after the R4 call they are not. `lemma_fundamental_div_mod`
  writes `bd * (i / bd)`, and `gid` writes `b * bd`: call `lemma_mul_is_commutative(bd, i / bd)`.
- **Division by a variable `bd` is not automatic.** By a literal (`i / 128`) the verifier knows
  `i == 128 * (i / 128) + i % 128` by itself; by `bd` each fact is a vstd lemma (R4, R6, R7, R8).
- **The bound on the block is `i / bd < cdiv(n, bd)`, strictly.** `i < n` means
  `i + bd <= n + bd - 1`, which is the `x + d <= y` of W3.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| `x <= y` gives `x * z <= y * z` | `lemma_mul_inequality(x, y, z);` (needs `x <= y`, `z >= 0`) | R1 |
| split `(y + z) * x` | `lemma_mul_is_distributive_add_other_way(x, y, z);` gives `y * x + z * x` | R2 |
| `p < q` gives `p * s + s <= q * s` | `lemma_mul_inequality(p + 1, q, s); lemma_mul_is_distributive_add_other_way(s, p, 1);` | W1 |
| prove `exists\|k\| … #[trigger] f(k) …` | `assert(f(w) == …);` at a witness `w` | R3 |
| `x == d * (x / d) + x % d` for a variable `d` | `lemma_fundamental_div_mod(x, d);` | R4 |
| turn a product round | `lemma_mul_is_commutative(d, x / d);` | R5 |
| one more `d`, one more in the quotient | `lemma_div_plus_one(x, d);` gives `1 + x / d == (d + x) / d` | R6 |
| dividing keeps `<=` | `lemma_div_is_ordered(x, y, d);` (needs `x <= y`, `0 < d`) | R7 |
| `x + d <= y` gives `x / d < y / d` | `lemma_div_plus_one(x, d); lemma_div_is_ordered(d + x, y, d);` | W3 |
| prove `x / d == q` and `x % d == r` | `lemma_fundamental_div_mod_converse(x, d, q, r);` (needs `x == q * d + r`, `0 <= r < d`) | R8 |
| thread `t` of block `b` | `gid(b, t, bd) = b * bd + t`; blocks launched `cdiv(n, bd) = (n + bd - 1) / bd` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
