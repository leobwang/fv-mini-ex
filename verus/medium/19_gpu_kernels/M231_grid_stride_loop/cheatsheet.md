# M231 · Grid-stride loop visits its residue class: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn`, `proof fn`, `requires`/`ensures`, `while` loops with invariants
and `decreases`, `Vec` and `push`, `int`; loop isolation (M037 R3, recalled in R2); "every entry
pushed so far is right" (M037 R7); spec `/` and `%` on `int`; the vstd lemmas of M229, recalled
here as R4, R5, R7 and R8. **New here:** stepping a counter in a wider type (R1); the zero product
before a loop (R3); proving a `forall` with one lemma call per element (R6); cancelling a factor
from a strict inequality, `lemma_mul_strict_inequality_converse` (R9); proving `s.contains(v)` at
an index (R10); and the grid-stride loop: thread `g` of a grid of `stride` threads visits
`g, g + stride, g + 2 * stride, …` below `n`. Those are the indices `i < n` with
`i % stride == g` (the residue class of `g` modulo `stride`). **Banned:** `nonlinear_arith` and the
`nonlinear` attribute (`./check` reports a banned name as FAIL); use vstd lemmas for the product
and division facts the solver does not find by itself.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M231` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| possible arithmetic underflow/overflow | an exec `+` may leave its type's range (`i + stride` in a `u32`) | step in a wider type (R1) |
| decreases not satisfied at end of loop | after a pass the measure is not smaller, or is negative | a measure that stays `>= 0` past the bound (`n + stride - i`), and the facts it needs restated (R2) |
| invariant not satisfied before loop | the invariant is false, or not provable, at the start | a fact about the start values, such as the zero product (R3) |
| invariant not satisfied at end of loop body | one pass does not keep the invariant | a step in the body (R4), or a restated `requires` (R2) |
| assertion failed (on an `assert forall … by { }`) | the block does not prove the body for an arbitrary element | the lemma call inside the block (R6) |
| assertion failed (on a plain `assert`) | the fact is not known at that point | the lemma call that supplies it, above the assert |
| precondition not satisfied (on a lemma call) | the callee's `requires` are not known at the call; the ✘ line names the one missing | supply it, often by an earlier lemma call (R7, R8) |
| postcondition not satisfied on a `contains` (or an `exists`) | no index was tried, or the body fails at the one tried | assert `s[k] == v` at the right index (R10) |
| `banned for this problem: nonlinear_arith` (from `./check`) | the proof uses a banned name | replace that step by vstd lemma calls |

In the trees Verus writes every parameter as `old(x)`, also for a by-value parameter, and
`v.len()` as `spec_vec_len(v)`. A sub-term it has named internally shows up as `tmp%`.

---

## Part 1 · `grid_stride_indices`

Statement: thread `g` of a grid of `stride` threads (`0 <= g < stride`) runs
`for (i = g; i < n; i += stride)`. Return the indices it visits, in order, as `out: Vec<u32>`, and
prove: (1) each `out[k]` is below `n` and `out[k] % stride == g`; (2) `out` is strictly increasing;
(3) every `i < n` with `i % stride == g` is in `out`. Why it holds: `out` is exactly
`out[k] == k * stride + g`, and `i == out.len() * stride + g` is the next index; the loop stops
at the first one that is `>= n`.

### Stepping without overflow

**R1 · a counter kept in a `u64`** changes the **goal**: `a + w` on `u32` must stay below `2^32`,
and nothing guarantees that when `a` is close to `u32::MAX`, even if `a < lim`. That is the
classic grid-stride bug: `i += stride` wraps around and the loop never ends, or revisits small
indices. In a `u64`, `a < 2^32` and `w < 2^32` give `a + w < 2^33`. Narrow back with `a as u32`
where `a < 2^32` is known (inside the loop, from `a < lim`). Placeholders: `a w: u32`.

| Experiment | Verifier |
|---|---|
| probe `let bad: u32 = a + w;` | ✗ overflow `let bad: u32 = a + w;` · ✘ `a + w < 4294967296` |

**R2 · a `requires` fact restated in the invariant** (loop isolation) changes the **context**
inside the loop: there the function's `requires` are not known. Without `w > 0` the verifier
cannot show that `a + w` is larger than `a`, so the measure `lim + w - a` need not shrink.
Placeholders: `w lim: u32` with `w > 0`, the counter `a: u64`.

| Experiment | Verifier |
|---|---|
| off R2 `w > 0,` | ✗ termination `while a < lim as u64` |

The measure is `lim + w - a`, not `lim - a`: after the last pass `a` may be past `lim`, and a
measure must stay `>= 0` at the end of every pass.

### The invariant `a == c * w`

**R3 · `assert(0 * w == 0);`** changes the **context**. The solver reasons about a product of two
variables only partly (its nonlinear arithmetic is heuristic): here, from `v.len() == 0` it does
not get `v.len() * w == 0`. It does simplify a product with the literal `0`, and then `v.len() == 0`
makes the two products equal. A `let c = 0;` is replaced by the literal itself, so `c * w` needs
no help; a `Vec`'s length is not. Placeholders: `w: u32`, `v` a new `Vec<u64>`.

| Experiment | Verifier |
|---|---|
| probe `assert(v.len() == 0);` | ✓ known |
| off R3 `assert(0 * w == 0);` | ✗ postcondition `v.len() * w == 0` |

**R4 · `lemma_mul_is_distributive_add_other_way(x, y, z);`** (vstd::arithmetic::mul, M229 R2)
changes the **context**: afterwards `(y + z) * x == y * x + z * x` is known. When a count goes up
by one and a total by `w`, the invariant `a == c * w` needs `(c + 1) * w == c * w + w`. The common
factor `x` is the first argument. Placeholders: `c w: int`.

| Experiment | Verifier |
|---|---|
| probe `assert((c + 1) * w == c * w + w);` | ✗ unknown |
| off R4 `lemma_mul_is_distributive_add_other_way(w, c, 1);` | ✗ postcondition `(c + 1) * w == c * w + w` |

### Worked combination: a stepping loop

**W1 · R1 + R2 + R4:** count the rows of pitch `w` that start below byte `lim`. The start `a` of
the next row steps by `w` in a `u64` (R1). The invariant `a == c * w` ties it to the count; it
needs `w > 0` restated (R2) and the split product in the body (R4). `c <= a` bounds the count for
its `+ 1`, and it too needs `w > 0`.

| Experiment | Verifier |
|---|---|
| off W1 `w > 0,` | ✗ invariant maintained `c <= a,` · ✗ termination `while a < lim as u64` |
| off W1 `proof { lemma_mul_is_distributive_add_other_way(w as int, c as int, 1); }` | ✗ invariant maintained `a == c * w,` |

The exercise's loop is W1 with a `Vec` in place of the count, so its length starts at `0` without
being the literal `0` (R3), and an exact description of each pushed entry (M037 R7).

### Postcondition (1): remainders

**R5 · `lemma_fundamental_div_mod_converse(x, d, q, r);`** (vstd::arithmetic::div_mod, M229 R8)
adds its `requires` to the **goal list** (`d != 0`, `0 <= r < d`, `x == q * d + r`) and then
changes the **context**: `x / d == q` and `x % d == r`. For a variable `d` the verifier does not
compute `(q * d + r) % d` by itself. Placeholders: `q r d: int` with `d > 0`, `0 <= r < d`.

| Experiment | Verifier |
|---|---|
| probe `assert((q * d + r) % d == r);` | ✗ unknown |
| off R5 `lemma_fundamental_div_mod_converse(q * d + r, d, q, r);` | ✗ postcondition `(q * d + r) % d == r` |

**R6 · `assert forall|k: int| P(k) implies Q(k) by { … }`** changes the **context**: inside the
block `k` is arbitrary and `P(k)` is known; a lemma called there at `k` proves `Q(k)`. Afterwards
the whole `forall` is known, so it can discharge a `forall` postcondition. Write `implies`, not
`==>` (ANNOTATION_EFFECTS). Placeholders: a sequence `s` of row starts, `s[k] == row_start(k, w)`.

| Experiment | Verifier |
|---|---|
| off R6 `lemma_fundamental_div_mod_converse(s[k], w, k, 0);` | ✗ assertion `assert forall\|k: int\| 0 <= k < s.len() implies s[k] % w == 0 by {` |

### Postcondition (3): every index of the class is in `out`

**R7 · `lemma_fundamental_div_mod(x, d);`** (vstd::arithmetic::div_mod, M229 R4) changes the
**context**: afterwards `x == d * (x / d) + x % d` is known. For a variable `d` the verifier knows
only `0 <= x % d < d` by itself. Placeholders: `x d: int` with `d > 0`, `x % d == 0`.

| Experiment | Verifier |
|---|---|
| probe `assert(x == d * (x / d));` | ✗ unknown |
| off R7 `lemma_fundamental_div_mod(x, d);` | ✗ postcondition `x == d * (x / d)` |

**R8 · `lemma_mul_is_commutative(x, y);`** (vstd::arithmetic::mul, M229 R5) changes the
**context**: afterwards `x * y == y * x` is known. R7 writes the product `d * (x / d)`, the divisor
first; `row_start(r, w) = r * w` writes the count first, and the verifier does not match the two
after the R7 call. Whether the solver relates the two orders by itself depends on the context:
here it does not, even when asked directly (second probe); in another context the same kind of
assert can go through. The lemma works in every context. Placeholders: `x d: int` as in R7.

| Experiment | Verifier |
|---|---|
| probe `assert(x == row_start(x / d, d));` | ✗ unknown |
| probe `assert(d * (x / d) == (x / d) * d);` | ✗ unknown |
| off R8 `lemma_mul_is_commutative(d, x / d);` | ✗ postcondition `x == row_start(x / d, d)` |

**R9 · `lemma_mul_strict_inequality_converse(x, y, z);`** (vstd::arithmetic::mul, requires
`x * z < y * z` and `z >= 0`) adds its `requires` to the **goal list** and then changes the
**context**: afterwards `x < y` is known. It cancels a common factor on the right from a strict
inequality between products. Placeholders: `x y z: int`.

| Experiment | Verifier |
|---|---|
| probe `assert(x < y);` | ✗ unknown |
| off R9 `lemma_mul_strict_inequality_converse(x, y, z);` | ✗ postcondition `x < y` |

**R10 · `assert(s[k] == v);` for the goal `s.contains(v)`** changes the **context**.
`s.contains(v)` means `exists|k| 0 <= k < s.len() && s[k] == v`, whose trigger is `s[k]`. As for
any `exists`, the verifier never guesses `k`: it tries only indices at which `s[…]` already
appears. Asserting `s[k] == v` makes it appear at `k`. Placeholders: `s: Seq<int>` of length 8
with `s[k] == 2 * k + w`, the index `3`.

| Experiment | Verifier |
|---|---|
| probe `assert(s.contains(w + 6));` | ✗ unknown |
| off R10 `assert(s[3] == w + 6);` | ✗ postcondition `s.contains(w + 6)` |

### Worked combination: a member of the list

**W2 · R7 + R8 + R9 + R10:** a byte `x` that starts a row (`x % w == 0`) and lies below
`s.len() * w` is in a list `s` of the row starts. Its index is the row `x / w`: the identity (R7)
turned round to `row_start`'s order (R8) gives `s[x / w] == x`; cancelling `w` from
`x < s.len() * w` shows that the index is in range (R9); then the index assert proves `contains`
(R10). The cancel call's `requires` names the product as `x / w * w`, in its own factor order.
Here a plain assert of that `requires`, without the turn, fails too (the probe sits just after the
R7 call).

| Experiment | Verifier |
|---|---|
| off W2 `lemma_fundamental_div_mod(x, w);` | ✗ assertion `assert(s[x / w] == x);` · ✗ precondition `lemma_mul_strict_inequality_converse(x / w, s.len() as int, w);` |
| probe `assert(x / w * w < s.len() * w);` | ✗ unknown |
| off W2 `lemma_mul_is_commutative(w, x / w);` | ✗ precondition `lemma_mul_strict_inequality_converse(x / w, s.len() as int, w);` |
| off W2 `lemma_mul_strict_inequality_converse(x / w, s.len() as int, w);` | ✗ assertion `assert(s[x / w] == x);` · ✗ postcondition `s.contains(x)` |
| off W2 `assert(s[x / w] == x);` | ✗ postcondition `s.contains(x)` |

The exercise's (3) is W2 with two differences: the indices in its class are `q * stride + g`, not
multiples, and the upper bound comes from the loop's exit, `n <= i`, rather than from a
`requires`.

## Traps

- **`i += stride` in a `u32` overflows** ("possible arithmetic underflow/overflow" on the
  addition): nothing bounds `n`, so `i` may be close to `u32::MAX`. Step in a `u64` (R1), or
  `break` before the step when `n - i <= stride`.
- **The measure `n - i` fails** with "decreases not satisfied at end of loop": the last pass takes
  `i` past `n`. Use `n + stride - i`.
- **`requires` are not known inside the loop** (R2). Without `0 < stride` restated, the measure and
  the bound "every entry is below `i`" both fail.
- **`out.len() * stride` at the start is not known to be `0`** (R3), although `out.len() == 0`
  is: "invariant not satisfied before loop".
- **Keep the bounds linear.** From `out[k] == k * stride + g` alone the verifier does not get
  `out[k] < n` or compare two entries (it does not derive those bounds from the products). Keep `out[k] < n`, `out[k] < i` and
  "strictly increasing" as their own invariants: each is kept by one pass with only `+`.
- **The cancel call's `requires` has its own factor order.** `lemma_fundamental_div_mod` writes
  `stride * q`; `lemma_mul_strict_inequality_converse(q, …, stride)` needs `q * stride < …`.
  With nothing in between, the call reports "precondition not satisfied". Either turn the product
  (R8) or assert the `requires` as a plain `assert` above the call. Which of these the solver
  accepts without the lemma depends on the context (in the guide the plain assert fails, W2
  probe); R8 works in both.
- **A `contains` needs its index mentioned** (R10). Knowing `out[q] == j` follows from what you
  know is not enough: assert it.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| step by a `u32` amount without overflow | `let mut a: u64 = …; … a = a + w as u64;`, narrow with `a as u32` | R1 |
| a `requires` fact inside a loop | restate it in the invariant | R2 |
| `v.len() * w == 0` for a new `Vec` | `assert(0 * w == 0);` before the loop | R3 |
| `(c + 1) * w == c * w + w` | `lemma_mul_is_distributive_add_other_way(w, c, 1);` | R4 |
| a stepping loop with `a == c * w` | `invariant w > 0, a == c * w,` + R4 in the body; `decreases lim + w - a` | W1 |
| `(q * d + r) % d == r` | `lemma_fundamental_div_mod_converse(q * d + r, d, q, r);` (needs `0 <= r < d`) | R5 |
| a `forall` from one lemma call per element | `assert forall\|k: int\| P(k) implies Q(k) by { lemma(k); }` | R6 |
| `x == d * (x / d) + x % d` | `lemma_fundamental_div_mod(x, d);` | R7 |
| turn a product round | `lemma_mul_is_commutative(d, x / d);` | R8 |
| `x * z < y * z` gives `x < y` | `lemma_mul_strict_inequality_converse(x, y, z);` (needs `z >= 0`) | R9 |
| prove `s.contains(v)` | `assert(s[k] == v);` at an index `k` in range | R10 |
| a multiple of `w` below `s.len() * w` is in the list of row starts | R7, R8, R9 at `x / w`, then `assert(s[x / w] == x);` | W2 |
| thread `g`'s grid-stride indices | `g, g + stride, …` below `n`: `out[k] == k * stride + g` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
