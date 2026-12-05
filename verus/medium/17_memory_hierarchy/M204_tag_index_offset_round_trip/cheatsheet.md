# M204 · Tag, index, offset round trip: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` and `proof fn` with `requires`/`ensures`, `assert`, `proof { }`
blocks inside exec code, `u64` and the spec types `nat`/`int`, `x as nat`, tuples (`r.0`). E051
(*Shift is division*) met `lemma_u64_shr_is_div` and `pow2`. **New here:** the vstd::bits lemmas
for `<<` and `&` (`lemma_u64_shl_is_mul`, `lemma_u64_pow2_no_overflow`,
`lemma_u64_low_bits_mask_is_mod`, the spec fn `low_bits_mask`), the power2 lemmas
`lemma_pow2_pos` and `lemma_pow2_adds`, the div_mod lemmas `lemma_fundamental_div_mod`,
`lemma_breakdown` and `lemma_fundamental_div_mod_converse`, and `by (nonlinear_arith)`.

Symbols: `pow2(n)` is `2^n` on `nat` (vstd::arithmetic::power2). `low_bits_mask(n)` is `2^n - 1`,
the number whose low `n` bits are 1 (vstd::bits, spec only). `x / d` and `x % d` on `nat` are the
quotient and remainder of `x` by `d`. In the exercise `ob` is the number of offset bits (a line
holds `2^ob` bytes) and `ib` the number of index bits (the cache has `2^ib` sets).

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M204` checks that.
To try a step of the exercise, copy `problem.rs`, edit the copy and run `tools/check-file <copy>`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not give that clause: often a `>>`, `<<` or `&` with no lemma call, or a division fact not stated | the lemma call for that operation (R1–R3), a div_mod lemma (R5, R8), a product swap (R6) |
| precondition not satisfied, at a lemma call | the lemma's `requires` is not known there: `pow2(n)` fits (R2), a positive divisor (R4), `x == q * d + r` with `r < d` (R8) | call the lemma that supplies it first (R2, R4), or prove the fact with `nonlinear_arith` (R7) |
| requires not satisfied, at a `by (nonlinear_arith)` assert | one of the assert's own `requires` is not known at that point | supply it first; the assert sees nothing else |
| possible arithmetic underflow/overflow on `(1u64 << n) - 1` | `1u64 << n` is not known to be at least 1 | R2's two lemma calls, in order |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| assert_nonlinear_by: Resource limit (rlimit) exceeded | a `by (nonlinear_arith)` assert asks too much at once (a whole round trip) | split it into the small facts of R7 and let the div_mod lemmas do the rest |
| error[E0308]: mismatched types, expected `u64`, found `int` | a computed shift `ob + ib` passed to a vstd::bits lemma: in proof code the sum is an `int` | pass `(ob + ib) as u64` (R1) |

In the trees Verus writes `x as nat` as `clip(nat, x)` and a parameter `a` as `old(a)`; `tmp%` is
an argument it computed first (the `pow2(..)` of a lemma call, for example).

---

## Part 1 · `mask` and `split`

Statement: the exec code is given and frozen. `mask(n)` returns `(1u64 << n) - 1` and must meet
`ensures m == low_bits_mask(n as nat)`. `split(a, ob, ib)` (with `ob + ib < 64`) computes
`off = a & mask(ob)`, `line = a >> ob`, `idx = line & mask(ib)`, `tag = a >> (ob + ib)` and must
meet `tag == a / 2^(ob+ib)`, `idx == (a / 2^ob) % 2^ib` and `off == a % 2^ob`. You write only the
inside of each `proof { }` block: ghost code, which cannot change what the exec code computes. So
the shifts and masks stay, and every one of them needs its lemma.

### Shifts and masks

**R1 · `lemma_u64_shr_is_div(x, s);`** changes the **context**: afterwards
`x >> s == x as nat / pow2(s as nat)` is known. Its `requires s < 64` is a **goal** at the call.
By itself the verifier knows nothing about what `>>` computes. The shift `s` has type `u64`: a
computed shift such as `j + k` is an `int` in proof code, so the call takes `(j + k) as u64`.
Placeholders: `x, j, k: u64` with `j + k < 64`.

| Experiment | Verifier |
|---|---|
| off R1 `lemma_u64_shr_is_div(x, (j + k) as u64);` | ✗ postcondition `r == x as nat / pow2((j + k) as nat),` |

**R2 · `lemma_u64_pow2_no_overflow(n as nat);` then `lemma_u64_shl_is_mul(1u64, n);`** make
`1u64 << n` equal to `pow2(n)`. Both change the **context**: the first gives
`0 < pow2(n) < u64::MAX`, the second `x << s == x * pow2(s)`. The second has
`requires x * pow2(s) <= u64::MAX`, a **goal** at the call, which the first supplies for `x = 1`:
so call them in this order. A mask `low_bits_mask(n)` is then `(1u64 << n) - 1`, and the `- 1`
cannot underflow because `pow2(n) >= 1`. Exec code cannot call `low_bits_mask` itself: it is a
spec fn, so a mask helper computes it and states it in its `ensures`. Placeholders: `n: u64` with
`n < 64`.

| Experiment | Verifier |
|---|---|
| probe `assert(1u64 << n == pow2(n as nat));` | ✗ unknown |
| off R2 `lemma_u64_pow2_no_overflow(n as nat);` | ✗ precondition `lemma_u64_shl_is_mul(1u64, n);` · ✗ postcondition `p >= 1,` · ✘ `p >= 1` |
| off R2 `lemma_u64_shl_is_mul(1u64, n);` | ✗ postcondition `p == pow2(n as nat),` · ✗ postcondition `p >= 1,` · ✘ `p == pow2(old(n))` |

The probe sits above the two calls: before them, `<<` means nothing to the verifier.

**R3 · `lemma_u64_low_bits_mask_is_mod(x, n as nat);`** changes the **context**: afterwards
`x & (low_bits_mask(n) as u64) == x % (pow2(n) as u64)` is known: masking the low `n` bits is the
remainder by `2^n`. Both sides carry an `as u64` cast. A cast to `u64` equals its argument only
when the argument is known to fit, so the remainder is `x % pow2(n)` only after
`lemma_u64_pow2_no_overflow(n as nat)` (R2's first lemma) has run, before or after the mask lemma.
Placeholders: `x, m, n: u64` with `n < 64` and `m == low_bits_mask(n)`.

| Experiment | Verifier |
|---|---|
| off R3 `lemma_u64_low_bits_mask_is_mod(x, n as nat);` | ✗ postcondition `r == x as nat % pow2(n as nat),` |
| off R3 `lemma_u64_pow2_no_overflow(n as nat);` | ✗ postcondition `r == x as nat % pow2(n as nat),` |

## Part 2 · `join_split`

Statement: for every address `a`, `addr_of(tag_of(a), idx_of(a), off_of(a)) == a`: putting the
three fields back as `tag * 2^(ob+ib) + idx * 2^ob + off` gives `a` again. This is how a cache
rebuilds the address of a line from its stored tag and its set (for a write-back, with `off = 0`).

### Powers of two

**R4 · `lemma_pow2_pos(e);` and `lemma_pow2_adds(e1, e2);`** change the **context**. vstd defines
`pow2` through an opaque `pow`, so even `pow2(e) > 0` is unknown until `lemma_pow2_pos(e)`, and
every div_mod lemma needs a positive (or nonzero) divisor. `lemma_pow2_adds(e1, e2)` gives
`pow2(e1 + e2) == pow2(e1) * pow2(e2)`: a division by `2^(e1+e2)` becomes a division by a
product, which is what the div_mod lemmas talk about. Placeholders: `x, e1, e2: nat`.

| Experiment | Verifier |
|---|---|
| off R4 `lemma_pow2_pos(e1 + e2);` | ✗ postcondition `x % pow2(e1 + e2) < pow2(e1) * pow2(e2),` |
| off R4 `lemma_pow2_adds(e1, e2);` | ✗ postcondition `x % pow2(e1 + e2) < pow2(e1) * pow2(e2),` |

### Division equations

**R5 · `lemma_fundamental_div_mod(x, d);` and `lemma_breakdown(x, y, z);`** change the
**context**. For a literal divisor the verifier knows `x == k * (x / k) + x % k` by itself; for a
variable `d` it knows only `0 <= x % d < d`. The lemmas add:

- `lemma_fundamental_div_mod(x, d)` (requires `d != 0`): `x == d * (x / d) + x % d`;
- `lemma_breakdown(x, y, z)` (requires `x >= 0`, `y > 0`, `z > 0`):
  `x % (y * z) == y * ((x / y) % z) + x % y`. The part of `x` below `y * z` is cut once more, at `y`.

Both take `int` arguments: pass `x as int`. Placeholders: `x, y, z: nat` with `y, z > 0`.

| Experiment | Verifier |
|---|---|
| off R5 `lemma_fundamental_div_mod(x as int, y as int);` | ✗ postcondition `x - x % y == y * (x / y),` · ✘ `old(x) - old(x) % old(y) == clip(nat, old(y) * (old(x) / old(y)))` |
| off R5 `lemma_breakdown(x as int, y as int, z as int);` | ✗ postcondition `x % (y * z) - x % y == y * ((x / y) % z),` |

### Product order

**R6 · `assert(d * q == q * d) by (nonlinear_arith);`** changes the **context**. A lemma's
equation names its products in the order the lemma writes them: `pow2(e) * (x / pow2(e))`. A goal
that writes the product the other way round, `(x / pow2(e)) * pow2(e)` (here inside the guide's
`base`), is not matched to it, and the postcondition fails although every fact is there. State the
swap. A plain `assert(d * q == q * d);` is fragile. It verifies in this guide and in the
exercise's solution, but when one lemma call was removed from `split` (a different function), the
same plain assert in `join_split` failed, and the postcondition with it. The outcome depends on the
rest of the file. With `by (nonlinear_arith)` (R7) it verified in every variant measured. Placeholders: `x, e: nat`,
`base(x, e) = (x / pow2(e)) * pow2(e)`.

| Experiment | Verifier |
|---|---|
| off R6 `assert(pow2(e) * (x / pow2(e)) == (x / pow2(e)) * pow2(e)) by (nonlinear_arith);` | ✗ postcondition `base(x, e) + x % pow2(e) == x,` |

## Part 3 · `split_join`

Statement: for fields with `idx < 2^ib` and `off < 2^ob` (any `tag`), splitting
`addr_of(tag, idx, off)` gives back `tag`, `idx` and `off`. With Part 2 this makes splitting a
bijection between addresses and in-range field triples.

### Nonlinear facts

**R7 · `assert(F) by (nonlinear_arith) requires A;`** changes the **goal**: `F` is proved from
`A` alone (not from the function's `requires` or earlier facts), with products of variables
allowed. Each `A` is first a goal at that point. The verifier does no such reasoning by itself:
from `i < h` it does not get `i * w < h * w`, and it does not regroup `t * (w * h)` as
`(t * h) * w`. Keep each such assert small: a whole round trip in one `nonlinear_arith` runs out of
resources. Placeholders: `i, j, t, w, h: nat` with `i < h`, `j < w`.

| Experiment | Verifier |
|---|---|
| probe `assert(i * w < h * w);` | ✗ unknown |
| off R7 `assert(i * w + j < w * h) by (nonlinear_arith) requires i < h, j < w;` | ✗ postcondition `i * w + j < w * h,` |
| off R7 `assert(t * (w * h) == (t * h) * w) by (nonlinear_arith);` | ✗ postcondition `t * (w * h) == (t * h) * w,` |

### Unique quotient and remainder

**R8 · `lemma_fundamental_div_mod_converse(x, d, q, r);`** changes the **context**: if
`x == q * d + r` and `0 <= r < d` (its `requires`, **goals** at the call, along with `d != 0`), then
`q == x / d` and `r == x % d`. It reads a division off an equation instead of computing it: the
tool for "splitting what was joined gives the parts back". Placeholders: `q, r, d: nat` with
`r < d`.

| Experiment | Verifier |
|---|---|
| off R8 `lemma_fundamental_div_mod_converse((q * d + r) as int, d as int, q as int, r as int);` | ✗ postcondition `(q * d + r) / d == q,` · ✗ postcondition `(q * d + r) % d == r,` |

### Worked combinations

**W1 · R1 + R2 + R4 + R5:** the base of the `2^n`-byte block holding byte `x`, computed as
`(x >> n) << n` (clear the low `n` bits). The shift right is a division (R1). The shift left is a
product by `shl_is_mul` (R2's lemma), whose `requires (x / 2^n) * 2^n <= u64::MAX` comes from
`x == 2^n * (x / 2^n) + x % 2^n` (R4 for the positive divisor, R5 for the equation).

| Experiment | Verifier |
|---|---|
| off W1 `lemma_u64_shr_is_div(x, n);` | ✗ precondition `lemma_u64_shl_is_mul(q, n);` · ✗ postcondition `r == base(x as nat, n as nat),` · ✘ `q * pow2(n) <= 18446744073709551615` |
| off W1 `lemma_pow2_pos(n as nat);` | ✗ precondition `lemma_fundamental_div_mod(x as int, pow2(n as nat) as int);` · ✗ precondition `lemma_u64_shl_is_mul(q, n);` |
| off W1 `lemma_fundamental_div_mod(x as int, pow2(n as nat) as int);` | ✗ precondition `lemma_u64_shl_is_mul(q, n);` · ✗ postcondition `r <= x,` · ✘ `q * pow2(n) <= 18446744073709551615` |
| off W1 `lemma_u64_shl_is_mul(q, n);` | ✗ postcondition `r == base(x as nat, n as nat),` · ✗ postcondition `r <= x,` · ✘ `r == base(old(x), old(n))` |

**W2 · R7 + R8:** a framebuffer of `h` rows of `w` pixels stores pixel `(row, col)` at
`i = row * w + col`. `i` fits in the buffer (R7), and dividing `i` by `w` gives back the row and the
column (R8). The exercise does this three times, once per division, with a regrouping (R7) between.

| Experiment | Verifier |
|---|---|
| off W2 `assert(row * w + col < w * h) by (nonlinear_arith) requires row < h, col < w;` | ✗ postcondition `row * w + col < w * h,` |
| off W2 `lemma_fundamental_div_mod_converse((row * w + col) as int, w as int, row as int, col as int);` | ✗ postcondition `(row * w + col) / w == row,` · ✗ postcondition `(row * w + col) % w == col,` |

## Traps

- **`low_bits_mask` is spec only.** That is why `mask` computes `(1u64 << n) - 1` and states
  `low_bits_mask(n as nat)` in its `ensures`; R2's two lemmas link the two.
- **The holes in `mask` and `split` are proof blocks.** Only ghost code goes inside them (lemma
  calls, asserts), and it cannot change what the frozen exec lines compute.
- **Order matters in R2:** `lemma_u64_pow2_no_overflow(n)` first, then
  `lemma_u64_shl_is_mul(1u64, n)`. The other order fails the second lemma's precondition.
- **vstd::bits shifts are `u64`.** `lemma_u64_shr_is_div(a, ob + ib)` is a type error
  (E0308, found `int`): write `(ob + ib) as u64`. The `nat` arguments (`ob as nat`) go the other way.
- **The mask lemma talks about `pow2(n) as u64`.** Without `lemma_u64_pow2_no_overflow(n)` for that
  same `n`, the remainder it gives is not known to be `a % pow2(n)` (R3).
- **`pow2(e) > 0` is not automatic** (R4). Every div_mod lemma call on a `pow2` divisor needs it.
- **Product order** (R6). `lemma_breakdown` writes `pow2(ob) * idx`; `addr_of` writes
  `idx * pow2(ob)`. Swap with `by (nonlinear_arith)`. A plain assert of the swap passes or fails
  depending on other functions in the file (measured, R6).
- **`nonlinear_arith` sees only its own `requires`** (R7), and a large one runs out of resources.
  State the bound `idx * P + off < P * Q` and the regrouping as two small asserts.
- **Spec arithmetic is on `nat`/`int`, the div_mod lemmas take `int`.** Pass `a as int`,
  `(p * q) as int`; the results come back about the same values.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| `x >> s` as a division | `lemma_u64_shr_is_div(x, s);` (`s: u64`, `s < 64`) | R1 |
| a computed shift in that lemma | `lemma_u64_shr_is_div(x, (j + k) as u64);` | R1 |
| `1u64 << n == pow2(n)` | `lemma_u64_pow2_no_overflow(n as nat); lemma_u64_shl_is_mul(1u64, n);` | R2 |
| the mask `2^n - 1` in exec code | `(1u64 << n) - 1`, `ensures m == low_bits_mask(n as nat)` | R2 |
| `x & mask` as a remainder | `lemma_u64_low_bits_mask_is_mod(x, n as nat); lemma_u64_pow2_no_overflow(n as nat);` (one fit call per width) | R3 |
| `pow2(e) > 0` | `lemma_pow2_pos(e);` | R4 |
| `pow2(e1 + e2) == pow2(e1) * pow2(e2)` | `lemma_pow2_adds(e1, e2);` | R4 |
| `x == d * (x / d) + x % d` | `lemma_fundamental_div_mod(x as int, d as int);` | R5 |
| `x % (y * z) == y * ((x / y) % z) + x % y` | `lemma_breakdown(x as int, y as int, z as int);` | R5 |
| a lemma's `d * q` where the goal has `q * d` | `assert(d * q == q * d) by (nonlinear_arith);` | R6 |
| a product bound or regrouping | `assert(F) by (nonlinear_arith) requires A;` | R7 |
| `x == q * d + r`, `r < d` gives `q == x / d`, `r == x % d` | `lemma_fundamental_div_mod_converse(x as int, d as int, q as int, r as int);` | R8 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
