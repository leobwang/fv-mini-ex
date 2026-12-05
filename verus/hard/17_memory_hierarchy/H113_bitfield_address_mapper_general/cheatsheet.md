# H113 · General bit-field address mapper: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` and `proof fn` with `requires`/`ensures`, `assert`, `proof { }`
blocks inside exec code, `for` loops with invariants that build a `Vec` by `push` (M037), `u64`
and the spec types `nat`/`int`, `x as nat`. M204 (*Tag, index, offset round trip*) met the
vstd::bits lemmas, `pow2`, `lemma_pow2_pos`, `lemma_pow2_adds`, `lemma_breakdown` and
`by (nonlinear_arith)`. **New here:** induction by a recursive `proof fn`, `lemma2_to64`,
`lemma_small_mod`, `lemma_mod_multiples_vanish`, `lemma_u64_shl_is_mul` for a value other than 1,
`assert forall … implies … by { }`, and lemmas called inside a loop to supply its bounds.

Symbols: `pow2(e)` is `2^e` on `nat` (vstd::arithmetic::power2). `low_bits_mask(n)` is `2^n - 1`,
the number whose low `n` bits are 1 (vstd::bits, spec only). `x / d` and `x % d` on `nat` are the
quotient and remainder of `x` by `d`. In the exercise, `w` holds the field widths, `pos(w, k)` is
the bit where field `k` starts (`w[0] + … + w[k-1]`), `field(a, w, k)` is field `k` of address `a`,
`enc(f, w, k)` packs the first `k` fields of `f`, and `fits(f, w)` says each `f[k] < 2^w[k]`.
Bit 0 is the least significant bit, and field 0 sits in the lowest bits.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H113` checks that.
To try a step of the exercise, copy `problem.rs`, edit the copy and run `tools/check-file <copy>`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not give that clause: often a lemma call missing (a `>>`, `<<` or `&` with no vstd::bits lemma, a division fact not stated, no recursive call) | the lemma call for that step (R2, R5, R6, R8), the induction call (R1) |
| precondition not satisfied, at a lemma call | the lemma's `requires` is not known there: a positive divisor (R3), `pow2(n)` fits (R5), a shift `< 64`, a bound (R4) | call the lemma that supplies it first, or prove the fact with `nonlinear_arith` (R4) |
| precondition not satisfied, at the `mask` call | `w[i] < 64` is not known: the widths are bounded only through their total | `pos_mono` in the loop (W1) |
| requires not satisfied, at a `by (nonlinear_arith)` assert | one of the assert's own `requires` is not known at that point | supply it first (a milestone call, an induction call); the assert sees nothing else |
| invariant not satisfied at end of loop body | the body does not take the invariant from `i` to `i + 1`: in decode usually a missing vstd::bits lemma, in encode the `<<` lemma | the lemma calls of R2 or R5 in a proof block |
| possible arithmetic underflow/overflow on `acc + (f[i] << o)` or `o + w[i]` | the sum is not known to fit a `u64` | the bound `acc + x * p < p * q` (R4) and the shift lemma (R5); `pos_mono` for `o + w[i]` |
| possible bit shift underflow/overflow on `a >> o` | the shift `o < 64` is not known | `pos_mono` in the loop (W1) |
| assertion failed, on an `assert forall … by { }` | the braces do not prove the conclusion for the fresh `k` | the per-`k` lemma calls inside the braces (R9) |
| recursive function must have a decreases clause | a recursive `proof fn` without `decreases` | `decreases k` (R1) |
| note: automatically chose triggers for this expression | information about a `forall` (spec or `assert forall`), shown by `./check -v`; not an error | nothing; the verdict and `verification results` decide (R9) |
| mismatched types (E0308), expected `int`, found `usize` | a `usize` loop index used as a sequence index in spec code | `w[i as int]` (W1) |
| assert_nonlinear_by: Resource limit (rlimit) exceeded | a `by (nonlinear_arith)` assert asks too much at once | split it into one bound or one regrouping per assert (R4) |

In the trees Verus writes `x as nat` as `clip(nat, x)` and a parameter `a` as `old(a)`; `tmp%` is
an argument it computed first (the `pow2(..)` of a lemma call, for example).

---

## Part 1 · `decode`

Statement: `decode(a, w)` (with `pos(w@, w.len()) <= 63`) returns one `u64` per width, and entry
`k` is `field(a, w@, k) = (a / 2^pos(w, k)) % 2^w[k]`. Compute each field with `a >> o` and
`& mask(w[i])`, where `o` is the running bit position. The MILESTONE `pos_mono` (bit positions
never go down) gives the bounds the loop needs.

### Induction

**R1 · a recursive `proof fn`** is a proof by induction and changes the **context**: the call on
`k - 1` gives the lemma's own `ensures` at `k - 1` (the induction hypothesis). The verifier unfolds
a recursive spec fn such as `tot(s, k)` one step by itself, which finishes the step. `decreases k`
makes the call a **goal list** entry (`k - 1` is smaller and `>= 0`); the `if k > 0` guard supplies
it, and the base case is the `if`'s other branch. Without the call, nothing is known about `k - 1`.
Placeholders: `tot(s, k)`, the bytes taken by the first `k` records of a log (a 4-byte header plus
`s[j]` payload bytes each), and `s[j] <= 1500`.

| Experiment | Verifier |
|---|---|
| probe `assert(tot(s, k - 1) <= (k - 1) * 1504);` | ✗ unknown |
| off R1 `r1_induction(s, k - 1);` | ✗ postcondition `tot(s, k) <= k * 1504,` |

The probe sits above the call: before it, the hypothesis is not known.

### Shifts and masks

**R2 · the vstd::bits lemmas for `&` and `>>`** change the **context** (M204):

- `lemma_u64_low_bits_mask_is_mod(x, n)`: `x & (low_bits_mask(n) as u64) == x % (pow2(n) as u64)`;
- `lemma_u64_pow2_no_overflow(n)`: `0 < pow2(n) < u64::MAX`, which makes the `as u64` casts exact;
- `lemma_u64_shr_is_div(y, s)` (`s: u64`, `s < 64`): `y >> s == y / pow2(s)`.

By itself the verifier knows nothing about what `>>` and `&` compute. Each operation needs its
lemma at its own arguments: the mask lemma at the value being masked (in decode that is `a >> o`,
not `a`). Placeholders: `x, m, b, s: u64` with `b < 64`, `s < 64`, `m == low_bits_mask(b)`; the
guide keeps the low `b` bits first, then shifts.

| Experiment | Verifier |
|---|---|
| off R2 `lemma_u64_low_bits_mask_is_mod(x, b as nat);` | ✗ postcondition `r == (x as nat % pow2(b as nat)) / pow2(s as nat),` |
| off R2 `lemma_u64_pow2_no_overflow(b as nat);` | ✗ postcondition `r == (x as nat % pow2(b as nat)) / pow2(s as nat),` |
| off R2 `lemma_u64_shr_is_div(y, s);` | ✗ postcondition `r == (x as nat % pow2(b as nat)) / pow2(s as nat),` |

### A loop with a running position

**W1 · R1 inside a loop:** the start of every record of the log, with a running offset `o`.
Invariant: `o == tot(s@, i)` (where record `i` starts) and the `Vec` holds every start so far, with
the `requires` restated (they are not known inside a loop). In the body, a proof block calls the
induction lemma at `i + 1`: it bounds `o + 4 + s[i]`, so the addition fits. A loop learns bounds
from lemmas the same way it learns them from invariants. decode calls `pos_mono` at `i + 1` and
`w.len()` for `o + w[i] <= 63`. In that proof block `i` is a `usize`: `i + 1` is accepted where the
lemma takes an `int`, but a sequence index in spec code needs `as int` (`w[i as int]`); `s@[i]`
is the type error `E0308 … expected int, found usize`.

| Experiment | Verifier |
|---|---|
| off W1 `o == tot(s@, i as int),` | ✗ overflow `o = o + 4 + s[i];` · ✗ overflow `o = o + 4 + s[i];` · ✘ `o + 4 < 18446744073709551616` |
| off W1 `r1_induction(s@, i + 1);` | ✗ overflow `o = o + 4 + s[i];` · ✗ overflow `o = o + 4 + s[i];` · ✘ `o + 4 < 18446744073709551616` |

## Part 2 · `encode`

Statement: `encode(f, w)` (with the total `<= 63` and `fits(f@, w@)`) returns
`enc(f@, w@, w.len())`, computed as `acc = acc + (f[i] << o)`. Using `+` rather than `|` means no
fact about disjoint bits is needed; the bound `acc < 2^o` (the MILESTONE `enc_bound`) is what keeps
the sum in range.

### Powers of two

**R3 · `lemma_pow2_pos(e);` and `lemma_pow2_adds(e1, e2);`** change the **context**. `pow2` is
opaque, so even `pow2(e) > 0` is unknown until `lemma_pow2_pos(e)`, and every div/mod lemma needs a
positive (or nonzero) divisor. `lemma_pow2_adds(e1, e2)` gives `pow2(e1 + e2) == pow2(e1) * pow2(e2)`,
with `pow2(e1)` first: a bit position that is a sum (a field's start plus its width) becomes a
product. Placeholders: `x, e1, e2: nat`.

| Experiment | Verifier |
|---|---|
| off R3 `lemma_pow2_pos(e1 + e2);` | ✗ postcondition `x % pow2(e1 + e2) < pow2(e1) * pow2(e2),` |
| off R3 `lemma_pow2_adds(e1, e2);` | ✗ postcondition `x % pow2(e1 + e2) < pow2(e1) * pow2(e2),` |

### Nonlinear facts

**R4 · `assert(F) by (nonlinear_arith) requires A;`** changes the **goal**: `F` is proved from `A`
alone (not from the function's `requires` or earlier facts), with products of variables allowed.
Each `A` is first a goal at that point. Two shapes recur in this exercise: a **bound** (a low part
`r < d` plus `c` units of `d` stays below `m` units of `d` when `c < m`) and a **cancellation**
(`u * d == v * d` with `d > 0` gives `u == v`). The verifier does neither by itself. Keep each
assert to one fact: a whole round trip in one assert runs out of resources. A `let` name
(`let p = pow2(e);`) may stand in `F` and in `A`, but inside the assert it is opaque: even
`p == pow2(e)` is unknown there (W2's probe). So every fact about it that `F` needs goes in `A`,
as in `requires p > 0, y * p == x * p` with `p`, `y`, `x` bound by `let`s. Placeholders:
`r, c, d, m, u, v: nat` with `r < d`, `c < m`, `u * d == v * d`.

| Experiment | Verifier |
|---|---|
| probe `assert(c * d < m * d);` | ✗ unknown |
| off R4 `assert(r + c * d < d * m) by (nonlinear_arith) requires r < d, c < m;` | ✗ postcondition `r + c * d < d * m,` · ✘ `clip(nat, old(r) + clip(nat, old(c) * old(d))) < clip(nat, old(d) * old(m))` |
| off R4 `assert(u == v) by (nonlinear_arith) requires d > 0, u * d == v * d;` | ✗ postcondition `u == v,` · ✘ `old(u) == old(v)` |

The cancellation's `d > 0` is not a `requires` of `r4_nonlinear`: it follows from `r < d` with
`r` a `nat`, and the assert's own `requires` list asks for it at that point.

### Shift left

**R5 · `lemma_u64_shl_is_mul(x, s);`** changes the **context**: `x << s == x * pow2(s)`. Its
`requires x * pow2(s) <= u64::MAX` is a **goal** at the call. For `x = 1` (M204's mask)
`lemma_u64_pow2_no_overflow(s)` gives it. For a general `x < pow2(k)` it is a bound:
`x * pow2(s) <= pow2(k) * pow2(s)` (R4), which is `pow2(k + s)` (R3), which fits a `u64` when
`k + s < 64` (`lemma_u64_pow2_no_overflow(k + s)`). Placeholders: `x, k, s: u64` with
`k + s < 64`, `x < pow2(k)`.

| Experiment | Verifier |
|---|---|
| off R5 `lemma_pow2_adds(k as nat, s as nat);` | ✗ precondition `lemma_u64_shl_is_mul(x, s);` · ✘ `x * pow2(s) <= 18446744073709551615` |
| off R5 `lemma_u64_pow2_no_overflow((k + s) as nat);` | ✗ precondition `lemma_u64_shl_is_mul(x, s);` · ✘ `x * pow2(s) <= 18446744073709551615` |
| off R5 `assert(x * pow2(s as nat) <= pow2(k as nat) * pow2(s as nat)) by (nonlinear_arith) requires x < pow2(k as nat);` | ✗ precondition `lemma_u64_shl_is_mul(x, s);` · ✘ `x * pow2(s) <= 18446744073709551615` |
| off R5 `lemma_u64_shl_is_mul(x, s);` | ✗ postcondition `r == x * pow2(s as nat),` |

In encode, with `p = pow2(o)`, `q = pow2(w[i])` and `x = f[i]`, the bound is
`acc + x * p < p * q` (R4's first shape), which covers both the shift lemma's `requires` and the
overflow check on the `+`.

## Part 3 · `encode_decode`

Statement: for `a < 2^pos(w, n)` and `f` holding `a`'s fields, `enc(f, w, n) == a`: packing the
fields gives the address back. The MILESTONEs `mod_split` (cut the low bits once more, at a field
boundary) and `enc_prefix` (the first `k` fields packed are `a % 2^pos(w, k)`) do the work.

### Division equations

**R6 · `lemma_breakdown(x, y, z);`** (requires `0 <= x`, `0 < y`, `0 < z`, **goals** at the call)
changes the **context**: `x % (y * z) == y * ((x / y) % z) + x % y`. The part of `x` below `y * z`
is cut once more at `y`: the low part `x % y`, plus the next digit `(x / y) % z` in units of `y`.
It takes `int` arguments: pass `x as int`. The lemma writes the product `y * (…)`. A goal that
writes `(…) * y` was not matched to it here, so the swap is a second step, by
`nonlinear_arith` (R4). Other goals of this shape were matched without the swap (the exercise's
`mod_split` verifies without it, and so did this goal once a `let` named the digit). That varies
with the file, so when the postcondition fails right after `lemma_breakdown`, add the swap; when
it does not fail, the swap is not needed. Placeholders: `x, y, z: nat` with
`y, z > 0`.

| Experiment | Verifier |
|---|---|
| off R6 `lemma_breakdown(x as int, y as int, z as int);` | ✗ postcondition `x % (y * z) - x % y == ((x / y) % z) * y,` |
| off R6 `assert(y * ((x / y) % z) == ((x / y) % z) * y) by (nonlinear_arith);` | ✗ postcondition `x % (y * z) - x % y == ((x / y) % z) * y,` |

### Base cases at bit 0

**R7 · `lemma2_to64();`** changes the **context**: `pow2(0) == 1`, `pow2(1) == 2`, …,
`pow2(64)` as literals. `pow2` is opaque, so without it even `pow2(0) == 1` is unknown, and the
base case of an induction over bit positions (position `pos(w, 0) == 0`) needs it: `x / pow2(0)`
and `x % pow2(0)` are then `x / 1` and `x % 1`. Placeholders: `x: nat`.

| Experiment | Verifier |
|---|---|
| probe `assert(pow2(0) == 1);` | ✗ unknown |
| off R7 `lemma2_to64();` | ✗ postcondition `x / pow2(0) == x,` · ✗ postcondition `pow2(10) == 1024,` · ✘ `old(x) / pow2(0) == old(x)` · ✘ `old(x) % pow2(0) == 0` · ✘ `pow2(10) == 1024` |

### Remainder lemmas

**R8 · `lemma_mod_multiples_vanish(a, b, m);` and `lemma_small_mod(x, m);`** change the
**context**. Both take a divisor `m` with `0 < m` (a **goal** at the call):

- `lemma_mod_multiples_vanish(a, b, m)` (`int` arguments): `(m * a + b) % m == b % m`, with `m`
  first in the product;
- `lemma_small_mod(x, m)` (`nat` arguments, `x < m`): `x % m == x`.

Together: adding whole multiples of `m` to something below `m` leaves it as the remainder. When
`x < m` is already known for a `nat` `x`, it also gives `0 < m`, with no `lemma_pow2_pos` call.
Placeholders: `a, b, m: nat` with `b < m`.

| Experiment | Verifier |
|---|---|
| off R8 `lemma_mod_multiples_vanish(a as int, b as int, m as int);` | ✗ postcondition `(m * a + b) % m == b,` |
| off R8 `lemma_small_mod(b, m);` | ✗ postcondition `(m * a + b) % m == b,` |

## Part 4 · `decode_encode`

Statement: for fields that fit, every field of `enc(f, w, n)` is the field packed:
`field(enc(f, w, n), w, k) == f[k]` for every `k < n`. The MILESTONE `enc_low` (below bit
`pos(w, k)` only the first `k` fields are left) and `mod_split` from Part 3 give two expressions
for the same remainder; cancelling `2^pos(w, k)` gives the field.

### A `forall` from a lemma about one `k`

**R9 · `assert forall|k: int| P(k) implies Q(k) by { … }`** changes the **context**: afterwards
`forall k. P(k) ==> Q(k)` is known. Inside the braces `k` is a fresh variable with `P(k)` known,
and the goal is `Q(k)`: call lemmas at that `k` there. This is how an `ensures` `forall` is proved
from lemmas about one `k`. In the exercise, `./check -v` prints `note: automatically chose triggers
for this expression` for this `assert forall` and for the spec's own `forall`s (plain `./check`
hides them). A note is not an error: the verdict line and
`verification results` decide. Placeholders: `s` and `tot` as in R1.

| Experiment | Verifier |
|---|---|
| off R9 `r1_induction(s, k);` | ✗ assertion `assert forall\|k: int\| 0 <= k <= s.len() implies tot(s, k) <= k * 1504 by {` |

### Worked combination

**W2 · R3 + R4 + R8:** a DMA engine copies `x` bytes, then `n` bursts of `2^(e+c)` bytes each. The
offset within a `2^e`-byte block, `x % 2^e`, does not change. Each burst is `pow2(e) * pow2(c)`
(R3). The lemma reads `m * a + b` with `m` first, while the sum has `n * (p * q)`: regroup by
`nonlinear_arith` (R4), then drop the multiples (R8). `enc_low`'s step does this with
`p = pow2(pos(w, k))`; it needs the induction call and `pos_mono` around it.

| Experiment | Verifier |
|---|---|
| probe `assert(p == pow2(e)) by (nonlinear_arith);` | ✗ unknown |
| off W2 `lemma_pow2_pos(e);` | ✗ precondition `lemma_mod_multiples_vanish((n * q) as int, x as int, p as int);` |
| off W2 `lemma_pow2_adds(e, c);` | ✗ postcondition `(x + n * pow2(e + c)) % pow2(e) == x % pow2(e),` |
| off W2 `assert(x + n * (p * q) == p * (n * q) + x) by (nonlinear_arith);` | ✗ postcondition `(x + n * pow2(e + c)) % pow2(e) == x % pow2(e),` |
| off W2 `lemma_mod_multiples_vanish((n * q) as int, x as int, p as int);` | ✗ postcondition `(x + n * pow2(e + c)) % pow2(e) == x % pow2(e),` |

## Traps

- **The widths are bounded only through their total.** `w[i] < 64` (for `mask`), `o < 64` (for
  `>>`) and `o + w[i] <= 63` are not known in the loop until `pos_mono` at `i + 1` and `w.len()`
  says so (W1).
- **`requires` are forgotten inside loops.** Restate `pos(w@, w.len() as int) <= 63` (and
  `fits(f@, w@)` in encode) as invariants.
- **The mask lemma needs its own value and its own fit call.** In decode it is
  `lemma_u64_low_bits_mask_is_mod(a >> o, w[i as int] as nat)` plus
  `lemma_u64_pow2_no_overflow(w[i as int] as nat)` (R2).
- **`<<` by a value other than 1 has a bound to prove** (R5). The bound `acc + x * p < p * q`
  serves both the shift lemma and the overflow check on `+`. `enc_bound` supplies `acc < p`.
- **`pow2` is opaque.** `pow2(0) == 1` needs `lemma2_to64` (R7); `pow2(e) > 0` needs
  `lemma_pow2_pos(e)` (R3), the divisor precondition of every div/mod lemma on `pow2`. When the
  `requires` already say `a < pow2(t)`, `lemma_small_mod` needs nothing more (R8).
- **Product order.** `lemma_breakdown` writes `pow2(o) * digit`, `mod_split` writes
  `digit * pow2(o)`. Verus matched these two without help in `mod_split`, but not in R6's goal
  of the same shape: if the postcondition fails there, state the swap (R6).
  `lemma_mod_multiples_vanish` reads `m * a + b`, while `enc` adds `x * (p * r)`: regroup (W2);
  that step was needed. Where the orders already match (`enc`'s `f[k] * pow2(…)` against
  `field * pow2(…)`, the bound's `p * q` against `lemma_pow2_adds`), no swap is needed.
- **An induction lemma needs its own call.** Every recursive milestone (`pos_mono`, `enc_bound`,
  `enc_prefix`, `enc_low`) calls itself at `k - 1` (or `n - 1`) with `decreases` (R1).
- **`nonlinear_arith` sees only its own `requires`** (R4). Name the values with `let`s (`p`, `q`,
  `x`) so the asserts stay short, and keep each to one bound, regrouping or cancellation. A
  `let` name is opaque inside: put `p > 0` in the `requires`, not just `let p = pow2(..)`.
- **A `nat` difference needs its order first.** `(pos(w, n - 1) - pos(w, k)) as nat` is the gap
  only once `pos_mono` has said `pos(w, k) <= pos(w, n - 1)`; without that call `enc_low`'s step
  fails its postcondition.
- **`usize` against `int`.** In a proof block, `i + 1` passes to a proof fn's `int` parameter as
  it is; a sequence index needs `i as int` (W1).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a lemma for every `k` by induction | `proof fn l(.., k: int) … decreases k { if k > 0 { l(.., k - 1); } }` | R1 |
| `x & mask(n)` as a remainder | `lemma_u64_low_bits_mask_is_mod(x, n as nat); lemma_u64_pow2_no_overflow(n as nat);` | R2 |
| `y >> s` as a division | `lemma_u64_shr_is_div(y, s);` (`s: u64`, `s < 64`) | R2 |
| `pow2(e) > 0` | `lemma_pow2_pos(e);` | R3 |
| `pow2(e1 + e2) == pow2(e1) * pow2(e2)` | `lemma_pow2_adds(e1, e2);` | R3 |
| a product bound or a cancellation | `assert(F) by (nonlinear_arith) requires A;` | R4 |
| `x << s == x * pow2(s)` for `x < pow2(k)` | `lemma_pow2_adds(k, s); lemma_u64_pow2_no_overflow(k + s);` the bound, then `lemma_u64_shl_is_mul(x, s);` | R5 |
| `x % (y * z) == y * ((x / y) % z) + x % y` | `lemma_breakdown(x as int, y as int, z as int);` plus the product swap | R6 |
| `pow2(0) == 1` and other literals | `lemma2_to64();` | R7 |
| `(m * a + b) % m == b % m` | `lemma_mod_multiples_vanish(a as int, b as int, m as int);` | R8 |
| `x % m == x` for `x < m` | `lemma_small_mod(x, m);` | R8 |
| an `ensures forall` from a per-`k` lemma | `assert forall\|k: int\| P(k) implies Q(k) by { lemma(k); }` | R9 |
| a bound inside a loop | call the lemma in a `proof { }` block in the body | W1 |
| adding multiples of `2^e` keeps `x % 2^e` | regroup with `pow2(e)` first, then `lemma_mod_multiples_vanish` | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
