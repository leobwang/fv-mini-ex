# M237 · XOR-swizzled shared-memory tile: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn`, `spec fn`, `proof fn` with `requires`/`ensures`, `u32` and `int`;
spec `/` and `%` by a literal; `assert(F) by (bit_vector);` and the bridges `x >> 5 == x / 32`,
`x & 31 == x % 32` (E137). **New here:** bit-vector facts about XOR (`^`, bitwise exclusive or):
a bound (R1), cancelling a key (R2), different keys (R3); the bit-vector solver's blindness to
everything but its own `requires`; and combining one bit fact with the linear arithmetic of
digits (W1). Exec code needs the same facts in the form the code computes (R4, R5).

The domain: shared memory has 32 banks of 4-byte words, so a 128-byte row covers each bank once
and its 16-byte chunk `g` covers the four banks `4g .. 4g + 3`, the bank group `g`. Offsets count
from the tile base, which is 128-byte aligned, so the group of offset `o` is `(o / 16) % 8`. A
**bank conflict**: lanes of one request that touch different words of the same bank are served
one after another, so an `n`-way conflict takes `n` times as long. Chunks in different bank groups
use disjoint banks, so lanes reading them never conflict. Eight lanes of an `ldmatrix` phase each
read one 16-byte chunk of a different row. In a plain row-major tile, the same chunk `c` of 8 rows
sits in one bank group: an 8-way bank conflict. Swizzling stores chunk `c` of row `r` at the
physical chunk `c ^ (r % 8)`, which spreads those 8 rows over all 8 groups.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M237` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | the missing bit-vector fact (R1–R4) or lemma call (W2) |
| bitvector assertion not satisfied, on an `assert(…) by (bit_vector)` | the bit-vector solver could not prove it from the assert's own `requires` | add the fact it needs to that `requires` (R1) |
| assertion failed, on a plain `assert(…)` about `^` | the ordinary solver knows nothing about XOR, not even a bound | state the fact with `by (bit_vector)` (R1) |
| requires not satisfied, on an `assert(…) by (bit_vector) requires …` | that `requires` is not known where the assert stands | prove it first: often a bound that makes digits readable (W1) |
| possible arithmetic underflow/overflow | an exec `+ - *` may leave `u32`; an XOR result has no known bound | a bound on the XOR before the arithmetic (R5) |
| Resource limit (rlimit) exceeded | the solver ran out of steps on that function | split the proof: one lemma call per row instead of all facts in one context (W2) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` marks a part not proved | look at the `✘` part only |

In the trees Verus writes every parameter as `old(x)`, also for a by-value parameter: `old(p)` is
just `p`. It also drops brackets around `^`: `a ^ p & 15` there means `a ^ (p & 15)`.

---

## Part 1 · `lemma_in_tile`

Statement: in a tile of `rows` rows, every byte `w < 16` of every chunk `c < 8` of a row `r < rows`
has its swizzled offset `swz_off(r, c, w) = r * 128 + (c ^ (r % 8)) * 16 + w` in `[0, rows * 128)`.
Why it holds: the physical chunk `x = c ^ (r % 8)` is below 8, so `x * 16 + w <= 127`, and
`r * 128 + 127 < (r + 1) * 128 <= rows * 128`. Everything but `x < 8` is linear.

### A bound on an XOR

**R1 · `assert(a ^ (p % 16) < 16) by (bit_vector) requires a < 16;`** adds its `requires` to the
**goal list**, then changes the **context**: afterwards the XOR result is known to be below 16.
The ordinary solver knows nothing about `^`, not even a bound (first probe). The bit-vector solver
knows `^` exactly, but it sees only the assert's own `requires`: `a < 16` in the function's
`requires` is not enough (second probe). **Both** operands must be below 16. The key `p % 16` is,
by itself (a remainder by a literal). A key with no bound is not: `a = 0`, key `16` gives `16`
(third probe). For a general key `m`, write `requires a < 16, m < 16`. Placeholders:
`skew(p, a) = a ^ (p % 16)`, the set of line `a` of page `p` in a skewed cache with 16 sets.

| Experiment | Verifier |
|---|---|
| probe `assert(a ^ (p % 16) < 16);` | ✗ unknown |
| probe `assert(a ^ (p % 16) < 16) by (bit_vector);` | ✗ assertion `assert(a ^ (p % 16) < 16) by (bit_vector);` |
| probe `assert(a ^ p < 16) by (bit_vector) requires a < 16;` | ✗ assertion `assert(a ^ p < 16) by (bit_vector) requires a < 16;` |
| off R1 `assert(a ^ (p % 16) < 16) by (bit_vector) requires a < 16;` | ✗ postcondition `skew(p, a) < 16,` |

In the exercise the key is `r % 8` and the bound is 8. `x * 16` and `r * 128` are products with a
literal, which the ordinary solver handles by itself.

## Part 2 · `lemma_injective`

Statement: two triples `(r1, c1, w1)` and `(r2, c2, w2)` with `c < 8` and `w < 16` that have the
same swizzled offset are equal. So no two bytes of the tile share a place. Why it holds: read the
offset back by its digits, `r = o / 128`, then the physical chunk and `w`; and XOR with the same
key `r % 8` is one-to-one.

### Cancelling a key

**R2 · `assert(a1 == a2) by (bit_vector) requires a1 ^ m == a2 ^ m;`** changes the **context**: XOR
with a fixed key `m` is one-to-one (XOR with `m` again undoes it), so equal results mean equal
inputs. Each `requires` is first a goal for the ordinary solver where the assert stands: when it
is not known there, Verus reports "requires not satisfied" on the assert (third probe: `a1 < 16`
is not known in this function). The bit-vector solver
unfolds a `u32`-valued open spec fn such as `skew`, so the `requires` may also be written with it
(second probe). Placeholders: `p a1 a2: u32` with `skew(p, a1) == skew(p, a2)`.

| Experiment | Verifier |
|---|---|
| probe `assert(a1 == a2) by (bit_vector);` | ✗ unknown |
| probe `assert(a1 == a2) by (bit_vector) requires skew(p, a1) == skew(p, a2);` | ✓ known |
| probe `assert(a1 == a2) by (bit_vector) requires a1 ^ (p % 16) == a2 ^ (p % 16), a1 < 16;` | ✗ requires not satisfied, on this assert |
| off R2 `assert(a1 == a2) by (bit_vector) requires a1 ^ (p % 16) == a2 ^ (p % 16);` | ✗ postcondition `a1 == a2,` |

The same fact as a round trip: XOR with a key read from bits that the XOR leaves alone undoes
itself. On a byte address `x` of the skewed cache (16-byte lines, 256-byte pages),
`skew_addr(x) = x ^ ((x & 0xf00) >> 4)` XORs the page bits 8..11 into the line bits 4..7 (CuTe's
`Swizzle<4,4,4>`). `skew_addr(skew_addr(x)) == x` is one bit-vector fact with no `requires`, and
every CuTe `Swizzle<B,M,S>` is an involution in the same way. The exercise does not need the round
trip: `lemma_injective` needs the cancellation above.

| Experiment | Verifier |
|---|---|
| probe `assert(skew_addr(skew_addr(x)) == x);` | ✗ unknown |
| off R2 `assert(skew_addr(skew_addr(x)) == x) by (bit_vector);` | ✗ postcondition `skew_addr(skew_addr(x)) == x,` |

In the exercise the two keys are `r1 % 8` and `r2 % 8`: equal only once `r1 == r2` is known, and
the bit-vector solver needs `r1 == r2` in its `requires` to see it.

### Worked combination

**W1 · R1 + digits:** read `slot(p, a) = p * 16 + skew(p, a)` back by its digits. With a digit
`0 <= s < 16` the ordinary solver splits `p * 16 + s` into `p` and `s` by itself (`/` and `%` by a
literal: the probe). Here the digit is an XOR, so its bound comes from R1, and without it neither
digit can be read back.

| Experiment | Verifier |
|---|---|
| probe `assert((p * 16 + 5) / 16 == p);` | ✓ known |
| off W1 `assert(a ^ (p % 16) < 16) by (bit_vector) requires a < 16;` | ✗ postcondition `slot(p, a) / 16 == p,` · ✗ postcondition `slot(p, a) % 16 == skew(p, a),` · ✘ `slot(old(p), old(a)) / 16 == old(p)` |

The exercise reads three digits (`r`, the physical chunk, `w`) from two offsets, so it needs one
bound per offset; then R2 cancels the key.

## Part 3 · `lemma_bank_group`

Statement: every byte of chunk `c` in row `r` lies in bank group `c ^ (r % 8)`:
`bank_group(swz_off(r, c, w)) == c ^ (r % 8)`, where `bank_group(o) = (o / 16) % 8`. Why it holds:
`o / 16` drops `w` and leaves `r * 8 + x`; `% 8` then keeps the digit `x`, once `x < 8` is known.
This is W1's digit reading with the R1 bound, for the middle digit: no new entry.

## Part 4 · `lemma_spread`

Statement: chunk `c` of two different rows `r1 != r2` of one aligned 8-row group (`r1 / 8 == r2 / 8`)
lies in two different bank groups, whichever bytes `w1`, `w2` are read. So the 8 row chunks of an
`ldmatrix` phase hit 8 different groups: no bank conflict. Why it holds: each group is its
physical chunk (Part 3), and the keys `r1 % 8`, `r2 % 8` differ.

### Different keys

**R3 · `assert(a ^ m1 != a ^ m2) by (bit_vector) requires m1 != m2;`** changes the **context**: one
input XORed with two different keys gives two different results. Its `requires` is a goal for
the ordinary solver, which knows `/` and `%` by a literal: two different pages with the same
`p / 16` differ in `p % 16` (the probe). Placeholders: `p1 p2 a: u32` with `p1 != p2`,
`p1 / 16 == p2 / 16`.

| Experiment | Verifier |
|---|---|
| probe `assert(p1 % 16 != p2 % 16);` | ✓ known |
| off R3 `assert(a ^ (p1 % 16) != a ^ (p2 % 16)) by (bit_vector) requires p1 % 16 != p2 % 16;` | ✗ postcondition `skew(p1, a) != skew(p2, a),` |

### Worked combination

**W2 · W1 + R3:** line `a` of two different pages in one 16-page group lands in different sets
`slot(p, a) % 16`. The set of each page is a digit (a call of the W1 lemma, once per page), and
the two keys differ (R3). One call per page keeps each call's facts small. Placeholders:
`p1 p2 a: u32` with `a < 16`, `p1 != p2`, `p1 / 16 == p2 / 16`; the W1 lemma `w1_digits(p, a)`.

| Experiment | Verifier |
|---|---|
| off W2 `w1_digits(p1, a);` | ✗ postcondition `slot(p1, a) % 16 != slot(p2, a) % 16,` |
| off W2 `w1_digits(p2, a);` | ✗ postcondition `slot(p1, a) % 16 != slot(p2, a) % 16,` |
| off W2 `assert(a ^ (p1 % 16) != a ^ (p2 % 16)) by (bit_vector) requires p1 % 16 != p2 % 16;` | ✗ postcondition `slot(p1, a) % 16 != slot(p2, a) % 16,` |

In the exercise the lemma per row is `lemma_bank_group` (Part 3).

## Part 5 · `swizzle`

Statement: compute `swz_off(r, c, w)` in `u32` for a tile of 64 rows (`r < 64`), as a kernel does:
`r * 128 + (c ^ (r & 7)) * 16 + w`, with the mask `r & 7` (keep the low 3 bits) in place of `r % 8`.
The checker does not insist on the mask: `r % 8` in the code also verifies, with no bridge. The
mask is what kernels write, and this part is where you practise bridging it (R4).

### Exec code: the mask and the bound

**R4 · `assert(p & 15 == p % 16) by (bit_vector);`** changes the **context**: exec code writes the
mask `p & 15`, the spec writes `p % 16`. To the ordinary solver they are unrelated, so a result
computed with `&` does not match a spec written with `%` until this bridge is known (as in E137).
Placeholders: `p a: u32`, the result `a ^ (p & 15)` against `skew(p, a)`.

| Experiment | Verifier |
|---|---|
| off R4 `assert(p & 15 == p % 16) by (bit_vector);` | ✗ postcondition `s == skew(p, a),` |

**R5 · `assert(a ^ (p & 15) < 16) by (bit_vector) requires a < 16;` before an exec `*`** changes the
**goal list**: exec arithmetic adds an overflow goal, and the ordinary solver has no bound on an
XOR, so `(a ^ (p & 15)) * 64` may overflow as far as it knows. The R1 fact, written with the
expression the code computes (`p & 15`, not `p % 16`), removes that goal. Placeholders: `p a: u32`
with `a < 16`.

| Experiment | Verifier |
|---|---|
| off R5 `assert(a ^ (p & 15) < 16) by (bit_vector) requires a < 16;` | ✗ overflow `(a ^ (p & 15)) * 64` · ✗ postcondition `o < 1024,` |

### Worked combination

**W3 · R4 + R5:** the exec slot number `p * 16 + (a ^ (p & 15))` for `p < 1000`, `a < 16`, against
`slot(p, a)`. The bound keeps the add in range (R5), and the bridge makes the result match `slot`
(R4).

| Experiment | Verifier |
|---|---|
| off W3 `assert(p & 15 == p % 16) by (bit_vector);` | ✗ postcondition `o as int == slot(p, a),` |
| off W3 `assert(a ^ (p & 15) < 16) by (bit_vector) requires a < 16;` | ✗ overflow `p * 16 + (a ^ (p & 15))` |

The exercise has one more digit (`r * 128 + x * 16 + w`) and the bound 8, with `r < 64` keeping
`r * 128` in range.

## Traps

- **The bit-vector solver sees only its assert's `requires`.** `c < 8` in the lemma's `requires`
  does not reach it (R1, second probe). Put every fact it uses there: `c < 8` for the bound,
  `r1 == r2` for the cancellation, `r1 % 8 != r2 % 8` for different keys.
- **An XOR bound needs both operands bounded.** `a ^ m < 16` from `a < 16` alone is false
  (`0 ^ 16`). The keys here are remainders by a literal (`r % 8`), which the bit-vector solver
  bounds by itself; any other key needs its bound in the `requires` too (R1, third probe).
- **Bounds first, cancellation second.** In `lemma_injective` the cancellation's `requires`
  (`r1 == r2` and equal physical chunks) is a goal at the assert, and the digits are readable only
  once both physical chunks are bounded. Without a bound: "requires not satisfied".
- **Both rows in one context is too much.** Proving `lemma_spread` with two R1 bounds inline,
  instead of two calls of `lemma_bank_group`, gives "Resource limit (rlimit) exceeded". One row per
  lemma call keeps each context small (W2).
- **Exec code needs the facts in its own terms.** The code computes `c ^ (r & 7)`: bound that
  expression for the overflow check (R5), and bridge `r & 7` to `r % 8` for the postcondition (R4).
- **`int` has no `^`.** `c ^ (r % 8)` is `u32` (a remainder keeps the type), while `r * 128` in
  spec code is `int`: `(r * 128) ^ c` is error E0599, "no method named `spec_bitxor` found for
  struct `vstd::prelude::int`". State bit facts on the `u32` part only.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| an XOR of small values is small | `assert(a ^ (p % 16) < 16) by (bit_vector) requires a < 16;` (a general key: also `m < 16`) | R1 |
| XOR with one key is one-to-one | `assert(a1 == a2) by (bit_vector) requires a1 ^ m == a2 ^ m;` | R2 |
| a swizzle undoes itself | `assert(skew_addr(skew_addr(x)) == x) by (bit_vector);` | R2 |
| different keys, different results | `assert(a ^ m1 != a ^ m2) by (bit_vector) requires m1 != m2;` | R3 |
| exec mask matches spec remainder | `assert(p & 15 == p % 16) by (bit_vector);` | R4 |
| no overflow on `(a ^ m) * k` | bound the XOR in the code's own terms first (R1 with `p & 15`) | R5 |
| read `q * 16 + s` back by digits | nothing, once `0 <= s < 16` is known (bound an XOR digit with R1) | W1 |
| one fact per row, two rows | call a one-row lemma twice, then combine | W2 |
| the swizzled offset | `swz_off(r, c, w) = r * 128 + (c ^ (r % 8)) * 16 + w`; bank group `(o / 16) % 8` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
