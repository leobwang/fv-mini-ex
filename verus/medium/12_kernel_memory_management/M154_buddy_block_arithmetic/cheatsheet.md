# M154 · Buddy and parent of a block: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `u64`, `spec fn`, `proof fn`, `proof { }`
blocks in exec code; `assert(F) by (bit_vector) requires A;` (E107); vstd's `pow2` (E051).
**New here:** vstd's bridges between bits and arithmetic: `lemma_u64_pow2_no_overflow` with
`lemma_u64_shl_is_mul` (a shift is a power of two), `lemma_u64_low_bits_mask_is_mod` (a mask is a
`%`), and `lemma_pow2_unfold`; a bit_vector assert with a variable shift, written with the u64
operations `add(..)`/`sub(..)`; a bound that keeps `add(x, m)` from wrapping.

Symbols: `pow2(n)` is vstd's 2^n on `nat`. `low_bits_mask(n)` is vstd's `pow2(n) - 1`, the word whose
`n` low bits are 1. In Rust code `^` is bitwise XOR, `&` AND, `|` OR, `!` NOT (on a `u64`, every bit
flipped), and `x << s` shifts `x` left by `s` bits.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M154` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | the lemma call or bit_vector fact that supplies it |
| precondition not satisfied, pointing at a lemma call | the lemma's `requires` is not known there; the ✘ line says which one (`1 * pow2(s) <= 18446744073709551615` for the shift lemma) | the lemma that gives it first: the no-overflow lemma (R1) |
| requires not satisfied, pointing at a clause after `by (bit_vector) requires` | that fact is not known where the assert stands | establish it first, usually with the mask lemma (R3) |
| bitvector assertion not satisfied | the bit-vector solver cannot prove `F` from the assert's own `requires` (it sees nothing else), or `F` is false on 64-bit words | add the missing fact to the `requires` (R4) |
| possible arithmetic underflow/overflow | an exec `+ -` may leave the u64 range | a bound from a bit_vector assert (R5) |
| `mismatched types`, "expected `u64`, found `int`" (E0308) inside a bit_vector assert | `a - b` or `a + b` in spec code is an `int`, and `&` needs a `u64` | `sub(a, b)`, `add(a, b)` |

In the trees Verus writes the arguments of the function as `old(k)`, `old(b)` (their values at the
start), and `(k + 1) as nat` as `clip(nat, old(k) + 1)`.

---

## Part 1 · `buddy_of`

Statement: for an order `k < 10` and a start frame `b < 2^32` with `aligned(b, k)` (`b % pow2(k) == 0`),
return `r = b ^ (1 << k)`, the other half of the order-`(k+1)` block that holds `b`. The `ensures`
says, in arithmetic: `r < 2^32`; `r` is aligned at `k`; `r != b`, and the two blocks of `2^k` frames do
not overlap; `r == b + 2^k` when `b` is the lower half (`aligned(b, k + 1)`) and `r + 2^k == b`
otherwise; and exactly one of `r`, `b` is the lower half. The last clause together with the two
case clauses makes `buddy_of(buddy_of(b, k), k) == b`: `r` is the lower half exactly when `b` is
not, so the second call takes the other case and subtracts the `2^k` the first one added (or adds
it back).

### A shift is a power of two

**R1 · `lemma_u64_pow2_no_overflow(s as nat);` then `lemma_u64_shl_is_mul(1u64, s);`** change the
**context**: afterwards `1u64 << s == pow2(s)` is known. Outside `by (bit_vector)` a shift means
nothing to the verifier, not even `1u64 << s > 0`. The shift lemma says `x << s == x * pow2(s)` and
requires that the product fits in a `u64`; pow2 has no known values by itself, and the no-overflow
lemma supplies `0 < pow2(s) < u64::MAX`. So the order of the two calls matters. Placeholders: `s: u64`
with `s < 20`, `u = 1u64 << s`.

| Experiment | Verifier |
|---|---|
| probe `assert(u > 0);` | ✗ unknown |
| off R1 `lemma_u64_pow2_no_overflow(s as nat);` | ✗ precondition `lemma_u64_shl_is_mul(1u64, s);` · ✘ `1 * pow2(s) <= 18446744073709551615` |
| off R1 `lemma_u64_shl_is_mul(1u64, s);` | ✗ postcondition `u == pow2(s as nat),` |

**R2 · `lemma_pow2_unfold(n);`** changes the **context**: `pow2(n) == 2 * pow2(n - 1)` for `n > 0`.
`pow2` is defined through vstd's opaque `pow`, so it does not unfold by itself; not even
`pow2(s + 1) > pow2(s)` is known. In the exercise this gives `pow2(k + 1) == 2 * pow2(k)`: the mask of
order `k + 1` is then `2m - 1`. Placeholders: `s: nat`.

| Experiment | Verifier |
|---|---|
| probe `assert(pow2(s + 1) > pow2(s));` | ✗ unknown |
| off R2 `lemma_pow2_unfold(s + 1);` | ✗ postcondition `pow2(s + 1) == 2 * pow2(s),` |

### A mask is a `%`

**R3 · `lemma_u64_low_bits_mask_is_mod(x, n);`** changes the **context**: afterwards
`x & (low_bits_mask(n) as u64) == x % (pow2(n) as u64)` is known. With `m == pow2(n)` known (R1),
`low_bits_mask(n) as u64` is `m - 1`, the same word as `sub(m, 1u64)` inside bit_vector. The lemma
translates both ways: a `%` fact from the spec (`aligned(b, k)` in the `requires`) becomes a mask
fact that a bit_vector assert can take, and a mask fact proved there (`r`'s low bits are 0) becomes
a `%` fact for the `ensures`. Call it once per value and order. Placeholders: `x, s: u64`, the
spec fn `off(x, s) = x % pow2(s)`, `o = x & (u - 1)`.

| Experiment | Verifier |
|---|---|
| probe `assert(o < u);` | ✗ unknown |
| off R3 `lemma_u64_low_bits_mask_is_mod(x, s as nat);` | ✗ postcondition `o == off(x as nat, s as nat),` |

### Bit facts with a variable shift

**R4 · `assert(F) by (bit_vector) requires A;` with a variable shift** changes the **context**: the
bit-vector solver proves `F` about 64-bit words from `A` alone, and afterwards `F` is known. A shift
by a variable (`1u64 << s`) is fine there. Two rules:
- the function's `requires` and earlier facts are **not** visible inside: restate each one you need
  in `A` (here `x & m == 0`);
- inside, write the u64 operations `add(a, b)` and `sub(a, b)` (the machine's wrapping `+` and `-`),
  and put a suffix on every literal (`0u64`, `10u64`). `a - b` in spec code is an `int`.

Several facts can share one assert, joined with `&&`, and case facts are written with `==>`.
Placeholders: `x, s, m: u64` with `m == 1u64 << s`; setting a clear bit with `|` adds `2^s`.

| Experiment | Verifier |
|---|---|
| probe `assert(x \| m == add(x, m)) by (bit_vector);` | ✗ unknown |
| off R4 `assert(x \| m == add(x, m)) by (bit_vector) requires m == 1u64 << s, x & m == 0u64;` | ✗ postcondition `x \| m == add(x, m),` |

The probe is the same assert without its `requires`: false for some `x`, so "bitvector assertion not
satisfied".

**R5 · a bound on the shifted word, `assert(m <= 0x8_0000u64) by (bit_vector) requires m == 1u64 << s, s < 20u64;`**
changes the **context**. Outside bit_vector, `add(x, m)` is `x + m` only when the verifier knows the
sum fits in a `u64`, and nothing bounds `m` until then: R1 gives only `pow2(s) < u64::MAX`. With
`x < 2^32` and the bound, `add(x, m) == x + m` follows. The same bound rules out overflow on an exec
`x + m`. In the exercise the bound is `m <= 512u64` (from `k < 10u64`), and it also turns
`add(m, m)` into `2m`, which the order-`(k+1)` mask needs. Placeholders: as in R4, with
`x < 0x1_0000_0000`.

| Experiment | Verifier |
|---|---|
| off R5 `assert(m <= 0x8_0000u64) by (bit_vector) requires m == 1u64 << s, s < 20u64;` | ✗ postcondition `x \| m == x + m,` |

### Worked combinations

**W1 · R1 + R3 + R4 + R5:** if `x` starts a chunk of `2^s` bytes (`off(x, s) == 0`), so does `x + 2^s`.
This is the round trip the exercise makes for every alignment clause: the spec fact becomes a mask
fact (R3 at `x`), the bit-vector solver proves the mask fact for the result (R4), and R3 at `y`
turns it back into `off(y, s) == 0`. R1 ties `m` to `pow2(s)`; R5's bound makes the exec `x + m`
safe. The mask lemma at `x` carries no step mark: without it Verus says "requires not satisfied"
on `x & sub(m, 1u64) == 0u64` in the bit_vector assert's `requires`.

| Experiment | Verifier |
|---|---|
| off W1 `assert(m <= 0x8_0000u64) by (bit_vector) requires m == 1u64 << s, s < 20u64;` | ✗ overflow `let y: u64 = x + m;` · ✘ `x + m < 18446744073709551616` |
| probe `assert(off(y as nat, s as nat) == 0);` | ✗ unknown |
| off W1 `assert(y & sub(m, 1u64) == 0u64) by (bit_vector) requires m == 1u64 << s, s < 20u64, x & sub(m, 1u64) == 0u64, y == add(x, m);` | ✗ postcondition `off(y as nat, s as nat) == 0,` · ✘ `off(y, old(s)) == 0` |
| off W1 `lemma_u64_low_bits_mask_is_mod(y, s as nat);` | ✗ postcondition `off(y as nat, s as nat) == 0,` · ✘ `off(y, old(s)) == 0` |

The exercise adds what W1 does not show: XOR instead of `+`, and the case split on "is `b` the lower
half", that is on `b`'s `k + 1` low bits. That needs the mask lemma at order `k + 1` too, with R2 for
`pow2(k + 1) == 2 * pow2(k)`, so that the order-`(k+1)` mask is `sub(add(m, m), 1u64)` inside
bit_vector. The case facts go into the bit_vector conclusion as `==>` clauses.

## Part 2 · `parent_of`

Statement: under the same `requires`, return `p = b & !(1 << k)`, `b` with the bit of order `k`
cleared: the start of the order-`(k+1)` block that holds `(b, k)`. The `ensures` says `p` is aligned
at `k + 1`, the block `[b, b + 2^k)` lies inside `[p, p + 2^(k+1))`, and `p == b` when `b` is the lower
half, `p + 2^k == b` (the buddy) otherwise: `p` is the lower of `b` and its buddy.

No new entry. The same bridges as `buddy_of` (R1, R2, R3 at `(b, k)` and `(b, k + 1)`), one bit_vector
assert about `p` from `p == b & !m` (R4) with the bound on `m` (R5), and R3 at `(p, k + 1)` for the
first clause. `p <= b` belongs in that assert's conclusion too: the case `add(p, m) == b` alone does
not rule out a wrapped sum. The containment clause then needs no step of its own: it follows from the
two cases and `pow2(k + 1) == 2 * pow2(k)`.

## Traps

- **Bits mean nothing outside `by (bit_vector)`.** `1u64 << k`, `b ^ m`, `b & !m` are unknown words
  until a lemma (R1, R3) or a bit_vector assert (R4) says something about them.
- **The shift lemma needs the no-overflow lemma first** (R1), or it fails with "precondition not
  satisfied" on its `requires` `1 * pow2(k) <= u64::MAX`.
- **The bit-vector solver sees only its own `requires`** (R4). `aligned(b, k)` from the function's
  `requires` must reach it as a mask fact, `b & sub(m, 1u64) == 0u64`, via the mask lemma (R3).
  Forgetting the lemma gives "requires not satisfied" on that clause.
- **`(1u64 << k) - 1` is an `int` in spec code**: inside a bit_vector assert it is E0308 "mismatched
  types, expected `u64`, found `int`". Write `sub(1u64 << k, 1u64)` or `sub(m, 1u64)`, and
  `add(m, m)` for `2m`.
- **`add(b, m)` wraps.** Without a bound on `m` in the bit_vector conclusion (R5), a fact
  `r == add(b, m)` never becomes `r == b + pow2(k)` and the clauses comparing `r` with `b` fail.
- **`k + 1` on a `u64` is an `int` in spec code.** Pass `(k + 1) as nat` to `pow2`, to
  `lemma_pow2_unfold` and to the mask lemma; the tree prints it as `clip(nat, old(k) + 1)`.
- **Suffix every literal inside a bit_vector assert** (`10u64`, `0u64`, `0x1_0000_0000u64`).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| `1u64 << k == pow2(k)` | `lemma_u64_pow2_no_overflow(k as nat); lemma_u64_shl_is_mul(1u64, k);` | R1 |
| `pow2(k + 1) == 2 * pow2(k)` | `lemma_pow2_unfold((k + 1) as nat);` | R2 |
| a `%` fact as a mask fact, or back | `lemma_u64_low_bits_mask_is_mod(x, n);` gives `x & (low_bits_mask(n) as u64) == x % (pow2(n) as u64)` | R3 |
| the mask of order `k`, `k + 1` inside bit_vector | `sub(m, 1u64)`, `sub(add(m, m), 1u64)` with `m == 1u64 << k` | R3 R4 |
| bit facts about `b ^ m`, `b & !m` | `assert(F1 && (c ==> F2)) by (bit_vector) requires m == 1u64 << k, k < 10u64, …;` | R4 |
| `add(b, m)` read as `b + m` | put `m <= 512u64` in the bit_vector conclusion | R5 |
| spec → bits → spec | R3 at the input, one bit_vector assert, R3 at the result | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
