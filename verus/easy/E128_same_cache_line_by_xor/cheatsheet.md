# E128 · Same cache line by XOR: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `let`, `u32`/`u64`, `spec fn`, and
E112's `assert(F) by (bit_vector) requires A;` (the bit-vector solver proves facts about `&`, `|`,
`>>`, `/`, `%` on fixed-width integers, unfolds spec fns named in `F`, and sees only the assert's
own `requires`). **New here:** `^` (XOR) as a compare of the high bits, a bit-vector fact that is
an equality between two bools ("if and only if"), and the topic's address model: byte addresses
as `u64`, 64-byte cache lines, `line_of(a) = a / 64`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E128` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause; here, the ordinary solver does not know what `^` computes | a `by (bit_vector)` assert that states the link (R1, R2) |
| assertion failed | a plain `assert` about `^` went to the ordinary solver | add `by (bit_vector)` (R1) |
| bitvector assertion not satisfied | the bit-vector solver could not prove the fact from the assert's own `requires`: a `let`-bound name with no `requires` line, or a fact that is false at that width (`<= 0x100` in place of `< 0x100`) | pass the missing `requires` line (R3), or fix the fact (R2) |

In the ✔/✘ tree an equality of bools `A == B` is split into two implications, `A ==>` with `B ✘`
below it and `B ==>` with `A ✘` below it: neither direction is known, so the equality is not either.
`old(x)` is the parameter `x` as it was passed in.

---

## Part 1 · `same_line`

Statement: a cache stores and moves memory in **lines** of 64 bytes. The byte at address `a` lies
in line `line_of(a) = a / 64` (rounded down; in the spec `a as nat / 64`, a `nat` so it reads as
plain arithmetic). The 6 low bits of `a` (bits 5..0) are its offset inside the line, and the
other 58 bits are the line number. Return `r == (line_of(a) == line_of(b))`: true exactly when
`a` and `b` lie in the same line, so an access to `b` hits the line that `a` brought in.
Hardware does not divide: it XORs the two addresses and checks that no bit above bit 5 is set,
`(a ^ b) < 64`. Compute `r` that way. `/` and `%` (and `checked_div`, `checked_rem` and their
`_euclid` forms) are banned in your code: `a / 64 == b / 64` would verify with no proof. Every
problem in this topic fixes its geometry the same way: a literal line size (here 64) in a frozen
spec fn of the address.

### XOR

**R1 · `x ^ y` (bitwise XOR)** changes the **context**, but only through the bit-vector solver.
Bit `i` of `x ^ y` is 1 exactly where `x` and `y` differ, so `x ^ y == 0` exactly when `x == y`.
The ordinary solver does not know what `^` computes. The fact `((x ^ y) == 0) == (x == y)` is an
equality between two bools, which reads "if and only if": one side is true exactly when the other
is. `by (bit_vector)` proves it for every `x` and `y`, and afterwards the ordinary solver has it.
Placeholders: `x y: u32`.

| Experiment | Verifier |
|---|---|
| probe `assert(((x ^ y) == 0) == (x == y));` | ✗ unknown |
| off R1 `assert(((x ^ y) == 0) == (x == y)) by (bit_vector);` | ✗ postcondition `r == (x == y),` · ✘ `old(x) == old(y)` · ✘ `r` |

### Comparing the high bits

**R2 · `(x ^ y) < 0x100`** compares only the high bits, and a bit-vector fact links it to a spec
fn, which changes the **context**. `x ^ y` is below `0x100 = 2^8` exactly when its bits 31..8 are
all 0, that is, when `x` and `y` agree on bits 31..8: the same 256-byte block. The solver unfolds
`same_block` (a mask `x & 0xFFFF_FF00`) inside the fact. It handles `/` by a power of two just as
well, also after `as nat`, which is the shape of the exercise's `line_of`. Placeholders:
`x y: u32`, `same_block(x, y)` is `x & 0xFFFF_FF00 == y & 0xFFFF_FF00`.

| Experiment | Verifier |
|---|---|
| probe `assert(((x ^ y) < 0x100) == same_block(x, y));` | ✗ unknown |
| off R2 `assert(((x ^ y) < 0x100) == same_block(x, y)) by (bit_vector);` | ✗ postcondition `r == same_block(x, y),` · ✘ `same_block(old(x), old(y))` · ✘ `r` |
| probe `assert(((x ^ y) < 0x100) == (x as nat / 0x100 == y as nat / 0x100)) by (bit_vector);` | ✓ known |
| probe `assert(((x ^ y) <= 0x100) == same_block(x, y)) by (bit_vector);` | ✗ unknown |

The last probe is "bitvector assertion not satisfied": the fact is false. `x = 0`, `y = 0x100`
lie in different blocks, but `x ^ y == 0x100`, which is `<= 0x100`.

### Naming the result first

**R3 · a `let`-bound name inside a bit-vector fact** changes the **goal list**. The solver sees
only the fact and the assert's own `requires`, so to it `d` and `r` are arbitrary values, even
though the `let` lines just above say what they are. Each `requires` line (`d == x ^ y`) is first a
goal where the assert stands, which the `let` proves, then a fact for the solver. A fact written
about `x` and `y` themselves, as in R1 and R2, needs no `requires` at all. Placeholders: `x y: u32`,
`d` is `x ^ y`, `r` is `d < 0x100`.

| Experiment | Verifier |
|---|---|
| probe `assert(r == same_block(x, y)) by (bit_vector);` | ✗ unknown |
| off R3 `d == x ^ y,` | ✗ assertion `assert(r == same_block(x, y)) by (bit_vector)` |
| off R3 `r == (d < 0x100),` | ✗ assertion `assert(r == same_block(x, y)) by (bit_vector)` |

All three are "bitvector assertion not satisfied". The probe is the assert with no `requires`.

### Worked combinations

**W1 · R1 + R2 + R3:** `x` and `y` lie in the same 256-byte block but are different bytes. One
XOR, `d = x ^ y`, answers both questions: below `0x100` (same block, R2) and not 0 (different
bytes, R1). The assert names `d` and `r`, so its `requires` says what each one is (R3).

| Experiment | Verifier |
|---|---|
| probe `assert(r == (same_block(x, y) && x != y));` | ✗ unknown |
| off W1 `d == x ^ y,` | ✗ assertion `assert(r == (same_block(x, y) && x != y)) by (bit_vector)` |
| off W1 `r == (d < 0x100 && d != 0),` | ✗ assertion `assert(r == (same_block(x, y) && x != y)) by (bit_vector)` |

The exercise is R2 on `u64` addresses with 64-byte lines: compare with `64`, and use the frozen
`line_of` inside the fact.

## Traps

- **The bound is `< 64`, not `<= 64`** (R2). `a = 0`, `b = 64` are in different lines, but
  `a ^ b == 64`. With `<=` the bit-vector assert fails.
- **The bit-vector solver does not see `let` lines** (R3). If you write `let r = (a ^ b) < 64;`
  and assert something about `r`, add `requires r == ((a ^ b) < 64)`, or state the fact about `a`
  and `b` directly.
- **A plain `assert` about `^` fails** (R1): only `by (bit_vector)` knows what XOR computes.
- **`^` is XOR, not a power.** `2 ^ 6` is 4, not 64; write the line size as the literal `64`.
- **`/` and `%` are banned in your code**, proof code included. Inside the frozen `line_of` they
  are fine, and the bit-vector solver unfolds `line_of` for you.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| "x equals y" from XOR | `assert(((x ^ y) == 0) == (x == y)) by (bit_vector);` | R1 |
| "same 2^k-byte block" from XOR | `(x ^ y) < 0x100` (k = 8), `(a ^ b) < 64` (k = 6) | R2 |
| link the compare to a spec fn | `assert(((x ^ y) < 0x100) == same_block(x, y)) by (bit_vector);` | R2 |
| division by `2^k` inside the fact | `x as nat / 0x100` (the solver handles it) | R2 |
| a fact about a `let` value | `assert(F) by (bit_vector) requires d == x ^ y, r == (d < 0x100);` | R3 |
| two tests from one XOR | `d < 0x100 && d != 0` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
