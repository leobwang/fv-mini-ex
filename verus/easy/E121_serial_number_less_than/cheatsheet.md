# E121 · Serial-number comparison: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `if`/`else`, `u16`/`u32`/`i16`/`i32`/`i64`,
`as` casts, arithmetic in spec code on `int`. E084 (*Wraparound-safe timer comparison*):
`wrapping_sub` and hex literals for powers of two. **New here:** RFC 1982 serial numbers, this
topic's mod-2^32 view of sequence numbers, and turning a `u32` into the signed number with the same
value modulo 2^32: a cast to a signed type is known only when the value fits, so the other half
goes through a wider type first.

- **Sequence numbers (this topic).** A TCP sequence number is a `u32`; adding past `0xFFFF_FFFF`
  wraps to 0. Specs work in `int` modulo 2^32, written `0x1_0000_0000`; half the space, 2^31, is
  `0x8000_0000`. `(b - a) % 0x1_0000_0000` is the forward distance from `a` to `b` around the
  circle, always in `0 .. 2^32` (spec `%` by a positive literal is never negative).
- **RFC 1982 comparison.** `seq_lt(a, b)` ("a is before b") holds when that forward distance is
  strictly between 0 and 2^31. Equal numbers are not before each other, and at distance exactly
  2^31 neither is before the other (the RFC leaves that pair undefined). The comparison is valid
  only when the true distance is under 2^31; later problems in this topic bound windows so that it is.
- **The signed distance.** `r` is congruent to `b - a` modulo 2^32: `(r - (b - a)) % 0x1_0000_0000 == 0`.
  An `i32` lies in `-2^31 .. 2^31`, a range of exactly 2^32 values, so only one `i32` qualifies. Its
  sign is the comparison: `r > 0` when `b` is after `a`, `r < 0` when `b` is before `a` (and at
  distance 2^31, where `r == -2^31`). Linux computes it as `(s32)(seq2 - seq1)`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E121` checks that.
To try an idea on the exercise itself, copy `solution.rs` or your `problem.rs` and run
`tools/check-file <copy>`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied, on `(r - (b - a)) % 0x1_0000_0000 == 0` | the value returned is not known to be congruent to `b - a`; usually a cast whose value is unknown | cast only values that fit (R2), via a wider type for the upper half (R3) |
| note: recommendation not met: value may be out of range of the target type | a cast such as `d as i32` where `d` may not fit. Not an error by itself: the cast's value is then unknown, and a later check fails | the same: make the value fit before the cast |
| possible arithmetic underflow/overflow (on an exec `b - a`) | nothing rules out `b < a`, so the `u32` result may leave its range | `b.wrapping_sub(a)` (R1) |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed check split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the ✔/✘ tree, `old(a)` is the parameter `a` as it was passed in, and Verus writes hex literals in
decimal (`4294967296` is `0x1_0000_0000`).

---

## Part 1 · `seq_diff`

Statement: given two sequence numbers `a`, `b: u32`, return the `i32` `r` congruent to `b - a`
modulo 2^32; then `r > 0` exactly when `seq_lt(a, b)`. Example: from `0xFFFF_FFF0` to `5` the
distance is `21`; from `5` to `0xFFFF_FFF0` it is `-21`.

### The mod-2^32 difference

**R1 · `x.wrapping_sub(y)`** changes the **context**: its result is `(x - y) % 0x1_0000` for `u16`
(`% 0x1_0000_0000` for `u32`), the exact difference reduced into the type's range. So it is `x - y`
when `x >= y`, and `x - y + 0x1_0000` when `x < y`. It adds no overflow goal, unlike an exec
`x - y`. Placeholders: `x y: u16`.

| Experiment | Verifier |
|---|---|
| probe `let bad: u16 = x - y;` | ✗ overflow `let bad: u16 = x - y;` · ✘ `0 <= x - y` |
| off R1 `r = x.wrapping_sub(y);` | ✗ postcondition `r == (x as int - y as int) % 0x1_0000,` |
| probe `assert(x < y ==> r == x as int - y + 0x1_0000);` | ✓ known |

In the exercise, `b.wrapping_sub(a)` is exactly the forward distance `(b - a) % 0x1_0000_0000` that
`seq_lt` tests.

### A cast to a signed type

**R2 · `d as i16` from a `u16`** changes the **context** only when `d` fits in `i16`: then
`s == d` is known. When `d` might not fit, only the range of `s` is known, not its value. In
particular it is **not** known to be `d - 0x1_0000`, the two's-complement reading of the same
bits. The cast raises no error itself, only the note "value may be out of range of the target
type"; the failure appears at the check that needs the value. Placeholders: `d: u16`, `s: i16`.

| Experiment | Verifier |
|---|---|
| off R2 `d < 0x8000,` | ✗ postcondition `s == d,` |
| probe `assert(-0x8000 <= s < 0x8000);` | ✓ known |

The same holds for `u32` to `i32`: `d as i32` is `d` when `d < 0x8000_0000`, and unknown otherwise.

### Widen, then narrow

**R3 · `(d as i32 - 0x1_0000) as i16`** changes the **context**: for `d >= 0x8000`, `s == d - 0x1_0000`
becomes known. The subtraction happens in the wider `i32`, where it cannot overflow, and its result
lies in `-0x8000 .. 0`, which fits in `i16`, so by R2 the final cast's value is known.
Placeholders: `d: u16` with `requires d >= 0x8000`.

| Experiment | Verifier |
|---|---|
| off R3 `s = (d as i32 - 0x1_0000) as i16;` | ✗ postcondition `s == d - 0x1_0000,` |
| probe `s = d as i16;` | ✗ postcondition `s == d - 0x1_0000,` |

The probe is the direct cast of a value that does not fit (R2): the bits are right at run time, but
the verifier does not know the value.

### Worked combinations

**W1 · R2 + R3:** decode a 16-bit field holding a two's-complement number into the `i16` `v` with
the same value modulo 2^16, `(v - raw) % 0x1_0000 == 0`. The lower half `0 .. 0x8000` casts as it is
(R2); the upper half stands for negative numbers and goes through `i32` (R3).

| Experiment | Verifier |
|---|---|
| off W1 `v = raw as i16;` | ✗ postcondition `(v - raw) % 0x1_0000 == 0,` |
| off W1 `v = (raw as i32 - 0x1_0000) as i16;` | ✗ postcondition `(v - raw) % 0x1_0000 == 0,` |
| probe `v = raw as i16;` | ✗ postcondition `(v - raw) % 0x1_0000 == 0,` |

The exercise is R1 followed by W1 at 32 bits: `u32` to `i32`, with `i64` as the wider type and
`0x1_0000_0000` as the modulus. Its second postcondition, `r > 0 <==> seq_lt(a, b)`, then needs
nothing more.

## Traps

- **`a < b` is the wrong comparison.** Across the wrap, `0xFFFF_FFF0` is before `5`. Only the
  wrapped difference (R1) says which is ahead.
- **An exec `b - a` on `u32` overflows** when `b < a`: "possible arithmetic underflow/overflow".
  Use `b.wrapping_sub(a)`.
- **Linux's one-liner `b.wrapping_sub(a) as i32` does not verify as it is** (R2): for differences
  of 2^31 or more the cast's value is unknown, and the congruence clause fails. Either split on the
  half (W1) or state the two's-complement fact with a bit-vector assert before the cast:
  `assert(d >= 0x8000_0000 ==> (d as i32) == d - 0x1_0000_0000) by (bit_vector);` then `d as i32`.
- **`0x1_0000_0000` does not fit in `u32` or `i32`.** Subtract it in `i64` (R3); in a `u32`
  expression (`d - 0x1_0000_0000`) Verus stops with "integer literal out of range U(32)".
- **Strict bounds.** `seq_lt(a, a)` is false (distance 0), and so is `seq_lt` at distance exactly
  2^31, in both directions. Testing `d <= 0x8000_0000` for the lower half sends `d == 2^31` to a
  cast that does not fit, and the congruence clause fails.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the forward distance from `a` to `b` mod 2^32 | `let d = b.wrapping_sub(a);` (`d == (b - a) % 0x1_0000_0000`) | R1 |
| a `u32` that fits in `i32`, as an `i32` | `d as i32` when `d < 0x8000_0000` is known | R2 |
| `d - 2^32` as an `i32`, for `d >= 2^31` | `(d as i64 - 0x1_0000_0000) as i32` | R3 |
| the signed number with the same bits (16-bit) | `if raw < 0x8000 { raw as i16 } else { (raw as i32 - 0x1_0000) as i16 }` | W1 |
| "a is before b" (RFC 1982) | `0 < (b - a) % 0x1_0000_0000 < 0x8000_0000` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
