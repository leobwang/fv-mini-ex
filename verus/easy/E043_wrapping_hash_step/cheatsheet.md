# E043 · Wrapping hash step: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `u8`/`u16`/`u32`, arithmetic in spec code
on `int`. E005 (*Saturating add*): an exec `+` or `-` adds an overflow goal. **New here:** the
wrapping methods `wrapping_mul` and `wrapping_add`, whose results the verifier knows modulo the
type's range (`0x1_0000` for `u16`, `0x1_0000_0000` for `u32`); widening casts; hex literals such
as `0x1_0000_0000` (2^32) in specs.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E043` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| possible arithmetic underflow/overflow (on an exec `x * y` or `x + y`) | nothing in the context rules out the result leaving the type's range | when wrapping is what you want, `x.wrapping_mul(y)` / `x.wrapping_add(y)` (R1, R3) |
| postcondition not satisfied (`failed this postcondition` under the `ensures` clause) | the value returned is not known to be the one the clause describes | the operation that produces it, with a known result (R1, R2, R3) |
| error[E0308]: mismatched types, expected `u32`, found `u8` | a Rust type error, before any verification: a wrapping method takes an argument of its own type | widen the argument first, `c as u32` (R2) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed check split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the ✔/✘ tree, `old(x)` is the parameter `x` as it was passed in, and Verus writes an overflow
check on `u16` as `x * 3 < 65536`. In a tree for exec code, `clip(u32, e)` is `e` cut to the `u32`
range, and `tmp%` is a temporary Verus introduces for the result of an inner method call, such as
the `h.wrapping_mul(31)` in `h.wrapping_mul(31) + c as u32`.

---

## Part 1 · `hash_step`

Statement: for a 32-bit hash `h: u32` and a byte `c: u8`, return `h * 31 + c` modulo
2^32 (`0x1_0000_0000`), reduced after the multiplication and again after the addition. In the
`ensures`, `h as int * 31` is the exact product, so the two `%` are real reductions.

### Wrapping multiplication

**R1 · `x.wrapping_mul(y)`** changes the **context**: its result `r` is known to be the exact
product reduced modulo the type's range, `r == (x as int * y) % 0x1_0000` for `u16` (`0x1_0000_0000`
for `u32`). It adds no overflow goal, unlike an exec `x * y`. In spec code `x as int * 3` is
the exact mathematical product and never wraps. Placeholders: `x: u16`, multiplier `3`.

| Experiment | Verifier |
|---|---|
| probe `let bad: u16 = x * 3;` | ✗ overflow `let bad: u16 = x * 3;` · ✘ `x * 3 < 65536` |
| off R1 `r = x.wrapping_mul(3);` | ✗ postcondition `r == (x as int * 3) % 0x1_0000,` |
| probe `assert(r == x * 3);` | ✗ unknown |
| probe `assert(x as int * 3 <= 0x2_FFFD);` | ✓ known |

`r == x * 3` is unknown because it is false for `x > 21845`: the product wraps. The last probe shows
that the spec product is not cut to 16 bits (`0x2_FFFD = 3 * 0xFFFF`).

### Widening the byte

**R2 · a widening cast `b as u16`** (from the smaller `u8`) changes the **context**: `w == b`
exactly, since every `u8` fits in a `u16`, so `w <= 255` is known too. The wrapping methods take an
argument of their own type, so a byte is widened before it is combined with a wider word.
Placeholders: `b: u8`, `w: u16`.

| Experiment | Verifier |
|---|---|
| off R2 `w = b as u16;` | ✗ postcondition `w == b,` |
| probe `assert(w <= 255);` | ✓ known |

### Wrapping addition

**R3 · `x.wrapping_add(y)`** changes the **context** like R1: `r` is `x + y` when that fits, and
`x + y - 0x1_0000` when it does not. That is `(x as int + y) % 0x1_0000`, and the verifier sees the two agree
by itself. It adds no overflow goal. Placeholders: `x, y: u16`.

| Experiment | Verifier |
|---|---|
| probe `let bad: u16 = x + y;` | ✗ overflow `let bad: u16 = x + y;` · ✘ `x + y < 65536` |
| off R3 `r = x.wrapping_add(y);` | ✗ postcondition `r == (x as int + y as int) % 0x1_0000,` |
| probe `assert(x + y <= 0xFFFF ==> r == x + y);` | ✓ known |
| probe `assert(r == x + y);` | ✗ unknown |
| probe `assert(x == 0xFFFF && y == 1 ==> r == 0);` | ✓ known |

The exercise chains the three: a wrapping multiplication (R1) whose result is a `u32` with a known
value, then a wrapping addition (R3) of the widened byte (R2). Nothing more is needed between them.

## Traps

- **An exec `h * 31` overflows for large `h`**, and so does an exec `+` after a wrapping
  multiplication: the overflow goal is checked on every plain `*` and `+`. Use the wrapping methods
  for both operations.
- **`h.wrapping_add(c)` with `c: u8` is a Rust type error**, not a verification error: the method
  takes a `u32`. Widen with `c as u32` (R2); widening is always exact.
- **In specs, `h as int * 31` is an exact product** (R1's last probe), so the spec's `% 0x1_0000_0000`
  is a real reduction, and `0x1_0000_0000` is 2^32, one more than `u32::MAX`.
- **`^` is XOR, not a power.** In Verus, `2^16` is the bitwise XOR of 2 and 16, and on `int` it
  does not even type-check (`no method named spec_bitxor found for struct int`). Write powers of two
  as hex literals: `0x1_0000` (2^16), `0x1_0000_0000` (2^32).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a product that wraps instead of overflowing | `x.wrapping_mul(y)` | R1 |
| what the verifier knows about it | `r == (x as int * y) % 0x1_0000_0000` for `u32` | R1 |
| the exact product in a spec | `x as int * y` | R1 |
| a byte as a `u32` | `c as u32` (exact: `c as u32 == c`, `<= 255`) | R2 |
| a sum that wraps instead of overflowing | `x.wrapping_add(y)` | R3 |
| what the verifier knows about it | `r == (x as int + y) % 0x1_0000_0000` for `u32`; `r == x + y` when it fits | R3 |
| 2^32 / 2^16 in a spec | `0x1_0000_0000` / `0x1_0000` | R1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
