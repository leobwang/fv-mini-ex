# M240 · Bounds-checked ITCH Add Order decode: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `if`/`else`, `u8`/`u32`/`usize`, slices
and their view `s@`, `Seq`, `spec fn`, `proof fn`, `Option`, structs and enums. **New here:** a
bounds check that cannot overflow `usize`, byte checks by early return, big-endian assembly by
multiplication (or by shifts with `by (bit_vector)`), `reveal_with_fuel`, reading a spec about
`s@.subrange(off, ..)` as `s[off + k]`.

**The wire format (frozen):** a reduced ITCH 5.0 Add Order, 14 bytes, every number big-endian
(most significant byte first). `[a..b)` means bytes `a` to `b - 1`.

| Bytes | Field | Values |
|---|---|---|
| `[0]` | message type | `b'A'` (0x41) |
| `[1..5)` | `order_ref` | u32, the exchange's order reference number |
| `[5]` | `side` | `b'B'` (0x42) Buy, `b'S'` (0x53) Sell |
| `[6..10)` | `shares` | u32, the order size in shares |
| `[10..14)` | `price` | u32, a whole number of price units (in real ITCH one unit is $0.0001) |

The real message is 36 bytes: it also has a stock locate code, a tracking number, a 6-byte
timestamp, an 8-byte stock symbol, and an 8-byte order ref (4 bytes here). The rest are left out.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M240` checks that.
To try a step of the exercise on its own, copy the file and run `tools/check-file <copy>`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| possible arithmetic underflow/overflow, ✘ `off + 14 < 4294967296`, ✘ `off + 14 < 18446744073709551616` | an exec `usize` addition in a bounds check may wrap | test `off > buf.len()` first, then compare `buf.len() - off` (R1) |
| possible arithmetic underflow/overflow, ✘ `0 <= tmp% - off` | `buf.len() - off` is computed where `off <= buf.len()` is not known | put `off > buf.len()` to the left of `\|\|` (R1) |
| precondition not satisfied (`index in bounds for this access`), ✘ `tmp% < (length(buf))` | a slice read `buf[i]` where `i < buf.len()` is not known | the bounds check above it (R1) |
| possible arithmetic underflow/overflow, ✘ `b0 * 2 < 256` | a `u8` multiplied before it was widened | widen first: `(b0 as u32) * …` (R3) |
| postcondition not satisfied, ✘ `spec_decode(..) is Some` | the code returned `Some` where the spec may give `None` | a missing or too loose byte check (R2) |
| postcondition not satisfied, ✘ `spec_decode(..) is None` | the code returned `None` where the spec may give `Some` | a byte check or bounds check that is too strict (R2, R1), or a missing `Some(..)` |
| postcondition not satisfied, ✘ `r.0.price =~= spec_decode(..).0.price` | the variant is right, but the verifier could not show that field equal | the spec fn under that field does not unfold far enough: `reveal_with_fuel` (R5) |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees Verus writes `r->0` as `r.0`, `old(off)` for the argument `off`, and the equality of
two `Option`s as `=~=`: first the variant (`is Some`), then the payload field by field.

---

## Part 1 · `decode_add_order`

Statement: `decode_add_order(buf, off)` returns `spec_decode(buf@.subrange(off, buf.len()))`, the
decoded message that starts at byte `off`, and `None` when `off` is past the end. `spec_decode`
gives `Some` exactly when at least 14 bytes remain, byte 0 is `b'A'` and byte 5 is `b'B'` or `b'S'`.
Each u32 field is `be` of its 4 bytes, where `be(s)` peels off the last byte:
`be(s) == be(s.drop_last()) * 256 + s.last()`.

### The bounds check

**R1 · `if at > p.len() || p.len() - at < 3 { return None; }`** changes the **goal list**. In exec
code `at + 3` is a `usize` addition with an overflow goal of its own, which nothing proves for an
arbitrary `at`. `p.len() - at` has an underflow goal. `||` evaluates its right side knowing that the
left side was false, so `p.len() - at` is computed only when `at <= p.len()`. After the line,
`at + 3 <= p.len()` is known (in spec arithmetic, on `int`), and every read `p[at + k]` with
`k < 3` is in bounds. Placeholders: `p: &[u8]`, `at: usize`, the length 3 (14 in the exercise).

| Experiment | Verifier |
|---|---|
| probe `if at + 3 > p.len() { return None; }` | ✗ overflow `if at + 3 > p.len()` · ✘ `at + 3 < 4294967296` · ✘ `at + 3 < 18446744073709551616` |
| probe `if p.len() - at < 3 \|\| at > p.len() { return None; }` | ✗ overflow `p.len() - at < 3` · ✘ `0 <= tmp% - at` |
| off R1 `if at > p.len() \|\| p.len() - at < 3 { return None; }` | ✗ precondition `Some(p[at + 2])` · ✗ overflow `Some(p[at + 2])` · ✘ `tmp% < (length(p))` |

The two `✘` lines of the first probe are Verus checking both possible sizes of `usize` (32 and 64
bits). Without the step, `at + 2` itself may overflow, and the read may be out of bounds.

### Bytes the spec rejects

**R2 · `if c { return None; }`** changes the **context**: the code after it knows `!c`. A
`Some(..)` built after the check is right only for the values the check let through, so a byte the
spec rejects must reach a `return None`. Placeholders: the byte `b: u8`, accepted values `b'U'` and
`b'D'` (`b'A'`, and `b'B'`/`b'S'`, in the exercise).

| Experiment | Verifier |
|---|---|
| off R2 `if b != b'U' && b != b'D' { return None; }` | ✗ postcondition `r == (if b == b'U'` · ✘ `is Some` |

The tree says the spec value `is Some` was not proved: the function returned `Some` for a byte the
spec maps to `None`.

### Assembling a u32 from bytes

**R3 · `(b0 as u32) * 65536 + (b1 as u32) * 256 + b2 as u32`** changes the **goal list**: every exec
`*` and `+` adds an overflow goal. Widen each byte first. A `u8` is below 256, so
`(b0 as u32) * 65536` is below `2^24`, and the sum fits. These are linear facts (a variable times a
literal), so the verifier proves them alone. Multiplying before widening is a `u8` multiplication,
with a `u8` overflow goal. In Rust `b as u32 * k` already means `(b as u32) * k`. Placeholders:
three bytes `b0 b1 b2: u8` (four in the exercise, with weights `0x100_0000`, `0x1_0000`, `0x100`,
`1`).

| Experiment | Verifier |
|---|---|
| probe `let bad: u32 = (b0 * 2) as u32;` | ✗ overflow `let bad: u32 = (b0 * 2) as u32;` · ✘ `b0 * 2 < 256` |

**R4 · `assert(F) by (bit_vector) requires A;`** (the shift route) changes the **goal**, then the
**context**. `((b0 as u32) << 8u32) | (b1 as u32)` has no arithmetic meaning for the verifier: `<<`
and `|` are bit operations, so `v == b0 * 256 + b1` is not known. The bit-vector solver proves `F`
from `A` alone (no other fact is visible), and afterwards `F` is known. Placeholders: `b0 b1: u8`,
`v: u32`. The exercise does not need this route; it is here for code written with shifts.

| Experiment | Verifier |
|---|---|
| off R4 `assert(v == (b0 as u32) * 256 + (b1 as u32)) by (bit_vector) requires v == ((b0 as u32) << 8u32) \| (b1 as u32);` | ✗ postcondition `v == b0 * 256 + b1` |

### Unfolding the spec fn far enough

**R5 · `reveal_with_fuel(f, k);`** changes the **context**: from this line on, the recursive spec fn
`f` unfolds up to `k` levels instead of 1. `dec` of 3 digits is 3 levels above `dec` of no digits,
and the value of that last one (0) is one more unfolding: fuel 4. With the default fuel the verifier
knows only the first level, `dec(s) == dec(s.drop_last()) * 10 + s[2]`. In exec code the line may
stand on its own or in a `proof { }` block; either way its fuel lasts past that block to the end of
the enclosing one (the function body, at top level). Placeholders:
`s: Seq<u8>` of length 3 (4 bytes in the exercise, so fuel 5).

| Experiment | Verifier |
|---|---|
| probe `assert(dec(s) == dec(s.drop_last()) * 10 + s[2]);` | ✓ known |
| probe `assert(dec(s) == s[0] * 100 + s[1] * 10 + s[2]);` | ✗ unknown |
| off R5 `reveal_with_fuel(dec, 4);` | ✗ postcondition `dec(s) == s[0] * 100 + s[1] * 10 + s[2]` |

### The bytes from offset `off` on

**R6 · `s.subrange(a, b)`** is known element by element in the **context**: its length is `b - a`,
and `s.subrange(a, b)[k] == s[a + k]`. So a spec about the bytes from offset `at` on,
`p@.subrange(at, p.len())`, is read in exec code as `p[at + k]`, with nothing to write. A subrange
of a subrange compared with `==` in an `assert` is compared element by element, so it is known too.
Placeholders: `s: Seq<u8>`, `a: int` with `a + 3 <= s.len()`.

| Experiment | Verifier |
|---|---|
| probe `assert(s.subrange(a, s.len() as int).len() == s.len() - a);` | ✓ known |
| probe `assert(s.subrange(a, s.len() as int).subrange(1, 3) == s.subrange(a + 1, a + 3));` | ✓ known |

### Worked combination

**W1 · R1 + R2 + R3 + R5 + R6:** decode the `Tick` (a direction byte `b'U'`/`b'D'`, then a size in 3
base-10 digits) that starts at byte `at` of `p`. Bounds check (R1), direction byte (R2), the size
from three bytes (R3), then fuel for `dec` (R5), so the verifier connects
`dec(p@.subrange(at, ..).subrange(1, 4))` with `p[at + 1]`, `p[at + 2]`, `p[at + 3]` (R6).

| Experiment | Verifier |
|---|---|
| off W1 `if at > p.len() \|\| p.len() - at < 4 { return None; }` | ✗ precondition `p[at]` · ✗ precondition `p[at + 2]` · ✘ `tmp% < (length(p))` |
| off W1 `if p[at] != b'U' && p[at] != b'D' { return None; }` | ✗ postcondition `r == spec_tick(` · ✘ `is Some` |
| off W1 `proof { reveal_with_fuel(dec, 4); }` | ✗ postcondition `r == spec_tick(` · ✘ `r.0.size =~=` |

The last row is the exercise's main checkpoint in small: the variant and `up` are right, and only the
field built from `dec` is `✘`.

## Traps

- **`off + 14 > buf.len()` can overflow `usize`** (R1). Verus reports it even though no real buffer
  is that long. Write `off > buf.len() || buf.len() - off < 14`, in that order.
- **The ensures is an equality with `spec_decode`**, so returning `None` everywhere fails, and so does
  accepting a bad byte. An unknown type byte or side byte must give `None` (R2).
- **Widen before multiplying** (R3): `(buf[i] * 16) as u32` is a `u8` product.
- **`be` unfolds one level by default** (R5). Without fuel the variant and `side` are proved and the
  three numeric fields are not. Fuel 4 is one short: `be` of 4 bytes needs 5.
- **Fuel holds only on the paths that ran it.** Revealed only in the `Side::Buy` arm of `let side =
  if …`, it is missing on the `Side::Sell` path, and the three fields fail as if there were no fuel.
  (In both arms it works.) Put `reveal_with_fuel` at the top level of the function body, anywhere
  before the final `Some(..)` (before the first check works too).
- **`subrange` takes `int`**: write `buf@.subrange(off as int, buf.len() as int)` in spec code.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| at least `n` bytes from `off`, no overflow | `if off > buf.len() \|\| buf.len() - off < n { return None; }` | R1 |
| reject a byte | `if buf[off] != b'A' { return None; }` | R2 |
| an enum from a byte, or `None` | `let side = if b == b'B' { Side::Buy } else if b == b'S' { Side::Sell } else { return None; };` | R2 |
| a big-endian u32 from 4 bytes | `(b0 as u32) * 0x100_0000 + (b1 as u32) * 0x1_0000 + (b2 as u32) * 0x100 + b3 as u32` | R3 |
| a shift result as arithmetic | `assert(v == (b0 as u32) * 256 + (b1 as u32)) by (bit_vector) requires v == ((b0 as u32) << 8u32) \| (b1 as u32);` | R4 |
| unfold a recursive spec fn `k - 1` levels deep | `proof { reveal_with_fuel(f, k); }` | R5 |
| the `k`-th byte from offset `off` | `buf@.subrange(off as int, buf.len() as int)[k] == buf@[off + k]` (automatic) | R6 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
