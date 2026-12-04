# E109 · UTF-8 encode one scalar: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: exec `fn` with `requires`/`ensures`, `u32`, `Vec` and its view `v@`,
`spec fn`. E015 (`Vec::new`, `push`), E029 (`assert(F) by (bit_vector)`), E044 (an exec narrowing
cast `x as u8` is known only when `x` fits). **New here:** writing code against a frozen standard
spec that is a chain of `if` arms, each a `seq![…]`; why two casts of equal values need no bound;
bridging shifts, masks and `|` to the spec's `/` and `%` with one `by (bit_vector)` assert whose
`requires` carries the bound.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E109` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied on `r@ == utf8(c)`, with the tree `r.view() =~= utf8(old(c))` and `datatype is opaque here` | in some branch, the pushed bytes are not known to be that arm of `utf8`: a byte missing or out of order, or a byte whose value is not known to equal the spec's | push the arm's bytes in order (R4); bridge shifts and masks with a bit_vector assert (R2) |
| bitvector assertion not satisfied | the bit-vector solver could not prove the equation from the assert's own `requires`: here, the bound is missing and the bits overlap | add the branch's bound as `requires` on the assert (R3) |
| assertion failed (a plain `assert(x >> 8 == x / 256);`) | outside `by (bit_vector)`, `>>`, `&` and `\|` have no arithmetic meaning | `by (bit_vector)` (R2) |
| note: recommendation not met: value may be out of range of the target type | a narrowing cast whose operand is not known to fit; its value is unknown. Printed only beside a real error | a bound that makes it fit (R1), or compare it with a cast of an equal value |

In the tree, `old(c)` is the argument `c` as passed in, and `r.view()` is `r@`.

---

## Part 1 · `utf8_encode`

Statement: a **Unicode scalar value** is a code point `c <= 0x10FFFF` that is not a **surrogate**
(`0xD800..=0xDFFF`, the range UTF-16 reserves for its pairs): that is `is_scalar(c)`. UTF-8
(RFC 3629, shortest form only) writes it as `utf8(c)`:

| range of `c` | bytes |
|---|---|
| `c < 0x80` | `c` |
| `c < 0x800` | `0xC0 + c / 64`, `0x80 + c % 64` |
| `c < 0x1_0000` | `0xE0 + c / 4096`, `0x80 + (c / 64) % 64`, `0x80 + c % 64` |
| otherwise | `0xF0 + c / 262144`, `0x80 + (c / 4096) % 64`, `0x80 + (c / 64) % 64`, `0x80 + c % 64` |

`64 = 2^6`, `4096 = 2^12`, `262144 = 2^18`: each continuation byte carries 6 bits of `c`, and the
lead byte the rest. Return `r: Vec<u8>` with `r@ == utf8(c)`. The given lemma `utf8_check_value`
proves the standard's example `utf8(0x20AC) == [0xE2, 0x82, 0xAC]` (the euro sign) by computation.

### Casts

**R1 · a narrowing cast `e as u8`** changes the **context**: when `e < 256` is known,
`e as u8 == e` is known; otherwise its value is unknown (not even `e % 256`). Two casts of values
known to be equal are equal, with no bound at all. That is all a spec written as `(…) as u8` asks
of the code: compute the same value, then cast it. Placeholders: `x: u32`, the byte `b: u8`.

| Experiment | Verifier |
|---|---|
| off R1 `x < 0x1_0000,` | ✗ postcondition `b == x / 256` |
| probe `assert((x % 256) as u8 == x % 256);` | ✓ known |

The probe needs no `requires`: `x % 256 < 256` always holds.

### Shifts and masks

**R2 · `assert(e1 == e2) by (bit_vector);`** changes the **goal**: exec `>>`, `&` and `|` have no
arithmetic meaning on their own, so `x >> 8 == x / 256` is not known. The bit-vector solver proves
the equation at the fixed width (`u32`), and afterwards it is known. The `ensures` casts `x / 256`,
the code casts `x >> 8`; once those are equal, so are the casts (R1). Placeholders: `x: u32`.

| Experiment | Verifier |
|---|---|
| probe `assert(x >> 8 == x / 256);` | ✗ unknown |
| off R2 `assert(x >> 8 == x / 256) by (bit_vector);` | ✗ postcondition `b == (x / 256) as u8` |

**R3 · `requires A` on a bit_vector assert** changes the **goal list**: `A` becomes a goal at that
point, proved from the context as usual, and the bit-vector solver then proves `F` from `A` alone.
It sees neither the function's `requires` nor the branch it is in. OR-ing a prefix onto `x` equals
adding it only when their bits do not overlap, which takes a bound on `x`. Placeholders: `x: u32`
with `x < 0x400` (10 bits; `0xDC00` has no bit below bit 10).

| Experiment | Verifier |
|---|---|
| probe `assert((0xDC00 \| x) == 0xDC00 + x) by (bit_vector);` | ✗ assertion `assert((0xDC00 \| x) == 0xDC00 + x) by (bit_vector);` |
| off R3 `assert((0xDC00 \| x) == 0xDC00 + x) by (bit_vector) requires x < 0x400;` | ✗ postcondition `y == 0xDC00 + x` |

The probe fails with "bitvector assertion not satisfied", although `x < 0x400` is a `requires` of
the function.

### Following the spec's arms

**R4 · an `if` / `else` against a spec fn with the same `if`** changes the **context**: each branch
knows its condition (and that the earlier conditions failed), so there the spec fn is the arm with
the same condition. That arm is a `seq![…]`, and `r@ == …` in the `ensures` is checked element by
element and on the length: push exactly that arm's values, in order. Placeholders: the guide's
`utf16(c)` (UTF-16, RFC 2781: one 16-bit unit below `0x1_0000`, else two surrogates
`0xD800 + v / 1024` and `0xDC00 + v % 1024` with `v = c - 0x1_0000`), `r: Vec<u16>`.

| Experiment | Verifier |
|---|---|
| probe `assert(utf16(c).len() == 1);` | ✗ unknown |
| probe `assert(utf16(c) == seq![c as u16]);` | ✓ known |
| off R4 `r.push(c as u16);` | ✗ postcondition `r@ == utf16(c)` |
| off R4 `r.push((0xDC00 + v % 1024) as u16);` | ✗ postcondition `r@ == utf16(c)` |

The first probe sits before the `if`, the second inside the first branch: the same spec fn is
unknown before the split and a concrete `seq![…]` inside it.

### Worked combination

**W1 · R1 + R2 + R3 + R4:** UTF-16 with shifts and masks, as real encoders write it. The branches
and pushes are R4's. The units are casts of `0xD800 | (v >> 10)` and `0xDC00 | (v & 0x3FF)`, so
one bit_vector assert in the surrogate branch equates them with `utf16`'s `/` and `%` values (R2),
the casts then agree (R1), and its `requires` carries the bound `v < 2^20`, which the context
gets from `c <= 0x10FFFF` (R3).

| Experiment | Verifier |
|---|---|
| probe `assert(v < 0x10_0000);` | ✓ known |
| off W1 `assert((0xD800 \| (v >> 10)) == 0xD800 + v / 1024 && (0xDC00 \| (v & 0x3FF)) == 0xDC00 + v % 1024) by (bit_vector) requires v < 0x10_0000;` | ✗ postcondition `r@ == utf16(c)` |

The exercise is the same shape with four arms instead of two: one assert per multi-byte branch,
each with its branch's bound (`c < 0x800`, `c < 0x1_0000`, and `c <= 0x10FFFF` from `is_scalar`
in the last).

## Traps

- **Copying the spec verbatim needs no proof.** Pushing `(0xC0 + c / 64) as u8` exactly as `utf8`
  writes it verifies with no assert: both sides are the same term. Shifts and masks cost one
  bit_vector assert per branch (R2).
- **`|` is `+` only on disjoint bits.** `0xF0 | (c >> 18)` equals `0xF0 + c / 262144` only when
  `c >> 18 < 16`, which is the `0x10FFFF` bound from `is_scalar`. Without it in the assert's
  `requires`: "bitvector assertion not satisfied" (R3).
- **The bit-vector solver sees only its own `requires`,** not the branch condition you are in.
  Restate the bound in each assert (R3).
- **A narrowing cast of an arbitrary value is unknown,** not `% 256` (R1). The exercise never
  needs that: compare casts of equal values instead.
- **Byte order is lead byte first.** `r@ == utf8(c)` compares element by element; pushing the
  continuation bytes first fails the postcondition (R4).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a cast whose value is known | bound the operand below 256 first, or compare with a cast of an equal value | R1 |
| relate `>>` / `&` to `/` / `%` | `assert(x >> 6 == x / 64 && x & 0x3F == x % 64) by (bit_vector);` | R2 |
| `prefix \| y` as `prefix + y` | `assert((P \| y) == P + y) by (bit_vector) requires y < B;` (B: below P's lowest bit) | R3 |
| code against a spec `if` chain | the same `if` / `else if` conditions, push the arm's `seq![…]` values in order | R4 |
| UTF-8 cut points | `0x80`, `0x800`, `0x1_0000`; lead prefixes `0xC0`, `0xE0`, `0xF0`; continuation `0x80 \| 6 bits` | |
| scalar bound | `c <= 0x10FFFF`, surrogates `0xD800..=0xDFFF` excluded | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
