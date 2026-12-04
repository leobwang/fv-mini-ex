# M141 · RISC-V B- and J-type immediates: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` and `proof fn` with `requires`/`ensures`, `spec fn`, `u16`/`u32`;
E111's `assert(F) by (bit_vector) requires A;`, where every wire and every `let` name `F` depends on
is restated in `A`; E112's `signed(x: u32) -> int` and its arithmetic-shift trick on `w as i32`
(an `i32` shifted right copies its sign bit into the bits shifted in).
**New here:** int-valued spec fns (`as int`, `+`, `*` by a literal, `if`) inside a bit-vector
fact, so a whole clause that weighs bit fields as numbers is one fact; one fact per field to find
a wrong piece; copying the fn's `requires` into the fact's `requires`, `signed()` included.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M141` checks that.
To try a step of the exercise, copy `problem.rs` and run `tools/check-file <copy>` on the copy.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | no bit-vector fact gives that clause: the ordinary solver knows nothing about `>>`, `&`, `\|` or a cast that does not fit | one `by (bit_vector)` fact that is the clause itself (R1) |
| assertion failed | a plain `assert` about shifts and masks went to the ordinary solver | add `by (bit_vector)` (R1) |
| bitvector assertion not satisfied | the fact is false given only its own `requires`: a `let` name not restated (E111), a fn `requires` not copied in (R3), or a piece of the scramble in the wrong place | restate or copy the missing `requires`; for a wrong piece, one fact per field shows which (R2) |
| requires not satisfied | a `requires` of the bit-vector fact is not known at that point: usually a typo in a restated `let` (if the typo moves a piece, "bitvector assertion not satisfied" comes with it) | copy the `let`'s expression exactly |

In the ✔/✘ tree a parameter `x` prints as `old(x)`, and hex literals print in decimal: the mask
`0x01FF_F07F` shows as `33550463`, `0xFFF` as `4095`.

---

## Part 1 · `decode_b`

Statement: `w` is an RV32I instruction word (RISC-V Unprivileged ISA 20191213; only the B-type
and J-type immediates matter here). `x[a:b]` means bits `a` down to `b` of `x`. A conditional
branch (B-type) holds an even 13-bit offset whose bits `imm[12:1]` are scrambled over the word:
`w[31] = imm[12]`, `w[30:25] = imm[10:5]`, `w[11:8] = imm[4:1]`, `w[7] = imm[11]`;
`imm[0]` is always 0 and not stored. `bit(w, i)` is bit `i` of `w` and `field(w, lo, mask)` is
`(w >> lo) & mask`, both as ints. `b_imm(w)` adds the pieces with their weights: `imm[12]` weighs
`-4096` (it is the two's-complement sign), `imm[11]` weighs `2048`, the 6-bit `imm[10:5]` weighs
`32` per unit, the 4-bit `imm[4:1]` weighs `2`. `signed(x)` is the two's-complement value of a
`u32`: `x` if `x < 2^31`, else `x - 2^32`. Return `imm`, the offset sign-extended to 32 bits:
`signed(imm) == b_imm(w)`.

### A clause with int-valued spec fns as one bit-vector fact

**R1 · an int-valued spec fn inside `by (bit_vector)`** changes the **goal**. The bit-vector solver
unfolds every non-recursive spec fn in the fact, also one that returns an `int`: `as int`, `+`,
`*` by a literal and `if` are fine, and it does that arithmetic exactly, with no wrapping. So a
clause that weighs bit fields as numbers, `signed(..)` included, is proved by one bit-vector fact:
the clause itself. No bridge facts for the ordinary solver are needed (compare E112's R3 and R4).
The ordinary solver on its own knows nothing about `>>` and `&`. Placeholders: `px: u16`, an
RGB555 pixel with 5-bit channels `blue(px)` (bits 4..0), `green(px)` (bits 9..5), `red(px)` (bits
14..10), each an int; `s16` the signed value of a halfword.

| Experiment | Verifier |
|---|---|
| probe `assert(32 * green(px) + blue(px) == (px & 0x3FFu16) as int);` | ✗ unknown |
| probe `assert(s16(px \| 0x8000u16) < 0) by (bit_vector);` | ✓ known |
| off R1 `assert(32 * green(px) + blue(px) == (px & 0x3FFu16) as int) by (bit_vector);` | ✗ postcondition `32 * green(px) + blue(px) == (px & 0x3FFu16) as int,` |

The first probe is "assertion failed": without `by (bit_vector)` the fact goes to the ordinary
solver. The second shows `s16`, with its `if` and its `- 0x1_0000`, read by the bit-vector solver.

### One fact per field

**R2 · one bit-vector fact per field** changes the **goal list**: one goal per field instead of
one for all of them. A fact about all fields at once fails as a whole, "bitvector assertion not
satisfied", and says nothing about which piece is wrong. Facts about one field each fail alone, so
the failing one names the piece. Each fact restates the same wires (E111). Placeholders: `px, q:
u16` with `q` the pixel with red and blue swapped.

| Experiment | Verifier |
|---|---|
| probe `assert(red(q) == red(px)) by (bit_vector) requires q == ((px & 0x1Fu16) << 10u16) \| (px & 0x3E0u16) \| ((px >> 10u16) & 0x1Fu16);` | ✗ unknown |
| off R2 `assert(red(q) == blue(px)) by (bit_vector) requires q == ((px & 0x1Fu16) << 10u16) \| (px & 0x3E0u16) \| ((px >> 10u16) & 0x1Fu16);` | ✗ postcondition `red(q) == blue(px),` · ✘ `red(old(q)) == blue(old(px))` |
| off R2 `assert(green(q) == green(px)) by (bit_vector) requires q == ((px & 0x1Fu16) << 10u16) \| (px & 0x3E0u16) \| ((px >> 10u16) & 0x1Fu16);` | ✗ postcondition `green(q) == green(px),` · ✘ `green(old(q)) == green(old(px))` |
| off R2 `assert(blue(q) == red(px)) by (bit_vector) requires q == ((px & 0x1Fu16) << 10u16) \| (px & 0x3E0u16) \| ((px >> 10u16) & 0x1Fu16);` | ✗ postcondition `blue(q) == red(px),` · ✘ `blue(old(q)) == red(old(px))` |

The probe claims the wrong field ("bitvector assertion not satisfied") and fails on its own line;
the three right facts beside it still verify. In the exercise, check each field of your result
against the field of the input it comes from; only the misplaced piece fails.

## Part 2 · `encode_b`

Statement: the inverse. Given `imm`, an even offset in range (`-4096 <= signed(imm) < 4096` and
`imm % 2 == 0`), return a word `w` that holds it, `b_imm(w) == signed(imm)`, with every other
field zero: `w & 0x01FF_F07F == 0` clears the opcode (bits 6..0), funct3 (14..12), rs1 (19..15)
and rs2 (24..20). That clause stops `w` from hiding data in the other fields.

### Copying the fn's requires into the fact

**R3 · `requires` copied from the fn into a bit-vector fact** change its **goal list**. The fn's
own `requires` never reach the bit-vector solver, and a fact that holds only under them is false
without them. Copy them as they are: an int-valued spec fn such as `s16` is fine there (R1), so
there is no need to turn `-128 <= s16(h) < 128` into a comparison of `h` by hand. Each copied
`requires` is first a goal at the assert, proved from the fn's own. Placeholders: `h: u16` with
`requires -128 <= s16(h) < 128` (its signed value fits in a byte), so its top 9 bits are equal.

| Experiment | Verifier |
|---|---|
| probe `assert(h >> 7u16 == 0u16 \|\| h >> 7u16 == 0x1FFu16) by (bit_vector);` | ✗ unknown |
| off R3 `assert(h >> 7u16 == 0u16 \|\| h >> 7u16 == 0x1FFu16) by (bit_vector) requires -128 <= s16(h) < 128;` | ✗ postcondition `h >> 7u16 == 0 \|\| h >> 7u16 == 0x1FF,` |

The probe is "bitvector assertion not satisfied": without the range it is false (`h == 0x0100`).

## Part 3 · `decode_j`

Statement: a jump (J-type) holds an even 21-bit offset, `imm[20:1]` stored as
`w[31] = imm[20]`, `w[30:21] = imm[10:1]`, `w[20] = imm[11]`, `w[19:12] = imm[19:12]`.
`j_imm(w)` weighs `imm[20]` by `-2^20`, `imm[19:12]` by `2^12` per unit, `imm[11]` by `2^11`,
`imm[10:1]` by `2`. Return `imm` with `signed(imm) == j_imm(w)`. No new entry: decode_b's plan
(W1's masks and shifts, then R1), with the sign copies in bits 31..20.

## Part 4 · `encode_j`

Statement: for `-2^20 <= signed(imm) < 2^20` and `imm` even, return `w` with
`j_imm(w) == signed(imm)` and `w & 0xFFF == 0` (opcode, bits 6..0, and rd, bits 11..7, zero). No
new entry: encode_b's plan (W2) with the J layout.

### Worked combinations

**W1 · R1 + E111:** RGB555 to BGR555: each channel kept with a mask and shifted to its new place
(green does not move), and the result stated as the input's channels weighed as numbers. The
clause is the fact (R1), and its `requires` restate the `let` (E111's construct). This is the
shape of a decoder.

| Experiment | Verifier |
|---|---|
| probe `proof { assert(q as int == 1024 * blue(px) + 32 * green(px) + red(px)) by (bit_vector); }` | ✗ unknown |
| off W1 `proof { assert(q as int == 1024 * blue(px) + 32 * green(px) + red(px)) by (bit_vector) requires q == ((px & 0x1Fu16) << 10u16) \| (px & 0x3E0u16) \| ((px >> 10u16) & 0x1Fu16); }` | ✗ postcondition `q as int == 1024 * blue(px) + 32 * green(px) + red(px),` |

The probe leaves out the `requires`: inside the fact `q` is any halfword (E111).

**W2 · R1 + R3:** pack three channels `r, g, b < 32` into a pixel: shift each to its place, join
with `|`, put nothing into bit 15. One bit-vector fact proves all four clauses, joined with `&&`.
Its `requires` restate the `let` (E111) and copy the fn's `requires` (R3). This is the shape of an
encoder.

| Experiment | Verifier |
|---|---|
| off W2 `px == (r << 10u16) \| (g << 5u16) \| b,` | ✗ assertion `assert(red(px) == r && green(px) == g && blue(px) == b && px & 0x8000u16 == 0u16) by (bit_vector)` |
| off W2 `r < 32u16 && g < 32u16 && b < 32u16,` | ✗ assertion `assert(red(px) == r && green(px) == g && blue(px) == b && px & 0x8000u16 == 0u16) by (bit_vector)` |

Both are "bitvector assertion not satisfied": without the `let` the name `px` is an arbitrary
halfword, and without the range a channel of 32 or more spills into its neighbour.

The exercise adds two things to W1 and W2: the pieces move by different amounts in each direction
(work out each shift from where a piece is and where it goes), and the decoders also fill the top
bits with copies of the sign bit.

## Traps

- **A `let` name is opaque inside bit_vector** (E111). Restate `imm == <its expression>` or
  `w == <its expression>` as the fact's `requires`, copied exactly. A typo gives "requires not
  satisfied" on that line, and when it also moves a piece, "bitvector assertion not satisfied" on
  the fact as well.
- **The fn's `requires` do not reach the fact** (R3). An encoder's fact without the range or
  without `imm % 2 == 0` is false: a too large or an odd offset does not fit the word.
- **`signed()` and the weighted sums can go into the fact as they are** (R1). There is no need to
  bridge by hand with range facts, as E112 did.
- **The zero-mask clause is a clause too.** It needs the bit-vector fact like the other one; join
  both with `&&` in one fact.
- **A wrong piece makes the whole fact fail** with no hint where. Prove one field at a time (R2).
- **`imm[0]` is not stored.** Decoders leave bit 0 of `imm` zero; encoders need `imm % 2 == 0`.
- **The decoder's sign copies** come from `((w as i32) >> 31u32) as u32` (all ones or all zeros),
  masked to the top bits. The bit-vector solver knows what the cast and the shift do; the ordinary
  solver does not (E112).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a clause over int-valued spec fns of bit fields | `assert(<the clause>) by (bit_vector) requires <wires>;` | R1 |
| a signed value inside a bit-vector fact | `s16(h)` as it is | R1 |
| find which field of a packed word is wrong | one fact per field: `assert(red(q) == blue(px)) by (bit_vector) requires <wires>;` | R2 |
| a fn `requires` inside the fact | copy it into the fact's `requires`: `requires -128 <= s16(h) < 128` | R3 |
| several clauses, one fact | join them with `&&` | W2 |
| move a field from bit `a` to bit `b` | shift by `a - b` (right) or `b - a` (left), keep it with a mask (before or after the shift), join with `\|` | W1 W2 |
| copies of the sign bit of a `u32` | `((w as i32) >> 31u32) as u32`, then mask | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
