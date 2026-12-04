# E107 · Little-endian byte lanes: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method or lemma **Rn** there.
Toggle its step, or uncomment its probes, and watch the same results appear. Generic annotations
are in [`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions, lemmas, methods with `requires`/`ensures`, `assert`.
**New here:** bitvector types `bvN` and their wrap-around arithmetic, widening and narrowing
with `as bvN`, masks with `&`, shifts and the type of a shift amount, Dafny's operator precedence
for bitvector operators, and the word model that every problem of this topic shares: a machine
word is a `bv32`, a byte is a `bv8`, a lane index is a bitvector just wide enough for the lane
count (`bv2` for four lanes), and lane 0 is the least significant byte (little-endian).

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails) |
| `probe` `var bad := …` | uncomment a broken line kept on purpose | `✗` and the message Dafny prints for it |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny E107` checks that. To try a SKELETON
checkpoint, edit a copy of `problem.dfy` and run `tools/check-file <copy>`.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: an `ensures` of `RoundTrip` or `LaneOfAssemble`) | `Lane` gives the wrong byte for some word; the related location names which lane | check the shift amount and the lane order (lane 0 is the low byte) |
| value to be converted might not fit in bv8 | an `e as bv8` where `e` may have bits above bit 7 | mask first: `(e & 0xFF) as bv8` (R2) |
| literal (8) is too large for the bitvector type bv2 | a literal is used in a computation whose type is `bv2`, e.g. `8 * i` with `i: bv2`; reported before verification | widen the index first: `(i as bv5) * 8` (R3) |
| literal (255) is too large for the bitvector type bv5 | `&` took a neighbour you meant for a shift or a product (precedence), so `0xFF` landed in a `bv5` computation | parenthesise the shift: `(w >> k) & 0xFF` (R4) |
| first argument to & must be of a bitvector type (instead got int) | `x >> 8 & 0xFF` parsed as `x >> (8 & 0xFF)`, and both literals are `int` there | parenthesise the shift (R4) |
| type of right argument to * (bv8) must agree with the result type (bv5) | the two sides of an operator have different bitvector widths | convert one side with `as` so both have the same type |
| assertion might not hold | the asserted fact is false, or not known there | for a bitvector fact, it is false: look for wrap-around or precedence |
| Verification out of resource | often a bitvector converted to `int` and back (a shift by `8 * i as int`, or `w as int` divided by a power of 256): the solver handles mixed bitvector/integer goals badly | stay with bitvector operations (`>>`, `&`) |
| Ambiguous use of &, \|, ^. Use parentheses to disambiguate. | a parse error: `&`, `\|` and `^` side by side without parentheses | parenthesise: `(a \| b) & c` |

---

## Part 1 · `Lane`

Statement: a 32-bit word `w: bv32` sits in memory as four bytes, its **byte lanes**. On a
little-endian machine (RISC-V, x86) the byte at the lowest address is the least significant one:
lane 0 is bits 7..0 of `w`, lane 1 bits 15..8, lane 2 bits 23..16, lane 3 bits 31..24. So the word
`0x1234_5678` is stored as the bytes `0x78, 0x56, 0x34, 0x12`. The frozen `Assemble(b0, b1, b2, b3)`
packs four lanes back into a word: each byte is widened to `bv32` and shifted up to its lane, and
the four are combined with `|`. You write `Lane(w, i)` for `i: bv2` (0..3). The lemma `RoundTrip`
says splitting a word and packing the lanes gives it back; `LaneOfAssemble` says packing four bytes
and reading lane `i` gives byte `i`. Both have empty bodies: once `Lane` is right, the verifier
decides them bit by bit.

### Bitvectors and widening

**R1 · `bvN` and widening `e as bvM`** (M > N) change the **context**. A `bvN` value is an N-bit
unsigned number: `+`, `*` and `<<` wrap modulo 2^N, and a true bitvector fact needs no proof steps
(the verifier decides it bit by bit). Widening adds no goal, and the new high bits are zero. So to
move a byte up to a high position, widen it **first** and then shift, as `Assemble` does: shifting
inside `bv8` pushes the bits out of the top. Placeholders: `b: bv8`, in the lemma `R1_widen(b)`.

| Experiment | Verifier |
|---|---|
| probe `assert b + 1 > b;` | ✗ unknown |
| probe `assert (b as bv16) + 1 > b as bv16;` | ✓ known |
| probe `assert (b as bv16) >> 8 == 0;` | ✓ known |
| probe `assert ((b as bv16) << 8) >> 8 == b as bv16;` | ✓ known |
| probe `assert (b << 4) >> 4 == b;` | ✗ unknown |

The first probe fails at `b = 0xFF`, where `b + 1` wraps to 0; widened to `bv16` there is room and
it holds. The last probe loses the top four bits of `b` inside `bv8`; the one before it widens first
and loses nothing.

### Narrowing needs a mask

**R2 · narrowing `e as bv8`** changes the **goal**: it adds the goal that the value fits, `e < 0x100`.
Dafny never truncates silently. `e & 0xFF` keeps bits 7..0 and clears the rest, which gives that
goal. A value with nothing above bit 7 fits already: a 16-bit value shifted right by 8 (in
`Lane`, the top lane: `w >> 24`). Placeholders: `x: bv16`, and the method `R2_mask(x)`, whose
`ensures m < 0x100` is exactly the goal that `m as bv8` adds.

| Experiment | Verifier |
|---|---|
| probe `var bad := x as bv8;` | ✗ "value to be converted might not fit in bv8" |
| off R2 `m := m & 0xFF;` | ✗ postcondition `ensures m < 0x100` |
| probe `var low := m as bv8;` | ✓ known |
| probe `var top := (x >> 8) as bv8;` | ✓ known |

The first probe sits before the mask and fails; the same conversion after the mask (third row)
verifies. Without the step, `m` is all of `x`, and the postcondition is the fit goal that fails.

### The shift amount

**R3 · the amount `k` in `e >> k`** changes the **goal**: `k` must be at most the width of `e`. A
bitvector amount of at most 5 bits is at most 31, so for a `bv32` that goal is free. The amount is
computed in its own type: its literals must fit there, and its products wrap there. So widen a
small index before multiplying it. In `bv2` the literal `8` does not exist, and `bv4` holds
`3 * 8 = 24` only modulo 16. `bv5` is the narrowest type that holds 24. Placeholders: `j: bv2`
with `j == 3` and `x: bv32`, in the lemma `R3_amount(j, x)`.

| Experiment | Verifier |
|---|---|
| probe `assert (j as bv5) * 8 == 24;` | ✓ known |
| probe `assert (j as bv4) * 8 == 8;` | ✓ known |
| probe `var bad := j * 8;` | ✗ "literal (8) is too large for the bitvector type bv2" |
| probe `assert x >> ((j as bv5) * 8) == x >> 24;` | ✓ known |

The second probe is the wrap: in `bv4`, `24` is `8`, so lane 3 would be read from bits 15..8. The
third is rejected before verification, like a type error.

### Operator precedence

**R4 · precedence of the bitvector operators** changes the **goal** you actually wrote. From
tightest to loosest: `as`, then `&` `|` `^`, then `*`, then `+` `-`, then `<<` `>>`, then
comparisons such as `==`. This is not C's order: `x | y << 8` means `(x | y) << 8`, and
`x >> 8 & 0xFF` means `x >> (8 & 0xFF)`. Parenthesise every shift. (`&`, `|` and `^` side by side,
as in `x | y & z`, are a parse error: they need parentheses among themselves too.) Placeholders: `x y: bv16`, in the
lemma `R4_precedence(x, y)`.

| Experiment | Verifier |
|---|---|
| probe `assert x \| y << 8 == (x \| y) << 8;` | ✓ known |
| probe `assert x \| y << 8 == x \| (y << 8);` | ✗ unknown |
| probe `assert x >> 2 * 4 == x >> 8;` | ✓ known |
| probe `assert x >> 8 & 0xFF == (x >> 8) & 0xFF;` | ✗ "first argument to & must be of a bitvector type (instead got int)" |

`*` binds more tightly than `>>`, so `x >> 2 * 4` is `x >> 8` (third row): `w >> (i as bv5) * 8`
needs no inner parentheses. The mask is the opposite: `w >> k & 0xFF` puts `k & 0xFF` together, so
the shift needs its own parentheses, `(w >> k) & 0xFF`. With an index of type `bv5` in place of
`8`, the same mistake reads "literal (255) is too large for the bitvector type bv5".

### Worked combination

**W1 · R1 + R2 + R3 + R4:** a 32-bit word split into two 16-bit halves and joined back. The guide's
`Join(lo, hi)` widens each half before shifting it up (R1), as `Assemble` does with four bytes.
`Half(w, j)`, for `j: bv1`, widens the index (R3), shifts right so half `j` lands in bits 15..0,
masks with `0xFFFF` and narrows to `bv16` (R2), with every shift in parentheses (R4). Both lemmas
verify with empty bodies. Half 0 is the **low** half.

| Experiment | Verifier |
|---|---|
| probe `assert Half(0x1234_5678, 0) == 0x5678;` | ✓ known |
| probe `assert Half(0x1234_5678, 0) == 0x1234;` | ✗ unknown |
| probe `assert Join(0x5678, 0x1234) == 0x1234_5678;` | ✓ known |

The second probe reads the word in big-endian order, half 0 from the top, and fails. `Lane` is
`Half` with four lanes of 8 bits for two halves of 16: a different index width, a different
multiplier and a different mask.

## Traps

- **Narrowing never truncates.** `(w >> k) as bv8` is rejected ("value to be converted might not
  fit in bv8"): mask with `& 0xFF` first (R2). Only the top lane fits without a mask.
- **The shift amount lives in its own type.** `8 * i` with `i: bv2` is a type error ("literal (8)
  is too large for the bitvector type bv2"). `(i as bv4) * 8` resolves but wraps: lane 3 reads
  bits 15..8, and the postcondition fails on `RoundTrip` and on the lane 2 and lane 3 `ensures`.
  Widen to `bv5` or wider (R3).
- **`&` and `|` bind more tightly than shifts.** `w >> k & 0xFF` is `w >> (k & 0xFF)`; write
  `(w >> k) & 0xFF` (R4). This is the opposite of C, Java and Rust.
- **Little-endian means lane 0 is the low byte.** Taking lane 0 from bits 31..24 gives the
  postcondition error on `RoundTrip` and on the lane 0 and lane 1 `ensures`.
- **Shift right to read, left to write.** `Lane` brings lane `i` down with `>>`; `Assemble` sends
  byte `i` up with `<<`, after widening it (R1).
- **Stay in bitvectors.** Converting through `int` (a shift by `8 * i as int`, or `w as int`
  divided by 1, 256, 65536 or 16777216 and then `% 256`) runs out of resource on `RoundTrip` and
  `LaneOfAssemble`: the solver decides pure bitvector goals bit by bit, but mixed bitvector and
  integer goals badly.
- **A case split works too.** `if i == 0 then … else if i == 1 then …` with a fixed shift per lane
  verifies; the one-expression form is shorter.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a
  probe can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** For a bitvector fact it usually is false, though:
  look for wrap-around or a precedence surprise.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| an N-bit unsigned word | `bvN` (`bv8` byte, `bv16`, `bv32` word); arithmetic wraps modulo 2^N | R1 |
| a value in a wider type | `e as bv32` (no goal; the new high bits are zero) | R1 |
| put a byte at bit position k | `(b as bv32) << k` (widen first) | R1 |
| bits k .. k+7 of `w` as a byte | `((w >> k) & 0xFF) as bv8` | R2, R3 |
| a value in a narrower type | `e as bv8` (goal: `e < 0x100`) | R2 |
| keep the low 8 / 16 bits | `e & 0xFF` / `e & 0xFFFF` | R2 |
| a shift amount from a small index | `(i as bv5) * 8` (`bv5` holds 0..31) | R3 |
| combine bit fields | `a \| (b << 8)`, every shift in parentheses | R4 |
| precedence, tightest first | `as`, `& \| ^`, `*`, `+ -`, `<< >>`, `== <` | R4 |
| little-endian lane order | lane 0 = bits 7..0, lane i = bits 8i+7 .. 8i | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
