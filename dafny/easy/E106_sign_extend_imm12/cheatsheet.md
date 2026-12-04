# E106 · Sign-extend a 12-bit immediate: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is function or method **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions with `ensures`, if-then-else expressions, `assert`.
**New here:** bit-vector types `bvN`; widening one with `as`; masks with `&` and `|`; the logical
`>>`; hex literals; and the conventions every problem of this topic shares: `x as int` is the
unsigned value of a pattern, and ghost functions `Signed12`/`Signed32` give its two's-complement
value.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails), or the error it causes |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny E106` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | the value the body computes breaks that `ensures` for some input: a bit is set or clear where it should not be | the missing mask or the missing branch (R2, R3) |
| RHS (of type bv8) not assignable to LHS (of type bv16) | a pattern of one width used where another width is expected; Dafny never widens by itself | widen explicitly: `b as bv16` (R1) |
| literal (511) is too large for the bitvector type bv8 | a hex or decimal literal does not fit in the width it gets from its context | a smaller literal, or widen the other operand first (R3) |
| banned for this problem: int (or: nat), from `./check` | learner code outside the spec names `int` or `nat` | stay with bit operations: masks and comparisons on `bvN` |
| assertion might not hold | the asserted fact is not known there (or is false) | the step that would supply it |

---

## Part 1 · `SignExtend`

Statement: a RISC-V I-type instruction (`addi`, `lw`, `jalr`, …) carries a 12-bit **immediate**
`imm: bv12`. A `bvN` is an N-bit pattern; bits are numbered from 0 (lowest) to N - 1, and its
arithmetic wraps modulo 2^N. The datapath **sign-extends** `imm` to a 32-bit word: bits 0..11
are `imm`, and bits 12..31 all copy bit 11, the **sign bit**. So `0x7FF` (2047) becomes
`0x0000_07FF`, and `0x800` (the pattern for -2048) becomes `0xFFFF_F800`. In the spec,
`x as int` is the **unsigned** value of a pattern, 0 to 2^N - 1, and the ghost functions read a
pattern as a **two's-complement** number: `Signed12(x)` is `x as int` when the top bit is 0 and
`x as int - 4096` when it is 1 (so `Signed12(0xFFF) == -1`); `Signed32` is the same at 32 bits.
Ghost means only specs may call them. `SignExtendSpec` has two `ensures`: the result's low 12
bits are `imm`, and the result read signed equals `imm` read signed. Its body `{}` is frozen and
needs nothing: it verifies by itself once `SignExtend` is right. `int` and `nat` are banned
outside the spec, so the body is a circuit: masks and an if-then-else, no detour through
numbers.

### Widening a pattern

**R1 · `b as bv16`** changes the **context**: the new word has the same unsigned value as `b`,
so its new high bits (8..15) are 0. This is **zero extension**, the right answer for a
non-negative immediate only. Dafny never widens by itself: `bv8` and `bv16` are different types.
Placeholders: `b: bv8`, the method `R1_widen(b)` for the probes.

| Experiment | Verifier |
|---|---|
| probe `assert (b as bv16) < 0x100;` | ✓ known |
| probe `assert (b as bv16) >> 8 == 0;` | ✓ known |
| probe `var bad: bv16 := b;` | ✗ "RHS (of type bv8) not assignable to LHS (of type bv16)" |

### Reading and setting bits

**R2 · `w & M`** (a mask) changes the **goal**: the `ensures` is now proved about a value that
keeps exactly the bits that are 1 in `M` and has the others 0. With a one-bit mask it reads that
bit: `b & 0x80 == 0` says bit 7 of `b` is 0. `&` binds tighter than `==` and `<`, so that test
needs no parentheses. Testing the top bit is the same as an unsigned comparison with the half
point. Placeholders: `w: bv16`, `R2_Low(w)` (the low byte of `w`), the method `R2_bit(b)` for the
probe.

| Experiment | Verifier |
|---|---|
| off R2 `& 0xFF` | ✗ postcondition `ensures R2_Low(w) < 0x100` |
| probe `assert (b & 0x80 == 0) == (b < 0x80);` | ✓ known |

**R3 · `w | M`** changes the **goal**: the value is `w` with every bit that is 1 in `M` set. A
hex literal takes its width from the other operand, so `0xFF00` here is a `bv16`, and it must
fit: `_` only groups digits (`0xFFFF_F000` is `0xFFFFF000`). When `w` and `M` share no 1 bits,
`|` and `+` give the same pattern. Placeholders: `b: bv8`, `R3_Fill(b)` (the byte with 1s above
it), the method `R3_literals(b)` for the probes.

| Experiment | Verifier |
|---|---|
| off R3 `\| 0xFF00` | ✗ postcondition `ensures R3_Fill(b) >> 8 == 0xFF` |
| probe `assert (b as bv16) \| 0xFF00 == (b as bv16) + 0xFF00;` | ✓ known |
| probe `var bad: bv8 := 0x1FF;` | ✗ "literal (511) is too large for the bitvector type bv8" |

Without the step `R3_Fill` is the zero extension of R1: its high byte is 0, not `0xFF`.

### Shifts are logical

**R4 · `w >> k`** changes the **goal**: on a bit pattern `>>` is a **logical** shift, so the `k`
new top bits are 0, never copies of the old top bit. Dafny has no arithmetic right shift on
`bvN`, so "shift left, then right" clears the top bits and is zero extension again.
Placeholders: `b: bv8`, the method `R4_shift(b)` for the probes.

| Experiment | Verifier |
|---|---|
| probe `assert (0xF0 as bv8) >> 4 == 0x0F;` | ✓ known |
| probe `assert ((b as bv16) << 8) >> 8 == b as bv16;` | ✓ known |

The first probe: `0xF0` has its top bit set, and the shift brings in 0s, giving `0x0F` (an
arithmetic shift would give `0xFF`). The second: the round trip is just `b as bv16`.

### Worked combination

**W1 · R1 + R2 + R3:** move a byte into a word and copy its top bit (bit 7) into bit 15 only.
Widen (R1); read bit 7 with a one-bit mask (R2); when it is 1, set bit 15 with `|` (R3). The
three `ensures` say: the low byte is `b`, bits 8..14 are 0, and bit 15 is bit 7 of `b`.

| Experiment | Verifier |
|---|---|
| off W1 `\| 0x8000` | ✗ postcondition `ensures (W1_Flag(b) & 0x8000 == 0) == (b & 0x80 == 0)` |

`SignExtend` has W1's shape. What changes: the widths, which bit is the sign bit, and which bits
the `|` must set (all of 12..31, not one).

## Traps

- **`imm as bv32` alone is zero extension.** It is right for `imm < 0x800` only; for a negative
  immediate the high bits must be 1. The error is the postcondition, related location the
  `Signed32` `ensures` (the low-bits `ensures` still holds).
- **`>>` does not copy the sign bit.** `((imm as bv32) << 20) >> 20` is the classic C trick
  with an arithmetic shift, but on `bvN` it gives back `imm as bv32` (R4), with the same error.
- **Which bit is the sign bit.** For 12 bits it is bit 11, the `0x800` bit; `0x80` and `0x8000`
  are other widths' sign bits. The fill mask has 1s in bits 12..31 and 0s in bits 0..11. Count
  hex digits: each is 4 bits.
- **The two branches swapped** (`!= 0` where `== 0` belongs) keep the low bits and break only the
  `Signed32` `ensures`, the same error as zero extension.
- **`as int` is the unsigned value.** `0xFFF as int` is 4095, not -1; `Signed12(0xFFF)` is -1.
  A comparison `imm < 0x800` on the pattern itself is unsigned too, and is the same test as
  `imm & 0x800 == 0`.
- **`int` and `nat` are banned outside the spec.** `./check` reports "banned for this problem:
  nat" for a test like `imm as nat < 0x800`, even though that body would verify. A full round
  trip through numbers, `(… imm as int …) as bv32`, is banned too, and would time out on the
  frozen lemma anyway.
- **Other circuits verify too.** `(imm as bv32) + 0xFFFF_F000` in the negative branch (no shared
  1 bits, so `+` is `|`), and the branch-free `((imm as bv32) ^ 0x800) - 0x800`, both pass.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a
  probe can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| widen a pattern (zero extension) | `b as bv16` | R1 |
| read one bit | `b & 0x80 == 0` (bit 7 is 0); `&` binds tighter than `==` | R2 |
| keep some bits, clear the rest | `w & 0xFF` | R2 |
| set some bits | `w \| 0xFF00` | R3 |
| a long hex literal | `0xFFFF_F000` (`_` groups digits; must fit the width) | R3 |
| shift right | `w >> k`: logical, brings in 0s; never sign-extends | R4 |
| the unsigned value of a pattern (spec only here) | `x as int` | |
| the signed value of a pattern (spec only) | `Signed12(x)`: `x as int`, minus 2^12 if bit 11 is set | |
| copy a byte's top bit into bit 15 of a word | `if b & 0x80 == 0 then b as bv16 else (b as bv16) \| 0x8000` | W1 |
| try a checkpoint on a copy | `tools/check-file <copy>` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
