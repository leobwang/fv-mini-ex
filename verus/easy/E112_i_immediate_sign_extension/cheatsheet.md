# E112 · Sign-extend the I-type immediate: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `proof fn` with `requires`/`ensures`, `spec fn`, `u16`/`u32`, and
E107's `assert(F) by (bit_vector) requires A;` (the bit-vector solver proves `F` about `&`, `|`,
`<<`, `>>` from its own `requires` only, and sees the bodies of non-recursive spec fns).
**New here:** what a `u32`→`i32` (or `u16`→`i16`) cast that does not fit means, and where; `>>` on
a signed type (arithmetic shift); a bit-vector fact guarded by its case; writing the fact as a
sum so the ordinary solver can use it; range facts for shifts, masks and casts; and the topic's
`signed(x: u32) -> int` convention.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E112` checks that.
To try a step of the exercise, copy `problem.rs` and run `tools/check-file <copy>` on the copy.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under the `ensures` clause) | what the ordinary solver knows at the end does not give the clause: usually no fact links the cast and shift to `int` arithmetic | a `by (bit_vector)` fact that states the value as a sum (R3), with a range fact if it has a cast (R4) |
| assertion failed | a plain `assert` about a cast that does not fit, or about `>>`, `&`, `\|`, went to the ordinary solver, which does not know what they compute | add `by (bit_vector)` (R1) |
| bitvector assertion not satisfied | the bit-vector solver found an input where the fact is false: often a fact true in one case only, stated with no guard | guard it with the case, `A ==> F` (R2), or pass the case in `requires` |

In the ✔/✘ tree `old(w)` is the parameter `w` as it was passed in, and `A || B` prints as
`!(A) ==> B`.

---

## Part 1 · `i_imm_meaning`

Statement: `w` is a 32-bit RV32I instruction word (RISC-V Unprivileged ISA 20191213; only the
I-type format matters here). Its 12-bit immediate `imm[11:0]` sits in bits 31..20, so the field is
`w >> 20u32`, a value 0..4095, and the immediate is that field read as two's complement: the field
minus 4096 (that is, `2^12`) when its top bit, bit 31 of `w`, is 1. `signed(x)` is the
two's-complement value of a `u32`: `x` if `x < 2^31`, else `x - 2^32`. Every problem of this topic
gives signed meaning only through this `signed`. The decoder computes `i_imm_hw(w)`: read `w` as an
`i32`, shift it right 20 places arithmetically (bit 31 is copied into the 20 bits shifted in),
read the result back as a `u32`. The `ensures` says the decoder's output, read as signed, is the
immediate.

### Casts that do not fit

**R1 · a cast that does not fit, `h as i16` with `h >= 2^15`,** changes the **context** only inside
`by (bit_vector)`. There a cast between `u16` and `i16` keeps the same 16 bits and reads them the
other way, so bit 15 is the sign. The ordinary solver knows only that the result is some `i16`; it
equals `h` only when `h` fits (`h < 2^15`). The exercise's `w as i32` is the same at width 32.
Placeholders: `h: u16` with `h >= 0x8000`.

| Experiment | Verifier |
|---|---|
| probe `assert((h as i16) < 0);` | ✗ unknown |
| off R1 `assert((h as i16) < 0i16) by (bit_vector) requires h >= 0x8000u16;` | ✗ postcondition `(h as i16) < 0` |

### One case at a time

**R2 · a guarded fact `assert(A ==> F) by (bit_vector);`** changes the **context** for the case
`A`. Without the guard the solver must prove `F` for every input, and a fact about the negative
case is false for the others: "bitvector assertion not satisfied". The case where the cast fits
(`h < 2^15`) the ordinary solver proves alone, with no bit-vector fact. `>>` on a signed type is an
arithmetic shift: it copies the sign bit into the bits it shifts in, so `asr4(h)` of a negative `h`
has its top 4 bits set. Placeholders: `h: u16`, `asr4(h)` its arithmetic shift right by 4.

| Experiment | Verifier |
|---|---|
| probe `assert(asr4(h) >= 0xF000u16) by (bit_vector);` | ✗ unknown |
| probe `assert(h < 0x8000 ==> asr4(h) == h >> 4u16);` | ✓ known |
| off R2 `assert(h >= 0x8000u16 ==> asr4(h) >= 0xF000u16) by (bit_vector);` | ✗ postcondition `h >= 0x8000 ==> asr4(h) >= 0xF000` |

The first probe is "bitvector assertion not satisfied": it is false at `h == 0`.

### A fact the ordinary solver can use

**R3 · a bridge fact `r == a + K`** changes the **context** in a form the ordinary solver can
compute with. `+` in spec code is `int` arithmetic, also inside `by (bit_vector)`, where it does not
wrap. So after the fact the ordinary solver knows `r` as a number, sees that it is at least `2^15`,
and unfolds `s16(r)` to `r - 2^16`. The same value written `a | K` is just as true, but `|` means
nothing to the ordinary solver. Placeholders: `h: u16` with `h >= 0x8000`, `s16` the signed value of
a halfword.

| Experiment | Verifier |
|---|---|
| probe `assert(s16(asr4(h)) == (h >> 4u16) as int - 4096);` | ✗ unknown |
| off R3 `assert(asr4(h) == (h >> 4u16) + 0xF000u16) by (bit_vector) requires h >= 0x8000u16;` | ✗ postcondition `s16(asr4(h)) == (h >> 4u16) as int - 4096` |

The probe sits after the `|` fact and before the step: the `|` fact is known there, and it does not
help.

**R4 · a range fact `assert(a < B) by (bit_vector);`** changes the **context**: outside bit_vector a
shift `h >> 4u16` or a mask `h & 0x0FFF` is known only to lie in its type. So a cast
`(a + K) as u16` in a bridge fact is unknown to the ordinary solver, since `a + K` might not fit.
With `a < 0x1000` the sum fits, and the cast is exact. Placeholders: as R3, with the sum cast
`as u16`.

| Experiment | Verifier |
|---|---|
| probe `assert((h >> 4u16) < 0x1000);` | ✗ unknown |
| off R4 `assert((h >> 4u16) < 0x1000u16) by (bit_vector);` | ✗ postcondition `s16(asr4(h)) == (h >> 4u16) as int - 4096` |

### Worked combinations

**W1 · R2 + R3 + R4:** sign-extend the low 12 bits of `h` with a shift left, then an arithmetic
shift right, `sext12(h)`. Here both cases need a bit-vector fact, because the shift left makes even
the non-negative case opaque. Each fact is guarded by its case (R2); the negative case is a sum
(R3); the non-negative case also needs the range of the mask (R4) before `s16` unfolds.

| Experiment | Verifier |
|---|---|
| off W1 `assert(h & 0x0800u16 == 0 ==> sext12(h) == h & 0x0FFFu16) by (bit_vector);` | ✗ postcondition `s16(sext12(h)) == (h & 0x0FFF) as int - (if h & 0x0800 != 0 { 4096int } else { 0int })` |
| off W1 `assert(h & 0x0800u16 != 0 ==> sext12(h) == (h & 0x0FFFu16) + 0xF000u16) by (bit_vector);` | ✗ postcondition `s16(sext12(h)) == (h & 0x0FFF) as int - (if h & 0x0800 != 0 { 4096int } else { 0int })` |
| off W1 `assert(h & 0x0FFFu16 < 0x1000u16) by (bit_vector);` | ✗ postcondition `s16(sext12(h)) == (h & 0x0FFF) as int - (if h & 0x0800 != 0 { 4096int } else { 0int })` |

The exercise is easier than W1: the shift is applied to `w` directly, so in the case `w < 2^31` the
ordinary solver already knows `i_imm_hw(w) == w >> 20u32` and that it is below `2^31` (R2's second
probe, at width 32). Only the negative case needs a fact, an R3 sum at width 32: 20 sign-fill bits
are `0xFFFF_F000`.

## Traps

- **A cast that does not fit is unknown outside bit_vector** (R1). `w as i32` for `w >= 2^31` is
  "some i32" to the ordinary solver, even though the spec fn says exactly what it is.
- **An unguarded fact about one case is false** (R2): "bitvector assertion not satisfied". Guard it
  with `w >= 0x8000_0000u32 ==>`.
- **`|` and casts are opaque to the ordinary solver** (R3, R4). The sign-fill bits OR'd onto the
  field are true and useless; add them with `+`. If you write the sum with `as u32`, also give
  the range `w >> 20u32 < 0x1000u32` by bit_vector.
- **Spec `+` does not wrap, even inside bit_vector.** `(a + b) as u32` is the wrapped value and
  `a + b` the exact one: a fact that needs wrapping has to say `as u32`.
- **Literals in an `if` inside `ensures` need a type:** `if c { 4096int } else { 0int }`, or Verus
  cannot infer it.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a fact about a cast that does not fit | `assert((h as i16) < 0i16) by (bit_vector) requires h >= 0x8000u16;` | R1 |
| a fact for one case only | `assert(A ==> F) by (bit_vector);` | R2 |
| the case where the cast fits | nothing: the ordinary solver does it | R2 |
| sign-fill bits the ordinary solver can use | `r == a + 0xF000u16` (not `a \| 0xF000u16`) | R3 |
| bound a shift, mask or cast operand | `assert((h >> 4u16) < 0x1000u16) by (bit_vector);` | R4 |
| signed value of a `u32` (this topic) | `signed(x)`: `x` if `x < 2^31`, else `x - 2^32` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
