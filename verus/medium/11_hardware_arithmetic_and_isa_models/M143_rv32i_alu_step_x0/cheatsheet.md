# M143 · RV32I ALU step with x0 hardwired: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `spec fn`, `enum` and `match`,
`u16`/`u32`/`i32`, arrays `[T; N]` and their view `a@`. E111's `assert(F) by (bit_vector);`,
E107's shift-amount goal, E112's casts that do not fit, M140's `wrapping_add` = `wrap`, and E089's
type invariants (`#[verifier::type_invariant]`, `use_type_invariant(&*self)` in a `&mut self`
method). **New here:** a masked shift amount (`b & 31`) proved in range by bit_vector, a cast's
value bridged to `signed()` by bit_vector, an exec `match` checked arm by arm against a spec
`match`, and element writes to an array field of a struct with a type invariant.

**The model (this topic's convention).** Words are `u32`. `wrap(x)` is `x mod 2^32` as a `u32`,
the result of a wrapping add or subtract. `signed(x)` is the two's-complement value of a `u32` `x`:
`x` if `x < 2^31`, else `x - 2^32`. The ISA is a named subset of RV32I (RISC-V Unprivileged ISA
20191213): the register-register ops OP (ADD SUB SLL SLT SLTU XOR SRL SRA OR AND), the
register-immediate ops OP-IMM (the same without SUB; SLLI, SRLI and SRAI take their shift amount
from the immediate's low 5 bits) and LUI (load the 20-bit immediate into the top of a register).
Instructions arrive decoded: `Instr` names the op and the register numbers, and an I-type
immediate is already sign-extended (E112 does that step). There are 32 registers; **x0 is
hardwired**: it reads as 0 (`reg(regs, 0) == 0`) and a write to it is dropped
(`set_reg(regs, 0, v) == regs`). `isa_step(regs, i)` is the register file after one instruction.
The exec `Cpu` keeps the registers in a `[u32; 32]` whose type invariant says `regs[0] == 0`, so x0
is 0 in the hardware too, and `step` must keep it that way.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M143` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| possible bit shift underflow/overflow | an exec `x << k` or `x >> k` whose amount `k` is not known to be below the width (32 for `u32`, 16 for `u16`); a masked `k & 31` is not known to be below 32 outside bit_vector | one bit-vector fact `k & 31u32 < 32u32` before the shift (R1) |
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | the missing fact: a cast bridge (R2), the invariant (R3), the write (R4) |
| postcondition not satisfied, pointing at a whole `match` | some arm does not give the spec's arm for its variant; the error does not say which | on a copy, name one arm's value and assert it: `let r = <arm's code>; assert(r == pick(*o, x, y)); r`. A wrong arm gives "assertion failed" on its own `assert`; a right arm verifies (W1) |
| value may fail to meet its declared type invariant after assignment (with the invariant's `spec fn` line) | an element write `self.a[k] = v` whose new `self` is not shown to satisfy the invariant: the old invariant was never asked for, or the write itself breaks it | `use_type_invariant(&*self)` first (E089); skip the write that would break it (R4) |
| bitvector assertion not satisfied | the fact is false at that width, or needs a hypothesis it was not given (E111) | check the fact; pass hypotheses in `requires` |
| note: recommendation not met: value may be out of range of the target type | an exec cast that may not fit, such as `a as i32` with `a` a `u32`. A note, not an error, printed only next to another error in the same function | `#[verifier::truncate]` on the cast silences it; it proves nothing (R2) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees Verus writes `old(x)` for a by-value parameter `x` (it is just `x`), `x << 1u32` as
`x << 1`, and `final(self)` / `old(self)` of `&mut self` as `mut_ref_future(old(self))` /
`mut_ref_current(old(self))`. A line `datatype is opaque here` under a tree is information, not
a separate error.

---

## Part 1 · `alu_unit`

Statement: for every operation `op` and words `a`, `b`, return `alu(op, a, b)`: the value the
RV32I ALU gives.

### Shifting by a masked amount

**R1 · `assert(k & 15u16 < 16u16) by (bit_vector);`** changes the **context**. An exec shift
`x << k` or `x >> k` adds the goal "the amount is below the width" (E107). RISC-V masks the amount
to its low bits, so `k & 15` (for `u16`; `b & 31` for `u32`) is below the width, but outside
bit_vector `&` has no arithmetic meaning and the ordinary solver does not know that. One bit-vector
fact puts it in the context, and every shift by the same masked amount after it is safe.
Placeholders: `h k: u16`.

| Experiment | Verifier |
|---|---|
| probe `assert(k & 15u16 < 16u16);` | ✗ unknown |
| off R1 `assert(k & 15u16 < 16u16) by (bit_vector);` | ✗ overflow `h << (k & 15)` · ✘ `k & 15 < 16` |

The probe asks the ordinary solver, which cannot read `&`. The kind `overflow` is how the check
reports "possible bit shift underflow/overflow".

### Reading a word as signed

**R2 · `assert((x as i16) as int == s16(x)) by (bit_vector);`** changes the **context**. A cast
`x as i16` of a `u16` `x` >= 2^15 does not fit, so outside bit_vector its value is unknown (E112).
Exec code that compares halfwords as `i16`, the way an emulator does, needs one bridge per operand.
The bridge says what the cast is as an `int`: the two's-complement value `s16(x)`. After both
bridges, the `i16` comparison is the comparison of the `s16` values. `#[verifier::truncate]` on the
exec cast only silences the note "value may be out of range of the target type", which Verus prints
only next to another error in the same function (a correct solution never shows it). Placeholders:
`x y: u16`, the guide's `s16(h)` (h, minus 2^16 when bit 15 is 1).

| Experiment | Verifier |
|---|---|
| probe `assert((x as i16) as int == s16(x));` | ✗ unknown |
| off R2 `assert((x as i16) as int == s16(x)) by (bit_vector);` | ✗ postcondition `r == (s16(x) < s16(y))` · ✘ `s16(old(x)) < s16(old(y))` |
| off R2 `assert((y as i16) as int == s16(y)) by (bit_vector);` | ✗ postcondition `r == (s16(x) < s16(y))` · ✘ `s16(old(x)) < s16(old(y))` |

Each bridge is needed: with one operand's cast unknown, the comparison is unknown.

### Worked combination

**W1 · R1 + R2:** an exec `match` over the guide's `Pick` (shift left by a masked amount, signed
minimum, unsigned minimum) against the spec `match` in `pick`. The verifier checks each exec arm,
knowing its variant, against `pick`'s arm for the same variant. The shift fact goes before the
match, where every arm sees it (R1). The signed arm needs both bridges (R2). The unsigned arm needs
nothing.

| Experiment | Verifier |
|---|---|
| off W1 `assert(y & 15u16 < 16u16) by (bit_vector);` | ✗ overflow `Pick::Shl => x << (y & 15),` · ✘ `y & 15 < 16` |
| off W1 `assert((x as i16) as int == s16(x)) by (bit_vector);` | ✗ postcondition `r == pick(*o, x, y)` |
| off W1 `assert((y as i16) as int == s16(y)) by (bit_vector);` | ✗ postcondition `r == pick(*o, x, y)` |

A failure in one arm is reported on the `ensures` and the whole `match`: the error does not say
which arm. The exercise is W1 with ten arms on `u32`.

## Part 2 · `Cpu::step`

Statement: executing a well-formed instruction `i` in place leaves the register file (the view
`self@`) equal to `isa_step(old(self)@, i)`.

### Reading the invariant

**R3 · `proof { use_type_invariant(self); }`** changes the **context**: the type invariant of
`self` is known from here on (E089). Without it, a value you are handed is just its fields. The
guide's sentinel slot 7 could hold anything, so reading the array does not give what `slot()` says
for `k == 7`. In the exercise, the spec reads x0 as 0 and the code reads `regs[0]`: the invariant
makes them agree. Placeholders: the guide's `Ring { slots: [u8; 8] }` with invariant
`slots[7] == 0xFF`, and `slot(s, k)`, which reads 0xFF for slot 7.

| Experiment | Verifier |
|---|---|
| probe `assert(self.slots[7] == 0xFF);` | ✗ unknown |
| off R3 `proof { use_type_invariant(self); }` | ✗ postcondition `r == slot(self.slots@, k)` |

The probe sits before the step: there the invariant is not known yet.

### Writing an array field

**R4 · `self.slots[k] = x;`** (an element write to an **array** field of a struct with a type
invariant) changes the **context**: afterwards `self.slots@` is the old one with entry `k` replaced
by `x`. It also adds a **goal** right there: the invariant of the new value. For `k != 7` that
follows from the old invariant, which `use_type_invariant(&*self)` supplies. A write that would
break the invariant, here a write to slot 7, fails with "value may fail to meet its declared type
invariant after assignment", and an `if` that skips that write removes the goal on that path. On a
`Vec` field the same `v[k] = x` fails however you prove it (M052: the invariant is checked at the
end of the call to `vec_index_mut`); on an array it is checked like a field assignment. Placeholders: the guide's
`stored(s, k, x)`, which ignores a store to slot 7.

| Experiment | Verifier |
|---|---|
| probe `self.slots[7] = x;` | ✗ unknown: value may fail to meet its declared type invariant after assignment |
| off R4 `self.slots[k] = x;` | ✗ postcondition `final(self).slots@ == stored(old(self).slots@, k, x)` |

The guide's `use_type_invariant(&*self)` and `if k == 7 { return; }` lines in `r4_store` carry no
`◀`: an `off` row can only name the error kinds of the table above (postcondition, overflow, ...),
and the error these two lines fix is not one of them (the probe row only says `✗ unknown`). Toggle
them anyway: comment out either one and save, and `r4_store` gives "value may fail to meet its
declared type invariant after assignment" on `self.slots[k] = x;`, with the ✔/✘ tree line
`(mut_ref_current(self)).slots.view().index(7) == 255`. Without the first, the verifier does not
know that the untouched slot 7 was 0xFF; without the second, the write may be to slot 7. The
exercise's `step` gives the same error on its write (the SKELETON's checkpoints).

The exercise combines R3 and R4: ask for the invariant once at the top, match on the instruction
form to get the destination and the value, then write unless the destination is x0.

## Traps

- **x0 has two halves.** The spec reads x0 as 0 (`reg`) and drops writes to it (`set_reg`). The code
  reads `regs[0]`, which equals 0 only through the invariant (R3), and must skip the write to x0
  (R4), or the invariant check on the write fails.
- **Ask for the invariant before the write, in `&mut self` form:** `use_type_invariant(&*self)`.
  Without it, the write fails the invariant check even for `rd != 0`: the verifier does not know
  that the untouched x0 was 0.
- **`b & 31` is not known to be below 32** (R1). Each exec shift by it gives "possible bit shift
  underflow/overflow" until one bit-vector fact says so. One fact before the `match` covers all
  three shift arms. Without it Verus shows two of the three errors and the note "not all errors
  may have been reported": a fix that silences the shown arms can still leave one failing.
- **A cast that does not fit is unknown outside bit_vector** (R2). `x as i16 < y as i16` says
  nothing about `s16(x) < s16(y)` until each cast is bridged. Flipping the sign bit also works:
  `(x ^ 0x8000) < (y ^ 0x8000)`, with one bridge per operand
  `assert((x ^ 0x8000u16) as int == s16(x) + 0x8000) by (bit_vector);`.
- **A cast after a shift needs parentheses.** `(x as i16) >> (k & 15) as u16` parses as a shift by
  `(k & 15) as u16` and fails to type-check ("expected `u16`, found `i16`"). Name the shifted
  value with a `let`, then cast it.
- **ADD and SUB need nothing:** `a.wrapping_add(b)` is known to be `wrap(a + b)` (M140).
- **An error on a `match` does not name the arm** (W1). On a copy, give the arm you suspect a
  `let` and an `assert` of the spec's value; "assertion failed" there confirms it.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| shift by a masked amount | `assert(k & 15u16 < 16u16) by (bit_vector);` before the shifts | R1 |
| compare words as signed in exec code | one bridge per operand: `assert((x as i16) as int == s16(x)) by (bit_vector);` | R2 |
| silence the "out of range" note of an exec cast | `(#[verifier::truncate] (x as i16))` | R2 |
| an exec `match` against a spec `match` | one exec arm per variant, each computing the spec's arm | W1 |
| the type invariant of `self` | `proof { use_type_invariant(self); }` (`&*self` in a `&mut self` method) | R3 |
| change one entry of an array field | `self.slots[k] = x;` after `use_type_invariant(&*self)` | R4 |
| a write the invariant forbids | skip it with an `if` on that path | R4 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
