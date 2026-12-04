# M120 · ISA invariants: x0, PC alignment, traps: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions, lemmas, `requires`/`ensures`, datatypes and `match`,
sequences and sequence update, lemma calls (M020, E105).
**New here:** `opaque` functions and `reveal`, nonlinear `%` facts proved with arithmetic
asserts, a `match` that gives each instruction its own lemma calls, and induction over a step
count (`{:induction false}`, `decreases n`).

**Symbols.** The core is a named subset of RISC-V's base integer ISA, RV32I or RV64I:

| Name | Meaning |
|---|---|
| `xlen` | the register width in bits, 32 (RV32) or 64 (RV64): `ValidXlen(xlen)` |
| `Pow2(k)` | 2^k, opaque; its ensures says `Pow2(k) >= 1` |
| word | an int in `0 .. Pow2(xlen) - 1`, the unsigned value of an xlen-bit register |
| `Wrap(xlen, v)` | `v % Pow2(xlen)`, opaque: v reduced to a word. Dafny's `%` is Euclidean, so the result is never negative (`-4 % 16 == 12`) |
| `XlenFacts(xlen)` | a frozen lemma, already proved: `Pow2(xlen) % 4 == 0` and `Pow2(xlen) > MTVEC`. Its facts are known only where you call it (R3) |
| `Pow2Grows(k)` | a frozen lemma, already proved: for `k >= 9`, `Pow2(k) % 4 == 0` and `Pow2(k) > MTVEC` (2^9 = 512 > 256). It is XlenFacts's proof; you need not call it |
| `x`, `Rd`, `Wr` | the register file (32 ints), a read (register 0 reads 0), a write (a write to register 0 is dropped) |
| pc | the byte address of the current instruction; instructions are 4 bytes, so it must stay a multiple of 4 |
| `MTVEC` | 0x100, the address of the trap handler (RISC-V's machine trap-vector register, fixed here) |
| trap | Jalr to a target that is not a multiple of 4 sets the pc to `MTVEC` and writes nothing, as RISC-V raises an instruction-address-misaligned exception (here without the CSRs `mepc`/`mcause`) |
| `WFInstr(i)` | Beq and Jal offsets are multiples of 4 (an assembler guarantees this) |
| `Run(xlen, s, prog, n)` | up to `n` steps of `prog: map<int, Instr>`, stopping at a pc with no instruction |
| `Inv(xlen, s)` | 32 registers, slot 0 holds 0, the pc is a 4-aligned word, every register holds a word |

Named deviations from RISC-V: Jalr does not clear bit 0 of its target; Beq/Jal offsets are
multiples of 4 rather than 2 (there are no compressed instructions); and Addi's `imm` and the
Beq/Jal/Jalr offsets are unbounded ints, where real RISC-V encodes sign-extended 12-, 13- and
21-bit fields (Addi and Jalr 12, Beq 13, Jal 21; E106 decodes the 12-bit one). The proof never
uses the field widths: every target and value is wrapped anyway.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails) |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny M120` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the ensures, then the Inv conjunct) | at that point the context does not give that conjunct; inside a `match` the error sits on the case's line | the lemma call that supplies the fact for that case (R3, R4) |
| Verification out of resource (WrapFacts) | the verifier gave up, here on nonlinear `%` and `*` | the arithmetic asserts of R2 and W1 |
| assertion might not hold | the asserted fact is not known there | the step that supplies it, e.g. `XlenFacts(xlen);` before an assert that needs `m % 4 == 0` |
| a precondition for this call could not be proved (+ the requires, then the Inv conjunct) | a lemma is called where its requires is not known | establish it first: in RunInv, StepInv before the recursive call |
| cannot prove termination; try supplying a decreases clause | a recursive call does not lower the default measure | `decreases n` (frozen on RunInv) |
| value does not satisfy the subset constraints of 'nat' | `n - 1` is passed as a `nat` where `n` may be 0 | guard the call with `n > 0` |

---

## Part 1 · `WrapFacts`

Statement: for a valid `xlen`, `Wrap(xlen, v)` is a word, and it has the same remainder mod 4 as
`v`. StepInv uses it to carry "the new pc is a multiple of 4" through the wrap.

### Opaque functions

**R1 · `opaque function` / `reveal Sat();`** changes the **context**. Outside a reveal, the verifier
knows only an opaque function's signature and ensures: not its body, not even on a literal like
`Sat(300)`. `reveal Sat();` adds the body from that line on, in that lemma only. A caller of the
lemma learns its ensures and never the body. In the exercise, `Wrap` and `Pow2` are opaque: the
verifier works with what WrapFacts and XlenFacts say about them instead of the `%` itself.
Placeholders: `v: int`; `Sat(v)` clamps `v` into 0..255.

| Experiment | Verifier |
|---|---|
| probe `assert Sat(300) == 255;` | ✗ unknown |
| off R1 `reveal Sat();` | ✗ postcondition `ensures 0 <= Sat(v) <= 255` |

### Arithmetic asserts

**R2 · an arithmetic `assert`** changes the **context**: it puts a term into the proof that the
verifier would not invent. A product of two variables is nonlinear, and facts about it are mostly
out of reach (the empty body runs out of resource). Rewritten so that a literal factor shows,
`8 * (q * (m / 8))`, it is a multiple of 8 by linear arithmetic. Placeholders: `q m: int` with
`m % 8 == 0`.

| Experiment | Verifier |
|---|---|
| probe `assert m == 8 * (m / 8);` | ✓ known |
| off R2 `assert q * m == 8 * (q * (m / 8));` | ✗ out of resource `lemma R2_Factor(q: int, m: int)` |

### Lemma calls

**R3 · a lemma call `L(e);`** changes the **context** by `L`'s ensures at `e`, and nowhere else. The
verifier never applies a lemma by itself, and a call at `a + 1` says nothing about `a`. In the
exercise: `XlenFacts(xlen)` in WrapFacts, and one `WrapFacts(xlen, e)` per `Wrap(xlen, e)` term in
StepInv. Placeholders: `a: int`.

| Experiment | Verifier |
|---|---|
| off R3 `R1_SatByte(a + 1);` | ✗ postcondition `ensures 0 <= Sat(a + 1) <= 255` |
| probe `assert 0 <= Sat(a) <= 255;` | ✗ unknown |

### Worked combination

**W1 · R2 twice:** what `% m` takes away from `v` is a multiple of 8 when `m` is. Name
`q := v / m`. Splitting `v` into `q * m` plus the remainder puts `q * m` into the proof, and the
second assert shows the factor 8 in it. Either assert alone runs out of resource.

| Experiment | Verifier |
|---|---|
| off W1 `assert v == q * m + v % m;` | ✗ out of resource `lemma W1_TakenAway(v: int, m: int)` |
| off W1 `assert q * m == 8 * (q * (m / 8));` | ✗ out of resource `lemma W1_TakenAway(v: int, m: int)` |

W1 is about the part that is taken away, `v - v % m`. WrapFacts asks about the part that is kept,
`v % m`, and about 4 instead of 8. Once the taken-away part is a multiple of 4, the remainders of
`v` and `v % m` mod 4 agree by linear arithmetic.

## Part 2 · `StepInv`

Statement: one `Step` of any well-formed instruction from a state satisfying `Inv` gives a state
satisfying `Inv`. The three invariants of the title are all in `Inv`: slot 0 holds 0 (x0), the pc is
a multiple of 4 (alignment), and the pc stays a word even when Jalr traps.

### One case per instruction

**R4 · `match op` in a lemma** changes the **goal list**: one goal per constructor. In each case the
verifier knows which constructor `op` is, with its fields named, so a function defined by `match`
(`Tick`, the exercise's `Step`) unfolds to that arm. Each case then needs only the lemma calls for
the terms of that arm. A case that needs nothing (`Hold`) stays empty. Placeholders:
`acc: int` with `0 <= acc <= 255`, `op: Op`.

| Experiment | Verifier |
|---|---|
| off R4 `R1_SatByte(acc + k);` | ✗ postcondition `ensures 0 <= Tick(acc, op) <= 255` |
| probe `assert op == Dec(k);` | ✓ known |
| off R4 `R1_SatByte(acc - k);` | ✗ postcondition `ensures 0 <= Tick(acc, op) <= 255` |

The error of a missing call is reported at the line of its case (`case Inc(k) =>`), so it tells
you which case to fix.

### Writing one slot

**R5 · a sequence update in a function body** changes the **context** where the function unfolds:
`t[k := v]` has `t`'s length, `v` at `k`, and every other slot unchanged. So "every slot holds a
byte" survives `Put` exactly when the written value is a byte. The caller must supply that fact,
here as a `requires`. A write to the padding slot 0 returns `t` itself. The exercise's `Wr` has the
same shape: slot 0 keeps its 0 with no step, and each written value needs its WrapFacts call.
Placeholders: `t: seq<int>`, `k: nat` with `k < |t|`, `v: int`.

| Experiment | Verifier |
|---|---|
| off R5 `requires 0 <= v <= 255` | ✗ postcondition `ensures forall j :: 0 <= j < \|t\| ==> 0 <= Put(t, k, v)[j] <= 255` |
| probe `assert Put(t, 0, v) == t;` | ✓ known |
| probe `assert \|Put(t, k, v)\| == \|t\|;` | ✓ known |

StepInv combines R3, R4 and R5: facts every case needs first (XlenFacts, and WrapFacts at
`s.pc + 4`), then `match i` with the remaining WrapFacts calls in each case.

## Part 3 · `RunInv`

Statement: every run of a program whose instructions are all well-formed keeps `Inv`, for any
number of steps `n`.

### Induction over the step count

**R6 · `{:induction false}` and a recursive call** change the **context**: the lemma's own ensures
at a smaller argument is known only after the call. **`decreases n`** changes the **goal list**:
every recursive call must lower `n`. Without it Dafny compares the parameters in order, `a` first,
and `a + 8` is not smaller than `a`. RunInv's frozen `decreases n` is there for the same reason: its
recursive call passes `Step(…)`, which is not smaller than `s`. Placeholders: `a: int` with
`a % 8 == 0`, `n: nat`.

| Experiment | Verifier |
|---|---|
| off R6 `decreases n` | ✗ termination `R6_HopAligned(a + 8, n - 1);` |
| probe `assert Hop(a + 8, n - 1) % 8 == 0;` | ✗ unknown |
| off R6 `R6_HopAligned(a + 8, n - 1);` | ✗ postcondition `ensures Hop(a, n) % 8 == 0` |

### Worked combination

**W2 · R4 + R6:** a byte counter stays a byte however many times it ticks. The step lemma (R4)
covers the first tick and supplies the recursive call's requires; the recursive call (R6) covers
the rest.

| Experiment | Verifier |
|---|---|
| off W2 `R4_TickByte(acc, op);` | ✗ precondition `W2_RepeatByte(Tick(acc, op), op, n - 1);` |
| off W2 `W2_RepeatByte(Tick(acc, op), op, n - 1);` | ✗ postcondition `ensures 0 <= Repeat(acc, op, n) <= 255` |

## Traps

- **`reveal Wrap();` does not replace the WrapFacts calls.** In StepInv, `reveal Wrap();
  XlenFacts(xlen);` in place of the WrapFacts calls (with or without an empty `match i`) gives
  "Verification out of resource (StepInv)": with `v % Pow2(xlen)` visible the verifier still has
  to rediscover WrapFacts's nonlinear argument for every wrapped term. Adding the reveal on top
  of a working proof does no harm (it still verifies); it just buys nothing.
- **A lemma call is not reused at another term.** `WrapFacts(xlen, s.pc + 4)` says nothing about
  `Wrap(xlen, s.pc + off)`; each wrapped term of a case needs its own call (R3).
- **The trap target is a constant, and it still needs a fact.** `MTVEC` is a word only because
  `Pow2(xlen) > MTVEC`. Without `XlenFacts(xlen)` the Jalr case fails on `s.pc < Pow2(xlen)`.
- **Jalr's aligned target needs no alignment proof.** The test `t % 4 != 0` that decides the trap
  already says the target is a multiple of 4 on the other path; that target only needs to be a
  word.
- **x0 costs nothing, if the write is dropped.** `Wr`'s arm for `rd == 0` returns the register file
  itself, so `s.x[0] == 0` survives every step with no proof step: the StepInv stub has no error
  on that conjunct.
- **The recursive call needs `n > 0`.** Guarding it with `s.pc in prog` alone gives "value does not
  satisfy the subset constraints of 'nat'" on `n - 1`. Follow Run's own test.
- **RunInv has `{:induction false}`.** Without your recursive call, nothing about later states is
  known (R6), and the errors look like StepInv's.
- **Nonlinear arithmetic runs out of resource rather than failing.** "Out of resource" on WrapFacts
  means a missing arithmetic step (R2, W1), not a false statement.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **To try a checkpoint**, edit a copy of `problem.dfy` and check it with `tools/check-file <copy>`
  (delete the copy afterwards).

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the body of an opaque function | `reveal F();` (from that line on, in that lemma) | R1 |
| a multiple of 4 from a product | `assert q * m == 4 * (q * (m / 4));` given `m % 4 == 0` | R2 |
| a lemma's ensures at a term | `L(e);` with that exact `e` | R3 |
| one proof per constructor | `match i case Add(rd, rs1, rs2) => … case Beq(…) => …` | R4 |
| a written slot keeps "all slots in range" | prove the written value in range | R5 |
| induction over a step count | `if n > 0 && … { StepLemma(…); L(next, n - 1); }` with `decreases n` | R6, W2 |
| split `v` by a divisor `m` | `var q := v / m; assert v == q * m + v % m;` | W1 |
| what `XlenFacts(xlen)` gives | `Pow2(xlen) % 4 == 0 && Pow2(xlen) > MTVEC` | |
| try one checkpoint | a copy of `problem.dfy`, checked with `tools/check-file <copy>` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
