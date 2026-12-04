# H075 · RV32I interpreter refines the ISA spec: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` and `proof fn` with `requires`/`ensures`, `spec fn`, enums, arrays
`[T; N]` and their view `a@`, `&mut self` methods with `old(self)`/`final(self)`. E111's
`assert(F) by (bit_vector) requires A;`, E112's casts that do not fit, E062's `Result`.
Nothing from other problems has to be copied: the decoders and the ALU are written here (M141
and M143 practise the same pieces), and the SKELETON gives the B- and J-immediate bit layouts
and two ways to write the signed compare. **New here:** splitting one large refinement
proof into helpers whose extra `requires` leaves one arm of the spec, a `wf` predicate kept by a
single write path, precise traps as early `return Err(..)`, a bit-vector range fact for an
array index, and branch/jump targets computed with `wrapping_add` from a decoded immediate.

**The model (this topic's convention).** Words are `u32`. `wrap(x)` is `x mod 2^32` as a `u32`;
`signed(x)` is the two's-complement value of a `u32` `x` (`x` if `x < 2^31`, else `x - 2^32`).
The ISA is a named subset of RV32I (RISC-V Unprivileged ISA 20191213): OP (ADD SUB SLL SLT SLTU
XOR SRL SRA OR AND), OP-IMM (ADDI SLTI SLTIU XORI ORI ANDI SLLI SRLI SRAI), LUI, AUIPC, JAL, JALR
and the six branches. Instructions arrive as raw 32-bit words `w`; the spec fns `opcode`,
`field_rd`, `funct3`, `field_rs1`, `field_rs2` and `funct7` cut out its fields, and `i_imm`,
`b_imm`, `j_imm` are the immediates as ints. There are 32 registers; x0 reads as 0
(`reg(regs, 0) == 0`) and a write to it is dropped (`set_reg(regs, 0, v) == regs`). The pc is a
`u32` byte address. `isa_step(s, w)` is `Ok(next state)` or a `Trap`: **Illegal** for a word
outside the subset (another opcode, or a funct3/funct7 the format does not define, such as SLLI
with `funct7 != 0`), **Misaligned** for a taken branch or jump whose target is not a multiple of
4. A trap changes nothing (a *precise* trap). `refines(s0, s1, w, r)` says that the result `r`
and the new state `s1` are what `isa_step(s0, w)` gives. The exec `Cpu` keeps the registers in a
`[u32; 32]` and the pc; `wf` says `regs[0] == 0`, so reading the array gives what `reg` says.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H075` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| function body check: Resource limit (rlimit) exceeded | the solver gave up on this function within its budget. Either the proof is too large (every arm of a big spec fn on every path), or a goal is false and the search for a proof ran long, or a true goal needs a link the solver did not find quickly | split the function into helpers whose `requires` leave one arm each (R4); assert the intermediate facts in the spec's exact form (R5); if it is still over, look for a false goal by removing code on a copy |
| postcondition not satisfied, pointing at `refines(..)` or a `match` over a spec result | the result or the new state differs from the spec's on some path. The ✔/✘ tree names the side: `r is Ok` / `r == Err(t)` (the wrong result) or `view() == s` (the wrong state) | the missing trap (R3), the wrong target, or a write on a trap path |
| `✘ … [rlimit exceeded]` inside a tree | that part was not decided within the budget; it may be true | as for "Resource limit exceeded" |
| precondition not met: index in bounds for this access | an array read or write `a[k]` with `k < a.len()` not known; a masked field is not known to be small outside bit_vector | one bit-vector range fact on the same expression (R1) |
| possible bit shift underflow/overflow | an exec shift `x << k` or `x >> k` whose amount is not known to be below the width; a masked amount `b & 31` is not known small outside bit_vector | one bit-vector range fact on the amount, `b & 31u32 < 32u32` (R1's kind of fact) |
| precondition not satisfied (at a call) | a `requires` of the called fn is not known there, such as `rd < 32` of a write helper | the same range fact, before the call |
| bitvector assertion not satisfied | the fact is false at that width, or a name in it is a `let` the bit-vector solver cannot see (E111) | restate the definition in the assert's `requires` |
| note: recommendation not met: value may be out of range of the target type | an exec cast that may not fit, such as `w as i32`. A note, not an error | none needed; `#[verifier::truncate]` silences it |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees Verus writes `final(self)` / `old(self)` of `&mut self` as
`mut_ref_future(old(self))` / `mut_ref_current(old(self))`, `old(x)` for a by-value parameter
`x` (it is just `x`), and an array read's index goal as `tmp% < (length(…))`.

---

## Part 1 · `step`

Statement: `step` executes one raw instruction word `w` on a `Cpu` with `wf`. It returns `Ok(())`
with the state `isa_step` gives, or `Err(t)` with the spec's trap `t` and the state unchanged, and
it keeps `wf`. The milestones (`alu_unit`, `retire`, `exec_op`, `exec_jalr`, `exec_branch`) are
helpers the SKELETON names; you may change or delete them.

### Splitting the proof by instruction format

**R4 · an extra `requires` that selects one arm** changes the **context**: in a helper that
`requires kind(c) == 1`, the spec fn `apply` reduces to its kind-1 arm, and the other arms are
never looked at. That keeps each helper's proof small; the caller proves the `requires` on its
branch and gets the helper's `ensures` back. Without the extra `requires`, the helper must be right
for every other kind too. In the exercise this is not a matter of taste: `step` with all of its
work in one body runs out of resources at the learner's `--rlimit 10` (measured one-body
versions needed 20 to 40, depending on how the body is written), while one helper per format
passes. Placeholders: the guide's `Panel`, its spec `apply` with
arms `put_arm` and `hop_arm`, a command `c: u16`.

| Experiment | Verifier |
|---|---|
| off R4 `kind(c) == 1,` | ✗ postcondition `match apply(old(self)@, c) {` · ✘ `(mut_ref_future(old(self))).view() == p` · ✘ `r == Err(f)` |

### The write path and its invariant

**R2 · `requires old(self).wf()` with `ensures final(self).wf()`** changes the **context** and the
**goal list**: the method may assume the invariant of the value it is handed and must give it
back. A guarded element write (`if k != 7 { self.cells[k as usize] = x; }`) keeps it; on the path
that skips the write, the goal is the old invariant itself, which only the `requires` supplies.
Writing unconditionally breaks both the invariant and the spec of the write. Placeholders: 8 byte
cells whose cell 7 is a sentinel holding `0xFF`; `stored(s, k, x)` ignores a write to cell 7.

| Experiment | Verifier |
|---|---|
| off R2 `old(self).wf(),` | ✗ postcondition `final(self).wf(),` · ✘ `(mut_ref_future(old(self))).wf()` |
| probe `self.cells[k as usize] = x;` | ✗ postcondition `final(self).wf()` · ✗ postcondition `final(self).cells@ == stored(old(self).cells@, k, x)` |

### Field ranges

**R1 · `assert((c >> 4u16) & 7u16 < 8u16) by (bit_vector);`** changes the **context**: afterwards
the masked field is known to be below 8. An array access `a[k]` adds the goal `k < a.len()`, and
outside bit_vector `&` has no arithmetic meaning, so without the fact the field could be anything.
Write the fact on the same expression the code computes (here `(c >> 4) & 7`), with suffixed
literals. One fact can carry several fields joined with `&&`. Placeholders: a command `c: u16`
whose bits 6..4 name a cell.

| Experiment | Verifier |
|---|---|
| probe `assert(k < 8);` | ✗ unknown |
| off R1 `assert((c >> 4u16) & 7u16 < 8u16) by (bit_vector);` | ✗ precondition `self.cells[k as usize]` · ✘ `tmp% < (length(self.cells))` |

### Precise traps

**R3 · an early `return Err(..)` before any write** changes the **goal** at that return. The
`ensures` `match spec { Ok(p) => r is Ok && final(self)@ == p, Err(f) => r == Err(f) && final(self)@
== old(self)@ }` asks a fault to return exactly the spec's error and to leave the state as it was.
Check first, write after: a write before the check breaks the `Err` arm, and also the `Ok` arm if
the code writes again later. Placeholders: `bump(p, k)` adds 1 to the cursor unless cell `k` holds
0, which is `Fault::Bad`.

| Experiment | Verifier |
|---|---|
| probe `self.cursor = self.cursor.wrapping_add(1);` | ✗ postcondition `Ok(())` · ✗ postcondition `return Err(Fault::Bad);` · ✘ `(mut_ref_future(old(self))).view().cursor == p.cursor` |
| off R3 `return Err(Fault::Bad);` | ✗ postcondition `match bump(old(self)@, k) {` · ✘ `r == Err(f)` · ✘ `!(r is Ok)` |

The `✘ !(r is Ok)` line is the tree's way of saying "the spec wanted an `Err` here, and `r` is
`Ok`".

### Targets from decoded immediates

**R5 · a decoded offset `d: u16` with `s16(d) == off(c)`** changes the **goal** of a target
computation. `p.wrapping_add(d)` is `wrap16(p + d)`, and `wrap16(p + s16(d))` is the same value,
since `s16(d)` and `d` differ by 0 or `2^16`. The verifier knows both facts by itself (the two
probes), so the int-level target `wrap16(p + off(c))` needs only the decoder's fact: one bit-vector
assert whose `requires` restates `d` (E111). `s16` and `off` return `int`: a bit-vector assert
may state an equation between int-valued spec fns of bit-vector arguments, as here. Inside a large helper
the solver still has to find that link among everything else; an `assert` of the target in the
spec's exact form (`assert(t == wrap16(p + off(c)));`) is free and hands it over. Placeholders: `s16`, `wrap16` (the 16-bit `signed`/`wrap`), and
`off(c)`, the high byte of `c` read as a signed byte.

| Experiment | Verifier |
|---|---|
| off R5 `assert(s16(d) == off(c)) by (bit_vector) requires d == ((c as i16) >> 8u16) as u16;` | ✗ postcondition `t == wrap16(p + off(c)),` |
| probe `assert(p.wrapping_add(d) == wrap16(p + d));` | ✓ known |
| probe `assert(wrap16(p + s16(d)) == wrap16(p + d));` | ✓ known |

### Worked combinations

**W1 · R1 + R2 + R3 + R5:** the guide's kind-2 command, "hop", as one helper with
`requires kind(c) == 2` (R4). The cell index is in range (R1); the target comes from the decoded
offset (R5); an odd target faults before anything is written (R3); the old cursor's low byte is
read before the cursor moves, and stored with a guarded write that keeps `wf` (R2). Reading
before writing matters whenever the value written depends on the state the write changes.

| Experiment | Verifier |
|---|---|
| off W1 `assert((c >> 4u16) & 7u16 < 8u16) by (bit_vector);` | ✗ precondition `self.cells[k as usize] = (p & 0xFF) as u8;` · ✘ `tmp% < (length((mut_ref_current(self)).cells))` |
| off W1 `assert(s16(d) == off(c)) by (bit_vector) requires d == ((c as i16) >> 8u16) as u16;` | ✗ postcondition `Ok(())` · ✗ postcondition `return Err(Fault::Odd);` · ✘ `(mut_ref_future(old(self))).view().cursor == p.cursor` · ✘ `r == Err(f)` |
| off W1 `return Err(Fault::Odd);` | ✗ postcondition `match apply(old(self)@, c) {` · ✘ `r == Err(f)` · ✘ `!(r is Ok)` |

Without the decoder fact both returns fail: the verifier knows neither whether the target is odd
nor what it is.

**W2 · R4:** the dispatcher. It tests the kind with the spec's own mask (`c & 0xF`), returns each
helper's result, and returns `Fault::Bad` for every other kind; each call's `requires` holds on its
branch.

| Experiment | Verifier |
|---|---|
| off W2 `return self.w1_hop(c);` | ✗ postcondition `match apply(old(self)@, c) {` · ✘ `r is Ok` · ✘ `f is Bad` |

The exercise is W1 six times and W2 once: one helper per instruction format, each with W1's
order (ranges, decode, traps, one write), and a dispatch on the opcode.

## Traps

- **One body for all of `step` runs out of resources** ("Resource limit (rlimit) exceeded" on
  `step`, measured at the learner's `--rlimit 10` with every helper written; the one-body
  versions measured needed 20 to 40, depending on how the body is written).
  Split by format first (R4), not after the proof is written.
- **A false goal in a large helper can also look like "Resource limit exceeded"**, or like
  `✘ … [rlimit exceeded]` in a tree, instead of a plain "postcondition not satisfied". Measured:
  OP without its Illegal test reports only the resource limit. If a small helper hits the limit,
  add the target asserts (below), then suspect the code.
- **`&` has no arithmetic meaning outside bit_vector** (R1): `(w >> 15) & 0x1F` is not known to be
  below 32, so the register read fails. One bit-vector fact per helper, on the code's expression.
- **A trap must come before every write** (R3). With JALR's Misaligned test moved after the write,
  the trap arm fails: the state changed.
- **Read before you write.** JALR's target uses rs1 and its link goes to rd; for `jalr x1, 0(x1)`
  they are the same register. Writing the link first jumps to the wrong place.
- **x0 is dropped, not written.** The write path skips `rd == 0`; an unconditional write breaks
  both `wf` and `set_reg` ("postcondition not satisfied" on both of the write helper's clauses).
  A branch writes no register: give the write path register 0.
- **Illegal is part of the spec.** OP accepts funct7 `0x00`, and `0x20` only for SUB and SRA;
  OP-IMM's SLLI needs funct7 `0x00`, and SRLI/SRAI `0x00`/`0x20`; JALR needs funct3 0; branches
  reject funct3 2 and 3. A missing test fails `refines(..)`, as "postcondition not satisfied"
  with `✘ r == Err(t)` (OP-IMM) or as the resource limit (OP).
- **The immediates are ints, the code adds `u32`s.** Decode each into a `u32` `r` with
  `signed(r) == i_imm(w)`, proved by one bit-vector assert that restates `r` (R5; the
  SKELETON lists where each immediate bit comes from), then `wrapping_add`. The OP-IMM operand is `wrap(i_imm(w))`, which is that same `r`.
- **Asserting each target in the spec's form is optional, and cheap** (JAL:
  `assert(t == wrap(pc + j_imm(w)));`, JALR: `assert(t == wrap(a + i_imm(w)) & 0xFFFF_FFFE);`,
  a taken branch: `assert(t == wrap(pc + b_imm(w)));`). Each verifies with nothing more.
  Measured: the reference with all three removed passes under every file name tried; an
  earlier version of it ran out of resources on the JALR helper under some file names
  and passed under others. If a helper hits the limit with nothing false in it, these asserts
  are the first thing to add.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a masked field as an array index | `assert((c >> 4u16) & 7u16 < 8u16) by (bit_vector);` | R1 |
| keep a struct invariant across a `&mut self` method | `requires old(self).wf(), … ensures final(self).wf(), …` | R2 |
| skip the write that would break it | `if k != 7 { self.cells[k as usize] = x; }` | R2 |
| a precise fault | `if bad { return Err(Fault::Bad); }` before any write | R3 |
| spec of a faulting method | `match spec(old(self)@, …) { Ok(p) => r is Ok && final(self)@ == p, Err(f) => r == Err::<(), Fault>(f) && final(self)@ == old(self)@ }` | R3 |
| a helper that sees one arm of a big spec fn | `requires …, kind(c) == 1,` | R4 |
| a decoded offset with its int meaning | `assert(s16(d) == off(c)) by (bit_vector) requires d == …;` | R5 |
| a target from an offset | `p.wrapping_add(d)`: equals `wrap16(p + s16(d))` with nothing to prove | R5 |
| a whole helper: ranges, decode, faults, one write | W1's order | W1 |
| dispatch to helpers | `if kd == 1 { return self.r4_put(c); }` … `Err(Fault::Bad)` | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
