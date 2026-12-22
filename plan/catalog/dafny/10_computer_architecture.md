# Dafny 10 · Computer architecture

Catalog section for `dafny/medium|hard/10_computer_architecture/` (warm-ups in `dafny/easy/`). Part of `plan/BUILD_SPEC.md`; index and change log in [`../dafny.md`](../dafny.md). Source: catalog run, reviewed.

## Topic conventions

**Topic conventions** (from pilot E104–E106, M117; learner-checked on M117)

- **Frozen names; repeat them exactly.** The register file is `Rd(rf: seq<int>, r: nat): int` (`if r == 0 then 0 else rf[r]`) and `Wr(rf, rd, v)`, whose solution is `if rd == 0 then rf else rf[rd := v]`. Use these names, not the catalog's `ReadReg`/`WriteReg`. Both require `|rf| == 32 && r < 32`. ISA problems may add `Wrap` to the value inside `Wr`, but the x0 arm stays `rf` itself. Never write `rf[0 := 0]`.
- **Signed values are ghost and named by width.** `ghost function Signed(x: bv8): int { if x < 0x80 then x as int else x as int - 256 }`, plus `Signed12`/`Signed32` for other widths. `x as int` is always the unsigned value; say so in the GOAL.
- **Flag and condition shapes.** Flags are `datatype Flags = Flags(n: bool, z: bool, c: bool, v: bool)`, returned as `(s: bv8, f: Flags)`, not as five separate outputs. Conditions are `datatype Cond = EQ | NE | LT | GE | GT | LE | LO | HS | HI | LS`, with `ghost predicate Holds(cc, a, b)` and `function Taken(cc, f)`. Use ARM conventions: C means no borrow (`a as int >= b as int`). V is pinned only by `(f.n != f.v) == (Signed(a) < Signed(b))`.
- **Channel, crash and leakage models: none in the pilot.** Nondeterminism follows the Modeling rules: every choice is a step or lemma parameter. Arithmetic and flags use bv8. bv32 is used only for pure masking and shifting. Shift amounts are bitvectors (`(i as bv5) * 8`), never nat.
- **File layout.** problem.dfy and solution.dfy have no module and no includes; the guide is `module <ID>Guide { … }`.
  - Header line: `// <ID> | <Title> | <time> | <constructs…>, computer architecture`.
  - Then `// GOAL`, an optional `// BANNED: …` line, and `// GUIDE`. Signatures, frozen functions and frozen lemmas go between `// BEGIN SPEC` and `// END SPEC`. The hole is a body like `rf // TODO`, `0 // TODO`, `false // TODO`, or an empty method body.
  - HINTS: H1 is a nudge, H2 the plan, H3 the literal answer. The solution adds one `// WHY:` comment.
- **Tests are frozen lemmas with empty bodies `{}`** (`WrSpec`, `SignExtendSpec`, `RoundTrip`, `LaneOfAssemble`). The hole is the function, so errors appear at the lemma.
  - Put `ensures |F(..)| == 32` first: it is needed before any indexing.
  - A slot that no reader sees needs its own `ensures` on `F(..)[0]`. Without it, `rf[rd := v]` passes every read.
  - A multi-flag method carries `{:isolate_assertions}` so that each wrong flag is reported on its own `ensures`.
- **Bans.** Use `BANNED: as` when the code needs no width conversion (M117). Use `BANNED: int, nat` when it must widen or narrow (E105). The catalog's plain `BANNED: int` is too weak. A compiled copy of the ghost function that adds up bit weights still dodges `as`; name it as a Trap.
- **SKELETON.** Write `/* SKELETON · <Name>` with numbered steps, each ending in right-aligned entry refs (`R1`, `R2, R4, W1`).
  - Then a `Checkpoints.` paragraph. Each checkpoint gives a concrete wrong body and the exact verifier text, usually "a postcondition could not be proved on this return path", plus the `ensures` it points to.
  - Other exact messages: "value to be converted might not fit in bv8"; "literal (8) is too large for the bitvector type bv2"; "ghost variables such as v are allowed only in specification contexts"; `./check`'s "banned for this problem: as".
  - Point learners to `tools/check-file <copy>` for trying checkpoints.
- **Guide objects are narrower, or the dual of the exercise.** Never use the exercise's own formula.
  - Pilot pairs: a bv4 ALU with ghost `U4`/`S4` written as bit-weight sums (no `as` when the exercise bans it); the flags of `+` (W1) for an exercise on `-`; `Sign = Neg | Zero | Pos` instead of `Cond`.
  - Also: a 1-based table `At(s, k)` with padding slot 0 instead of the register file; bv8→bv16 instead of bv12→bv32; 16-bit halves (`Half`, `Join`, a bv1 index) instead of byte lanes.
- **Measured facts** (5M; numbered probes are in the catalog's probe table):
  - Pure bitvector goals at bv8, and pure mask/shift goals at bv32, close with empty bodies.
  - Mixing bitvectors with int (nat lane index, int round trip, bv32 flags, a separate `V == (Signed(a)-Signed(b) != Signed(s))` ensures, probe p49) runs out of resource.
  - Callers see only a method's ensures (R5). A function's body unfolds.
  - An empty method stub gives "out-parameter … might be uninitialized".
- **Recurring traps for every Traps section:**
  - Precedence, tightest first: `as`, then `& | ^`, `*`, `+ -`, `<< >>`, comparisons. Parenthesise every shift.
  - Narrowing needs a mask. `>>` is a logical shift.
  - `<` on bitvectors is unsigned order.
  - A frozen multi-case method gives one error for all its cases. Show the `TryGT` copy trick for testing one case.
- **What the learner flagged.** M117 passed on the first run, in 10–15 min: use measured times in headers, not the catalog's 8–12. But the R4 text and the Traps bullet stated the subtraction overflow rule in words, so V became a translation, not a derivation.
  - Later problems: do not state the exercise's own rule in R entries or Traps. Give the dual and let the learner derive it.
  - If the derivation needs an xor between two operands (rather than between an operand and the result), include such an example in the guide.


**Scope:** Computer architecture as verified state machines in Dafny: bit-level datapath pieces (sign extension, byte lanes, ALU flags, adders, ECC), the semantics and encoding of a tiny RISC ISA and a machine-code proof on it, pipelines that refine the single-cycle ISA (Burch-Dill flushing with bypass, stalls and speculation), register renaming and caches that refine plain storage (one level, then an inclusive two-level hierarchy), MSI/MESI and directory coherence, SC vs TSO litmus tests, a GPU SIMT reconvergence stack, and a DRAM open-page scheduler under named timing rules. Out of scope: generic bit tricks (existing M30), binary encodings as such (existing M42), stack-machine compilers (existing H07), virtual memory/OS, lock algorithms and distributed protocols (other topics), and anything about liveness or performance beyond what a safety spec can state.

**Libraries and features:** Dafny 4.11.0 core only (no standard library): bitvector types bv2/bv5/bv8/bv12/bv16/bv32 with & | ^ ! << >> and `as` conversions; datatypes with update `d.(f := v)`; seq/set/map; `ghost function`/`ghost predicate` (compiled code cannot call them); `opaque` + `reveal`; `{:induction false}`; `{:isolate_assertions}` (not in the checker's Dafny forbidden list); `seq(n, k requires 0 <= k < n => e)` comprehensions; set comprehensions over datatype values; the card-level `BANNED:` line (tools/check.py banned_hits, applies to Dafny, skips spec regions).

**Modeling rules** (every problem in this topic states these):

- Safety only. Theorems are inductive invariants, refinement (commuting diagrams that allow stuttering), partial correctness, and existence witnesses for outcomes that are allowed. No liveness, fairness or 'eventually'. A litmus outcome that is allowed is shown by giving an explicit finite trace.
- One step function equals one clock cycle or one atomic transaction. Time is an integer cycle counter (nat/int). Timing parameters are named constants frozen in the spec (for example tRCD = 3).
- Nondeterminism is explicit. Every choice (which cache acts, which message is delivered, which free register, which branch predictor) is a parameter of the step function or of the lemma, and the lemma quantifies over all of them. Guards are `requires` clauses or Option-returning steps.
- Resource limits: learners are checked at 10M, solutions must pass the strict 5M. Every probe cited below was re-run at 5M unless it says otherwise.
- Bitvector budget: bv32 arithmetic mixed with comparisons or width conversions runs out of resource. Arithmetic and flag problems use bv8 (bv16 at most for bit-field decode). bv32 is allowed only for pure masking and shifting (sign extension, byte lanes). Register VALUES in ISA and pipeline models are `int`, kept in range by an explicit Wrap(v) = v % 2^32 (ISA) or unbounded (pipelines), never `real`.
- Register file: a seq<int> of fixed length (8 or 32). x0 is hardwired: reading register 0 returns 0, and writing it changes nothing. Every ISA/pipeline spec states this through frozen Rd/Wr functions.
- ISA problems use a byte-addressed pc (aligned to 4, branch/jump offsets multiples of 4, JALR to a misaligned target traps to MTVEC = 0x100 without writing rd; JALR does not clear bit 0, which is a named deviation from RV32I). Pipeline problems use pc as an index into `prog: seq<Instr>`; the ISA halts (stutters) when pc >= |prog|.
- Burch-Dill convention for every pipeline: Flush(p) is the ISA state reached by completing every in-flight instruction that would commit. Correctness is Flush(PStep(p)) == IStep(Flush(p)), or == Flush(p) for a stutter cycle. A frozen FlushEmpty lemma (an empty pipeline flushes to ISA(p.fpc, p.x, ...)) and a frozen 'every empty pipeline satisfies Inv' lemma pin Flush and Inv so that trivial abstractions and Inv = false fail.
- Caches: small fixed instances (16-word memory, direct-mapped, index = a % LINES, tag = a / LINES). Correctness is refinement of a plain memory seq<int> through a View/abstraction function. Every learner-written View is pinned by an Init lemma and a write-back-everything lemma (after it, mem == View).
- Coherence: MSI/MESI mediums use 3 caches, one memory word, and an atomic snooping bus with no transient states. The directory hard uses N = |st| caches, a reliable, unordered, non-duplicating network modelled as set<Msg> (at most one message per kind and cache), and a directory that serializes requests (busy flag). Data-value correctness is stated against a ghost `last` value or an abstraction function.
- Memory models: SC is the interleaving of atomic per-thread instruction steps. TSO (a named subset of x86-TSO) has a per-thread FIFO store buffer (seq), loads that forward from the youngest matching store in the thread's own buffer and otherwise read memory, and a nondeterministic Drain step that writes the oldest entry. No fences or RMW unless stated.
- GPU (named subset of the SIMT immediate-post-dominator stack): warp size 32, lane masks are set<Lane> with Lane = l: nat | l < 32 (bv32 masks run out of resource inside quantified stack invariants), and the stack is seq<Entry(pc, rpc, mask)> with the launch mask at the bottom.
- DRAM (named subset of DDR timing): one bank, at most one command per cycle (strictly increasing timestamps), commands ACT(row)/RD(col)/PRE, and only the rules tRCD (ACT->RD), tRAS (ACT->PRE) and tRP (PRE->ACT). Legality is a frozen predicate over a timestamped command trace.
- Spec functions that encode the 'golden' behaviour (Encode, Signed, Arch, last) are `ghost`, so compiled code cannot call them. Ghost alone does not stop a learner from re-implementing them as a compiled function (probe r01), so a problem whose lesson is the bit-level circuit also carries `BANNED: int` on its card (the spec region may still use int).
- Learner-designed objects (Inv, View, Abs, Flush, Fwd, Decode) have their signatures in a spec region and their bodies as holes. Frozen lemmas (Init => Inv, Inv preserved by every step, Inv => the safety property, plus pinning lemmas) rule out true, false and constant bodies.
- Spec lemmas that Dafny might prove by automatic induction are marked {:induction false}. No spec lemma may be provable with an empty body against the stub.

| ID | Title | Tier | Time | Was |
|---|---|---|---|---|
| E104 | Register file with hardwired x0 | easy | 1-2 min |  |
| E105 | Sign-extend a 12-bit immediate | easy | 2-3 min |  |
| E106 | Little-endian byte lanes | easy | 2-3 min |  |
| M117 | ALU subtract flags and signed branches | medium | 8-12 min |  |
| M118 | Ripple-carry adder equals + | medium | 10-15 min |  |
| M119 | Instruction decode round trip | medium | 15-20 min |  |
| M120 | ISA invariants: x0, PC alignment, traps | medium | 15-20 min |  |
| M121 | Three-stage pipeline with a bypass | medium | 15-20 min |  |
| M122 | Register renaming and the free list | medium | 12-18 min |  |
| M123 | MSI coherence: single writer, many readers | medium | 12-18 min |  |
| M124 | MESI without a ghost history | medium | 12-18 min |  |
| M125 | Store buffering: SC forbids, TSO allows | medium | 15-20 min |  |
| M126 | SIMT reconvergence stack | medium | 12-18 min |  |
| M289 | A write-back cache refines memory | medium | 15-20 min |  |
| H067 | Parallel-prefix (Sklansky) adder | hard | 60-120 min |  |
| H068 | Verifying a machine-code loop | hard | 30-60 min |  |
| H069 | Four-stage pipeline with load-use stall | hard | 45-90 min |  |
| H070 | Speculative fetch with any branch predictor | hard | 60-120 min |  |
| H071 | Directory MSI with invalidation messages | hard | 60-120 min |  |
| H072 | TSO store buffers and message passing | hard | 45-90 min |  |

#### E104 · Register file with hardwired x0

`register_file_x0` · easy · 1-2 min

- **Spec:** Given the frozen `function ReadReg(rf: seq<int>, r: nat): int requires |rf| == 32 && r < 32 { if r == 0 then 0 else rf[r] }`, implement `function WriteReg(rf: seq<int>, rd: nat, v: int): seq<int> requires |rf| == 32 && rd < 32` (body hole, placeholder `rf`). The frozen lemma WriteRegSpec(rf, rd, v, r) (r < 32) states |WriteReg(rf, rd, v)| == 32, WriteReg(rf, 0, v) == rf (writes to x0 are dropped, not stored in slot 0), and ReadReg(WriteReg(rf, rd, v), r) == (if rd != 0 && r == rd then v else ReadReg(rf, r)).
- **Constructs:** seq update `s[i := v]`, if-then-else expression, the x0 convention
- **Notes:** Placeholder body `rf` fails the clause for rd != 0; the body `rf[rd := v]` fails WriteReg(rf, 0, v) == rf. The spec lemma has an empty body and is proved automatically once WriteReg is right, which is fine because the hole is the function. Introduces the x0 convention every later ISA/pipeline problem freezes.

#### E105 · Sign-extend a 12-bit immediate

`sign_extend_imm12` · easy · 2-3 min

- **Spec:** Implement `function SignExtend(imm: bv12): bv32` (body hole, placeholder 0). The frozen lemma SignExtendSpec(imm) states SignExtend(imm) & 0xFFF == imm as bv32 (the low bits are kept) and (SignExtend(imm) as int) == (if imm as int < 2048 then imm as int else imm as int + 0x1_0000_0000 - 4096), i.e. the result is the 32-bit two's complement encoding of the immediate's signed value. Card: `BANNED: int` (so the body is written with bit operations, not by converting through int).
- **Constructs:** bv12/bv32 types, widening `as bv32`, `&`/`|` with hex literals, `as int` gives the unsigned value
- **Notes:** Probe p01 (re-run at 5M) verified the int clause with an empty lemma body once the body is `if imm & 0x800 == 0 then imm as bv32 else (imm as bv32) | 0xFFFF_F000`; that body contains no `int`, so the ban only blocks an int round trip. NOTE on the card: `as int` on a bitvector is the unsigned value.

#### E106 · Little-endian byte lanes

`byte_lanes_little_endian` · easy · 2-3 min

- **Spec:** Implement `function Lane(w: bv32, i: bv2): bv8` (body hole), the i-th byte of w in little-endian order. Frozen: `Assemble(b0, b1, b2, b3: bv8): bv32 = b0 | b1 << 8 | b2 << 16 | b3 << 24` (each widened to bv32), and lemmas RoundTrip(w): Assemble(Lane(w,0), Lane(w,1), Lane(w,2), Lane(w,3)) == w, and LaneOfAssemble: Lane(Assemble(b0,b1,b2,b3), i) is b_i for each i (four ensures).
- **Constructs:** narrowing `as bv8` needs a mask first, shift amount type
- **Notes:** Traps for the NOTE line: `(w >> k) as bv8` without `& 0xFF` gives 'value to be converted might not fit in bv8'; `8 * i` in bv2 wraps to 0, so write `(i as bv5) * 8`; a nat index with `8 * i` resolves but RoundTrip runs out of resource. Verified with the bv2 index (p04, 5M).

#### M117 · ALU subtract flags and signed branches

`alu_subtract_flags` · medium · 8-12 min

- **Spec:** 8-bit ALU. Frozen `ghost function Signed(x: bv8): int` (two's complement value). Implement `method SubFlags(a: bv8, b: bv8) returns (s: bv8, n: bool, z: bool, c: bool, v: bool)` with ensures s == a - b, n == (s >> 7 == 1), z == (s == 0), c == (a as int >= b as int) (ARM convention: carry = no borrow), and (n != v) == (Signed(a) < Signed(b)), which is the condition BLT tests; V is thereby pinned to the signed-overflow flag. Card: `BANNED: int`, so the flags must be computed with bit operations.
- **Constructs:** bv8 xor/and/shift, ghost spec functions vs compiled code, unsigned vs signed order on bitvectors
- **Notes:** Without the ban, a learner can re-implement Signed as a compiled function and write `v := (MySigned(a) < MySigned(b)) != n` (probe r01 verifies), which dodges the lesson. With `BANNED: int` the intended answer is V = ((a ^ b) & (a ^ s)) >> 7 (p50, 5M); the bit-level alternative `v := ((a ^ 0x80) < (b ^ 0x80)) != n` is also acceptable. Stub v := false fails one postcondition. Do NOT add `v == (Signed(a) - Signed(b) != Signed(s))` (out of resource, p49) and do NOT use bv32 (p09). The guide can show SLt(a,b) <=> (a ^ 0x80) < (b ^ 0x80).

#### M118 · Ripple-carry adder equals +

`ripple_carry_adder` · medium · 10-15 min

- **Spec:** Bits are seq<bool>, least significant first, with frozen B(b) = (if b then 1 else 0) and Val(s) = if |s| == 0 then 0 else B(s[0]) + 2 * Val(s[1..]). Frozen full-adder functions FASum(x,y,c) = (x != y) != c and FACarry(x,y,c) = (x && y) || (c && (x != y)), and the circuit `Ripple(a, b, c)` (|a| + 1 output bits, the last being the carry-out), defined by recursion on a[1..]. Prove `lemma {:induction false} RippleCorrect(a, b, c) requires |a| == |b| ensures |Ripple(a, b, c)| == |a| + 1 && Val(Ripple(a, b, c)) == Val(a) + Val(b) + B(c)` for every width.
- **Constructs:** structural induction on seq<bool>, full-adder case lemma, seq slice extensionality
- **Notes:** Probe p12 (5M): solution = recursive call + FullAdder(a[0], b[0], c) lemma + `assert r[1..] == Ripple(a[1..], b[1..], FACarry(...))`; empty body fails. Trap: `x != y != c` is a resolution error. Not a duplicate of M42 (binary round trip): this is about a circuit computing +, at every width. The Sklansky hard reuses Val/Ripple.

#### M119 · Instruction decode round trip

`instruction_decode_round_trip` · medium · 15-20 min

- **Spec:** Toy 16-bit ISA encoding: [15:12] opcode, [11:8] rd (or branch offset), [7:4] rs1, [3:0] rs2 (or imm4); `datatype Instr = Add(rd, rs1, rs2) | Sub(...) | Addi(rd, rs1, imm) | Beq(rs1, rs2, off)` with bv16 fields, WF(i) meaning every field < 16, and frozen ghost Encode (opcodes 1-4). Implement `function Decode(w: bv16): Option<Instr>` and prove RoundTrip: WF(i) ==> Decode(Encode(i)) == Some(i), and NoJunk: Decode(w) == Some(i) ==> WF(i) && Encode(i) == w (the decoder accepts exactly the encodings; opcodes 0 and 5-15 decode to None).
- **Constructs:** bit-field extraction with shift/mask, datatype construction from fields, splitting bitvector proofs into per-opcode lemmas
- **Notes:** One lemma covering all opcodes is out of resource even at 10M (p20, p21, p23). One lemma per opcode (p24, 5M: `assert w == (1 << 12) | (a << 8) | (b << 4) | c; Fields(1, a, b, c); assert w >> 12 == 1; assert Decode(w) == Some(...)`) plus per-opcode NoJunk lemmas using a Split(w) lemma verify. This budget lesson goes in the cheatsheet Traps. bv16 toy layout, not RV32: the 32-bit version with bv5 fields is out of resource (p14, p15).

#### M120 · ISA invariants: x0, PC alignment, traps

`isa_step_invariants` · medium · 15-20 min

- **Spec:** Frozen toy RISC ISA: State(pc: int, x: seq<int>) with 32 registers, XLEN = 2^32, Wrap(v) = v % XLEN, x0 hardwired through Rd/Wr (Wr wraps the value), instructions Add, Addi, Beq(rs1, rs2, off), Jal(rd, off), Jalr(rd, rs1, imm), where Jalr to a target t = Wrap(rs1 + imm) with t % 4 != 0 traps to MTVEC = 0x100 without writing rd, and every pc update is wrapped. WFInstr requires Beq/Jal offsets to be multiples of 4; Run(s, prog: map<int, Instr>, n) steps until n == 0 or pc !in prog. Inv(s) = |x| == 32, x[0] == 0, pc % 4 == 0, pc and all registers in [0, XLEN). Prove StepInv: Inv(s) && WFInstr(i) ==> Inv(Step(s, i)), and `{:induction false}` RunInv: Inv(s) && all instructions in prog are WF ==> Inv(Run(s, prog, n)).
- **Constructs:** match over an instruction datatype, modular-arithmetic helper lemma, induction over a step count
- **Notes:** Probe p25 (5M): StepInv with an empty body is out of resource. The solution path WrapAlign(v): Wrap(v) % 4 == v % 4 && 0 <= Wrap(v) < XLEN (via v == q * XLEN + Wrap(v) and XLEN == 4 * 2^30) plus WrInv(s, r, v) and per-case calls verifies. Run needs `decreases n`. The machine-code hard reuses this ISA.

#### M121 · Three-stage pipeline with a bypass

`three_stage_bypass_pipeline` · medium · 15-20 min

- **Spec:** Frozen ISA: ALU-only instructions Alu(op, rd, rs1, rs2) on 8 int registers with x0 hardwired, pc an index into prog: seq<Instr>, IStep halting (stuttering) when pc >= |prog|, IRun = n-fold IStep. Frozen pipeline: Pipe(fpc, x, d: Option<Instr>, w: Option<WB(rd, val)>); each PStep commits w to x, executes d in EX reading operands through `Fwd(p, r)`, and fetches prog[fpc] when fpc < |prog|; frozen Inv(prog, p) = |x| == 8 && fpc <= |prog| && (d present ==> fpc >= 1 && d == prog[fpc - 1]). The learner writes the bodies of `Fwd` (the bypass network) and `Flush(p): ISA`, and proves frozen lemmas FlushEmpty (d and w None ==> Flush(p) == ISA(p.fpc, p.x)), Commute (Inv(prog, p) ==> Inv(prog, PStep(prog, p)) && Flush(PStep(prog, p)) == IStep(prog, Flush(p))), and `{:induction false}` RunRefines: Inv(prog, p) ==> Flush(PRun(prog, p, n)) == IRun(prog, Flush(p), n).
- **Constructs:** Burch-Dill flushing abstraction, commuting diagram, bypass design, Option latches, induction over cycles
- **Notes:** Probes p40/p41 (5M): once Flush (commit w, then execute d; pc = fpc, NOT fpc - 1) and Fwd are right, Commute verifies with an empty body, so the work is designing Fwd and Flush plus the Run induction. A wrong Fwd (e.g. ignoring w) fails Commute, so Fwd is pinned through Commute. Traps: forwarding from a WB latch whose rd == 0 must still give 0; Flush with pc = fpc - 1 fails Commute at the end of the program. Distinct from the 4-stage hard (no memory, no stall) and the speculative hard (no control flow).

#### M122 · Register renaming and the free list

`register_renaming_free_list` · medium · 12-18 min

- **Spec:** 4 architectural and 8 physical registers. R(rat: seq<nat>, free: set<nat>, prf: seq<int>). Exec(s, op, rd, a, b, p) (requires p in s.free) reads prf[rat[a]] and prf[rat[b]], writes the result to prf[p], maps rd to p, removes p from free, and adds the old rat[rd] to free. Frozen ghost Arch(s) = seq(4, r => prf[rat[r]]) and an architectural ArchStep(regs, op, rd, a, b). The learner writes Inv and proves InitInv (rat = [0,1,2,3], free = {4,5,6,7}, |prf| == 8), ExecOk: Inv(s) && p in s.free ==> Inv(Exec(...)) && Arch(Exec(...)) == ArchStep(Arch(s), ...), and FreeNonEmpty: Inv(s) ==> exists p :: p in s.free (renaming never runs out).
- **Constructs:** invariant design with injectivity, set difference/union, set cardinality, abstraction function to the ISA register file
- **Notes:** Probe p30 (5M): with Inv = lengths + ranges + rat injective + rat[r] !in free + |free| == NP - NA, all lemmas verify with empty bodies. Without injectivity, freeing rat[rd] could free a register that is still mapped, and Arch correctness and the cardinality clause fail. FreeNonEmpty forces the cardinality clause. Microarchitecture, not ISA.

#### M123 · MSI coherence: single writer, many readers

`msi_coherence_three_caches` · medium · 12-18 min

- **Spec:** Three caches, one memory word, atomic snooping bus (no transient states). Sys(st: seq<MSI>, data: seq<int>, mem: int, ghost last: int), with frozen Load(s, c) (GetS from I: a dirty M owner writes back and drops to S; returns (state, value)), Store(s, c, v) (GetM: every other cache goes to I, st[c] := M, last := v) and Evict(s, c) (M writes back). The learner writes `Inv` and proves InitInv (all I, mem == last), LoadOk (Inv preserved and the loaded value == s.last), StoreOk, EvictOk, and Safe: Inv(s) ==> SWMR(s) (if some cache is M, every other cache is I).
- **Constructs:** inductive invariant strengthening (SWMR + data-value invariant), enum datatype states, ghost history variable
- **Notes:** Probe p13 (5M): Inv = WF && SWMR && (S ==> data == mem) && (M ==> data == last) && (no M ==> mem == last) verifies with empty bodies. SWMR alone is inductive but does not give LoadOk, so the lesson is the data-value invariant. Fixed 3 caches; N caches with messages is the directory hard.

#### M124 · MESI without a ghost history

`mesi_abstraction_function` · medium · 12-18 min

- **Spec:** Three caches with MESI states and no ghost `last`. A Load from I with no other holder goes to E (exclusive clean), a Store in M or E upgrades silently with no bus traffic, and the other transitions are as in MSI. The learner writes `ghost function Abs(s): int` (the value memory logically holds) and `Inv`, and proves InitOk (Abs(Init(v)) == v), LoadOk (returns Abs(s), Abs unchanged), StoreOk (Abs(Store(s, c, v)) == v), EvictOk (Abs unchanged), Inv preserved by each, and Safe: Inv ==> if some cache is M or E then every other cache is I.
- **Constructs:** refinement mapping instead of a ghost variable, seq comprehension for broadcast state changes, silent transitions
- **Notes:** Probe p32 (5M): Inv = WF + exclusivity of M/E + (S or E ==> data == mem) with Abs = dirty owner's data, else mem, verifies with empty bodies. Differs from the MSI problem: the abstraction is computed from the state (refinement mapping), and the E state needs its own clean invariant because the silent E->M upgrade must not lose data. InitOk pins Abs against constants; StoreOk pins it against Abs = mem.

#### M125 · Store buffering: SC forbids, TSO allows

`store_buffering_litmus` · medium · 15-20 min

- **Spec:** Litmus test SB: T0 runs x := 1; r0 := y and T1 runs y := 1; r1 := x, from x = y = 0. Under the frozen SC model (atomic interleaving steps, SCNext(s, t)), the learner writes Inv and proves SCInitInv, SCNextInv (for every thread t) and SCSafety: Inv(s) && both threads done ==> !(r0 == 0 && r1 == 0). Under the frozen TSO model (per-thread FIFO store buffers, loads forward from their own buffer, a Drain(t) event, Run over a seq<Ev> returning Option<State>), the learner proves TSOAllows: exists es :: Run(Init, es) == Some(s) with both threads done and r0 == 0 && r1 == 0.
- **Constructs:** invariant over an interleaving semantics, existential witness by an explicit event trace, recursive function unfolding (fuel)
- **Notes:** Probe p31 (5M): a first wrong invariant failed SCNextInv. The working one: pcs <= 2, (pc0 >= 1 <=> x == 1), (pc1 >= 1 <=> y == 1), and (pc0 == 2 && r0 == 0 && pc1 == 2 ==> r1 == 1). The TSO witness [Exec(T0), Exec(T1), Exec(T0), Exec(T1)] needs step-by-step asserts on Run suffixes and on Lookup (fuel). The TSO MP hard teaches the complementary fact (FIFO order forbids MP).

#### M126 · SIMT reconvergence stack

`simt_reconvergence_stack` · medium · 12-18 min

- **Spec:** One GPU warp of 32 lanes with an immediate-post-dominator stack st: seq<Entry(pc, rpc, mask: set<Lane>)> and the launch mask at the bottom. Frozen Branch(st, taken, target, rpc) splits the top entry into a reconvergence entry (pc := rpc) plus not-taken and taken entries (or just moves the pc when one side is empty), Pop removes a top entry whose pc reached its rpc (never the bottom entry), and Advance moves the top pc. Frozen safety Safe(st, launch): |st| >= 1, st[0].mask == launch, the top mask is a subset of launch, and the top mask is disjoint from or contained in every entry below it (the active lanes never partially overlap a pending path). The learner writes Inv and proves InitInv ([Entry(pc0, -1, launch)]), BranchOk, PopOk, AdvanceOk (Inv preserved) and Inv ==> Safe.
- **Constructs:** strengthening a non-inductive safety property (laminar family), set operations on lane masks, seq concatenation reasoning
- **Notes:** Safe alone is not inductive: after Pop, the new top's relation to deeper entries is unknown. The intended Inv is 'every mask is a subset of launch and every pair i < j is disjoint or st[j] is contained in st[i]'. Probe p37 (5M): with sets this Inv makes BranchOk/PopOk verify with empty bodies. With bv32 masks BranchOk is out of resource (p33-p36), so masks are set<Lane>; the card explains the hardware bv32 view in words.

#### M289 · A write-back cache refines memory

`write_back_cache_refines_memory` · medium · 15-20 min

- **Spec:** `[R36]`. A direct-mapped, write-back, write-allocate cache of 4 one-word lines over 16 words. Frozen: `WORDS := 16`, `LINES := 4`, `Addr = a: int | 0 <= a < WORDS`, `Line(valid: bool, dirty: bool, tag: int, data: int)`, `Sys(lines: seq<Line>, mem: seq<int>)`, `Idx(a) = a % LINES`, `Tag(a) = a / LINES`; `WF(s)` (|lines| == LINES, |mem| == WORDS, every tag in 0 .. WORDS / LINES - 1); `Hit(s, a)` (the line at Idx(a) is valid with tag Tag(a)); `ghost function View(s): seq<int>`, the memory the CPU sees (the line's data where a hits, else mem[a]); and the invariant `ghost predicate Inv(s)`: WF(s), and every valid line i that is not dirty has `data == s.mem[tag * LINES + i]`. The learner writes the controller, the bodies of three frozen signatures (each requires WF(s)): `function Fill(s, a): Sys` (make a hit, evicting the line in its place), `function Read(s, a): (int, Sys)` and `function Write(s, a, v: int): Sys`. Frozen test lemmas with body `{}`: ColdStart (all lines invalid: Inv, and View == mem). FillOk, from Inv(s): Inv and Hit(a) afterwards, View unchanged; on a hit Fill(s, a) == s; and on a miss the loaded line is clean, `!Hit(s, a) ==> !Fill(s, a).lines[Idx(a)].dirty`. FillFrame, from WF(s) only: WF afterwards; every line other than Idx(a) is unchanged; every memory word b with Idx(b) != Idx(a) is unchanged; and unless the victim is valid and dirty, mem is unchanged. ReadOk, from Inv(s): `Read(s, a).0 == View(s)[a]`, `Read(s, a).1 == Fill(s, a)`, Inv kept and View unchanged. WriteOk, from Inv(s): `View(Write(s, a, v)) == View(s)[a := v]`, Inv and Hit(a) afterwards, `Write(s, a, v).mem == Fill(s, a).mem` (a store itself never touches memory), and the other lines are unchanged. Last hole, a counterexample that shows why Inv is needed: `lemma StaleCleanLine() returns (s: Sys, a: Addr, b: Addr)` ensures `WF(s) && View(Fill(s, a))[b] != View(s)[b]`.
- **Constructs:** abstraction function computed from the state, controller functions checked by frozen refinement lemmas, index/tag address arithmetic (the victim's address is tag * LINES + Idx(a), not a), datatype and seq updates, building a concrete counterexample state
- **Notes:** Re-added for R36. It was removed as a near-duplicate of M197, so it is reshaped to differ. M197 freezes two fully associative machines and the learner writes a relation between them; M124 freezes the steps and the learner writes Abs and Inv. Here View and Inv are frozen (BUILD_SPEC §3.7) and the learner writes the steps, where the conflict victim and the write-back order live. Same model as Lean M210, with a bounded memory. Probed in full (`wb_fin.dfy` plus FillOk's clean-line clause, 22 verified at 5M; the largest item, ReadOk, costs 1.27M). Keep FillOk and FillFrame apart: joined into one lemma they cost 4.8M, with no headroom at 5M. Each hole left as its stub, with the others solved, fails. Wrong bodies measured to fail: no write-back; writing the victim back to a instead of its own address; testing dirty without valid; Write leaving the line clean; Write without allocating. Three clauses exist only to stop designs that satisfy View and Inv. A Fill that loads the line as DIRTY fails only FillOk's clean-line clause; without that clause the whole file verified, although every later eviction would write back an unmodified word. A write-through Write fails only `Write(s, a, v).mem == Fill(s, a).mem`. A Fill that always writes back a valid victim fails FillFrame's last clause (with Inv in FillFrame's requires it would pass, since a clean victim then equals memory) and StaleCleanLine, which has no witness for it. Replacing Inv by WF alone fails FillOk, ReadOk and WriteOk at View. StaleCleanLine: a witness is four valid clean lines with tag 0 and data 1 over an all-zero memory, a = 4, b = 0 (no assert needed). Not probed: checker stubs and guide.

#### H067 · Parallel-prefix (Sklansky) adder

`sklansky_prefix_adder` · hard · 60-120 min

- **Spec:** Carry-lookahead with generate/propagate pairs: datatype GP(g: bool, p: bool), Op(hi, lo) = GP(hi.g || (hi.p && lo.g), hi.p && lo.p), Scan (sequential prefix, LSB first) and Sk (Sklansky divide and conquer: scan both halves, then combine the left total into every right prefix), all frozen. The frozen adder PrefixAdd(a, b, cin) builds gp[k] = GP(a[k] && b[k], a[k] != b[k]), takes carries c[0] = cin and c[k+1] = Sk(gp)[k].g || (Sk(gp)[k].p && cin), sum bits gp[k].p != c[k], plus a carry-out bit. Prove that for |a| == |b|, |PrefixAdd(a, b, cin)| == |a| + 1 and Val(PrefixAdd(a, b, cin)) == Val(a) + Val(b) + B(cin) (Val, B as in the ripple-carry medium).
- **Constructs:** associativity of a monoid on circuit signals, divide-and-conquer recursion on seq, scan concatenation lemma, `{:isolate_assertions}`
- **Milestones:**
  1. Assoc(a, b, c): Op(a, Op(b, c)) == Op(Op(a, b), c)
  2. ScanAppend(xs, ys) requires |xs| > 0: Scan(xs + ys) == Scan(xs) + Fix(Scan(ys), Scan(xs)[|xs| - 1])
  3. SkIsScan(xs): Sk(xs) == Scan(xs)
  4. CarriesMatch: the k-th carry from Scan equals the k-th carry of the ripple chain
  5. PrefixAddCorrect: the value equation, from CarriesMatch and the ripple-carry lemma
- **Notes:** Solution path (probes p45/p46, 5M): ScanAppend by induction on ys with Assoc; SkIsScan verifies only as `lemma {:induction false} {:isolate_assertions} SkIsScan` (out of resource without the attribute), so the guide teaches the attribute. Sk's ensures |r| == |xs| and a Fix helper with element ensures avoid index errors. CarriesMatch and PrefixAddCorrect are seq inductions like the ripple medium (not probed end to end).

#### H068 · Verifying a machine-code loop

`machine_code_sum_loop` · hard · 30-60 min

- **Spec:** On the frozen ISA of the 'ISA invariants' medium (restated in this file), the program Prog: map<int, Instr> = map[0 := Addi(10, 0, 0), 4 := Beq(11, 0, 16), 8 := Add(10, 10, 11), 12 := Addi(11, 11, -1), 16 := Jal(0, -12)] exits at pc 20. Prove partial correctness, `lemma SumLoop(s0, N, k) requires Inv(s0) && s0.pc == 0 && s0.x[11] == N && N <= 65535 ensures Run(s0, Prog, k).pc == 20 ==> Run(s0, Prog, k).x[10] == N * (N + 1) / 2`, for every step count k.
- **Constructs:** inductive assertion method on machine code (an assertion per pc), loop invariant over machine registers, Wrap identity under bounds, induction over steps
- **Milestones:**
  1. Tri(n) recursive with TriMono (n <= m ==> Tri(n) <= Tri(m)) and TriBound (n <= 65535 ==> Tri(n) == n * (n + 1) / 2 && Tri(n) < XLEN)
  2. Assn(N, s): Inv(s) plus an assertion selected by s.pc (0, 4, 8, 12, 16, 20; false elsewhere), e.g. at pc 4: x11 <= N && x10 + Tri(x11) == Tri(N)
  3. StepAssn: Assn(N, s) && s.pc in Prog ==> Assn(N, Step(s, Prog[s.pc]))
  4. RunAssn by {:induction false} induction on k, then read off pc == 20
- **Notes:** Solution path verified end to end by the reviewer (r02_mcode.dfy, 26 verified at 5M): reuse WrapAlign/WrInv/StepInv from the medium, Assn by `match s.pc`, StepAssn with TriBound(N) and TriMono at pcs 4 and 8 plus `assert Tri(x11) == x11 + Tri(x11 - 1)`. Retimed from 45-90 to 30-60 min because the proof went through in one pass once Assn was right; the design of Assn is the work. Partial correctness only (no termination). N is bounded so Wrap is the identity.

#### H069 · Four-stage pipeline with load-use stall

`four_stage_pipeline_load_use` · hard · 45-90 min

- **Spec:** Frozen ISA with Alu, Lw(rd, rs1, off) and Sw(rs2, rs1, off) on 8 int registers (x0 hardwired) and a data memory map<int, int> (default 0). Frozen 4-stage pipeline IF -> EX -> MEM -> WB with latches d (fetched instruction), e (EAlu(rd, val) | ELw(rd, addr) | ESw(addr, val)) and w (WB(rd, val)), a frozen interlock Stall(p) (d reads the rd of a load in e, rd != 0), and frozen Inv (|x| == 8, fpc <= |prog|, d == prog[fpc - 1] when present). A stall cycle inserts a bubble and keeps d and fpc. The learner writes Fwd (bypass from e's ALU result and from w) and Flush (drain w, then e against the current memory, then execute d), and proves FlushEmpty, Commute: Inv ==> Inv(PStep(p)) && Flush(PStep(p)) == (if Stall(p) then Flush(p) else IStep(Flush(p))), and RunRefines: Inv(p) ==> exists k :: k <= n && Flush(PRun(p, n)) == IRun(Flush(p), k).
- **Constructs:** stuttering refinement, drain order in Flush, load-use hazard, data memory in the abstraction, existential step count
- **Milestones:**
  1. FwdOk: !Stall(p) ==> for each source r of d, Fwd(p, r) == Rd(DrainE(DrainW(p), p.e).x, r)
  2. StallStep: Stall(p) ==> Flush(PStep(p)) == Flush(p)
  3. NormalStep: !Stall(p) ==> Flush(PStep(p)) == IStep(Flush(p))
  4. RunRefines by induction on n, choosing k = k' or k' + 1
- **Notes:** Probe p42: with the right Fwd/Flush, the one-shot Commute verifies at the learner limit 10M (3.5 s) but is OUT OF RESOURCE at the strict 5M (reviewer re-run), so the reference solution must use the StallStep/NormalStep case split. The hard work is designing Fwd and Flush (draining loads against the pre-store memory, priority e over w, x0) and the stutter-counting Run lemma. Freezing Stall rules out 'stall forever'. Tier caveat: a strong learner may finish in about 40 min.

#### H070 · Speculative fetch with any branch predictor

`speculative_fetch_any_predictor` · hard · 60-120 min

- **Spec:** Frozen ISA with Alu, Beq(rs1, rs2, off) and Jal(rd, off) on 8 int registers (x0 hardwired), pc an index, halting when pc >= |prog| (targets outside prog also halt). Frozen 3-stage pipeline IF -> ID -> EX in which IF fetches prog[fpc] and sets fpc := pred(fpc) for an arbitrary `pred: nat -> nat` (a lemma parameter). The latches f and d carry (instr, pc, predicted next pc); EX executes d, computes its actual next pc, and on a mispredict squashes f and redirects fpc. The learner writes Inv (latches hold prog at their pcs, f.pc == d.pred when both are present, fpc == the youngest latch's pred) and Flush (execute d, then execute f only if d's actual next pc == f.pc; pc of the result is the next pc on the correct path), and proves, for every pred: FlushEmpty, EmptyInv (every pipeline with f and d None satisfies Inv), Commute (Inv(p) ==> Inv(PStep(p)) && (Flush(PStep(p)) == Flush(p) || Flush(PStep(p)) == IStep(Flush(p)))) and RunRefines (exists k :: k <= n && Flush(PRun(p, n)) == IRun(Flush(p), k)).
- **Constructs:** control-hazard squash inside the abstraction, refinement universally quantified over a predictor function, stuttering with a disjunctive step
- **Milestones:**
  1. InvStep: Inv preserved by PStep for any pred
  2. CorrectPath: d predicted correctly ==> Flush(PStep(p)) == IStep(Flush(p)) or == Flush(p) (the newly fetched instruction may be off-path)
  3. Mispredict: d mispredicted ==> Flush(PStep(p)) == Flush(p)
  4. RunRefines by induction on n
- **Notes:** EmptyInv was added so Inv = false cannot pass; FlushEmpty plus the fact that EX writes x pin Flush. Solution path: same structure as p42 (no data hazards because EX reads and writes the register file directly), with case lemmas by whether d and f are present and whether d's prediction holds. Not probed end to end; the 3- and 4-stage commuting probes suggest each case is near-automatic once Inv/Flush are right, and the strict 5M limit may need the case split (as p42 did). Lesson: correctness is independent of prediction accuracy. No forwarding, to stay distinct from the bypass medium.

#### H071 · Directory MSI with invalidation messages

`directory_msi_invalidations` · hard · 60-120 min

- **Spec:** N = |st| caches with states I/S/M/IM (IM: waiting for acks), per-cache data, a memory word mem, ghost last, a directory (sharers: set<nat>, owner: Option<nat>, busy: Option<nat>, waiting: set<nat>) and an unordered reliable network net: set<Msg> with Msg = Inv(dst) | Ack(src). Frozen actions: GetS(c) and Evict(c) (only when not busy; GetS makes an M owner write back and go to S), GetM(c) (only when not busy: an M owner writes back and goes to I at once; Inv(j) is sent to every sharer j != c, waiting := those sharers, busy := Some(c), st[c] := IM), DeliverInv(j) (S -> I, then send Ack(j)), DeliverAck(j) (waiting -= {j}), Grant (busy == Some(c) and waiting empty: IM -> M, owner := c, sharers := {}, busy := None, data[c] := mem), Store(c, v) (in M: data[c] := v, last := v) and Load(c) (in S or M, returns data[c]). The learner writes Inv and proves InitInv (all I, empty net, mem == last), one preservation lemma per action, LoadOk (returns last), and Safe: Inv ==> at most one cache is M, and if one is M every other cache is I.
- **Constructs:** transient states, message-set invariants, quantified invariants over N caches, set comprehension of messages
- **Milestones:**
  1. Inv clauses linking the network to cache states: Inv(j) in net ==> j in waiting && st[j] == S; Ack(j) in net ==> j in waiting && st[j] == I; j in waiting ==> exactly one of Inv(j)/Ack(j) in net
  2. Directory agreement: (st[j] == S <==> j in sharers || Inv(j) in net) for j not the requester; owner == Some(o) <==> st[o] == M; st[c] == IM <==> busy == Some(c)
  3. Data invariants: S ==> data == mem; M ==> data == last; no M ==> mem == last
  4. GetMOk and GrantOk (grant happens only when no S copy remains); DeliverInvOk / DeliverAckOk; Safe follows
- **Notes:** Statement tightened from the draft: the GetM owner goes to I at once, Grant's directory updates and data fill are spelled out, and GetS/GetM/Evict are disabled while busy. Solution path: about 10 invariant clauses plus one lemma per action, quantifying over j < |st|. Probe p47 confirmed `set j | j in s && j != c :: Inv(j)` and membership facts verify. The channel model is frozen (unordered, no loss, no duplication). Not probed end to end; budget per action lemma, and use {:isolate_assertions} if a lemma runs out. If it proves too slow at 5M, fix N = 3 in the spec rather than dropping messages.

#### H072 · TSO store buffers and message passing

`tso_store_buffer_message_passing` · hard · 45-90 min

- **Spec:** Part A (one core): a FIFO store buffer sb: seq<W(a, v)> over memory m: map<nat, int>, with frozen Mem(m, a) (default 0), Apply(m, sb) (apply the buffer oldest first), Lookup(sb, m, a) (the youngest matching store, else memory) and Drain (write sb[0] to m, drop it). Prove that loads forward correctly, Lookup(sb, m, a) == Mem(Apply(m, sb), a), and that Drain preserves Apply(m, sb), so one core under TSO sees sequential memory. Part B: litmus test MP under the frozen 2-thread TSO model (T0: x := 1; y := 1. T1: r0 := y; r1 := x). The learner writes Inv and proves that the outcome r0 == 1 && r1 == 0 is unreachable: InitInv, NextInv over every Exec(t)/Drain(t) event, and Safety (Inv and T1 done ==> !(r0 == 1 && r1 == 0)).
- **Constructs:** FIFO buffer as seq with snoc lemmas, view preservation under internal steps, invariant on buffer contents vs program order
- **Milestones:**
  1. ApplySnoc: Apply(m, sb + [w]) == Apply(m, sb)[w.a := w.v]
  2. Forward: Lookup(sb, m, a) == Mem(Apply(m, sb), a)
  3. DrainView: |sb| > 0 ==> Apply(m[sb[0].a := sb[0].v], sb[1..]) == Apply(m, sb)
  4. MP invariant: T0's buffer is the suffix of [W(x,1), W(y,1)] that pc0 has issued but not drained; memory y == 1 ==> memory x == 1; T1 having read y == 1 ==> memory x == 1
- **Notes:** Probe p47 (5M): ApplySnoc and Forward verify with {:induction false} recursion. Part B is SB-style (p31) but needs the FIFO-order invariant (the drained count is implicit in |sb0| and pc0). Lesson distinct from the SB medium: TSO forbids MP because store buffers are FIFO. DrainView is one unfolding of Apply. Part B not probed end to end.

**Features checked at the pin:**

| Feature | OK | Evidence |
|---|---|---|
| bitvector types of arbitrary width (bv2, bv5, bv8, bv12, bv16, bv32) and bv-indexed byte lanes | yes | p04_lane.dfy re-run by reviewer at 5M: `function Lane(w: bv32, i: bv2): bv8 { ((w >> ((i as bv5) * 8)) & 0xFF) as bv8 }` with RoundTrip and LaneOfAssemble, 4 verified, 0 errors |
| bv widening plus `as int` for unsigned value (sign extension spec) | yes | p01_bv.dfy re-run at 5M: `lemma SignExtOk(imm: bv12) ensures (SignExt12(imm) as int) == (if (imm as int) < 2048 then imm as int else imm as int + 0x1_0000_0000 - 4096) {}` verified (the only out-of-resource in that file is the nat-index RoundTrip) |
| bv narrowing `as bv8` needs a proof that the value fits (intended trap) | yes | p02_narrow_fail.dfy: `b := (w >> 8) as bv8;` -> `Error: value to be converted might not fit in bv8`; masking with `& 0xFF` first fixes it |
| shift by a nat amount vs. a bitvector amount | **no** | p01_bv.dfy re-run at 10M by reviewer: `Lane(w: bv32, i: nat)` with `(w >> (8 * i) as bv5)` -> `Error: Verification out of resource (RoundTrip)`. The bv2 index version (p04) verifies. Also a trap: `8 * i` computed in bv2 wraps to 0 |
| ghost function not callable from compiled code | yes | p03_ghost.dfy re-run: `method M(x: int) returns (y: int) ensures y == Spec(x) { y := Spec(x); }` with ghost Spec -> 1 resolution/type error ('a call to a ghost function is allowed only in specification contexts') |
| ghost alone forces a bit-level answer (ALU flags) | **no** | r01_flagcheat.dfy (reviewer, 5M): a learner-written compiled `function MySigned(x: bv8): int { if x >> 7 == 0 then x as int else x as int - 256 }` and `v := (MySigned(a) < MySigned(b)) != n;` verifies (4 verified). Fix: `BANNED: int` on the card; check.py banned_hits matches the token outside spec regions for Dafny too, and the honest solution `v := ((a ^ b) & (a ^ s)) >> 7 == 1;` uses no `int` |
| bv32 add/sub flags and signed-compare facts at the learner limit | **no** | p09.dfy: lemma A2 (32-bit: (N != V) == SLt) -> `Verification out of resource (A2)`; the same statement at bv8 (A3) verifies. p07.dfy: bv32->bv33 widening with + times out. Decision: flags use bv8 |
| bv8 subtract flags with an int-valued spec | yes | p50_flags.dfy re-run by reviewer at 5M: method SubFlags with ensures s == a - b, n, z, `c == (a as int >= b as int)`, `(n != v) == (Signed(a) < Signed(b))` and body `v := ((a ^ b) & (a ^ s)) >> 7 == 1;` -> 3 verified, 0 errors. A separate `v == (Signed(a) - Signed(b) != Signed(s))` ensures is out of resource (p49), so V is pinned only through N xor V |
| ripple-carry adder on seq<bool> by induction | yes | p12_rippleseq.dfy re-run at 5M: `lemma {:induction false} RippleCorrect(a, b, c) ensures Val(Ripple(a, b, c)) == Val(a) + Val(b) + B(c)` with recursive call + FullAdder + `assert r[1..] == Ripple(a[1..], b[1..], ...)` -> 5 verified; empty body fails (p12_stub) |
| SECDED (8,4) decoder over bv8 with quantified single and double errors | yes | p27_secded.dfy re-run at 5M: NoError, Single(d, e) (OneHot(e)), Double(d, e1, e2) (=> Uncorrectable) verify with empty lemma bodies once Decode is written (9 verified) |
| bit-field decode round trip on a bv16 toy encoding | yes | p20/p21/p23: one RoundTrip/NoJunk lemma over all opcodes is out of resource even at 10M; p24.dfy re-run at 5M with one lemma per opcode (`assert w == (1 << 12) \| (a << 8) \| (b << 4) \| c; Fields(1, a, b, c); assert w >> 12 == 1; ...`) plus a Split lemma: 13 verified |
| toy RISC step invariant (x0, pc % 4, wrapped int registers, JALR trap) and Run induction | yes | p25_isa.dfy re-run at 5M: 16 verified with WrapAlign(v) (`var q := v / XLEN; assert v == q * XLEN + Wrap(v); assert XLEN == 4 * 0x4000_0000;`), WrInv and `match i` in StepInv; StepInv with an empty body is out of resource. Run needs `decreases n` |
| machine-code partial correctness on that ISA (assertion per pc) | yes | r02_mcode.dfy (reviewer, 5M, end to end): Prog = map[0 := Addi(10,0,0), 4 := Beq(11,0,16), 8 := Add(10,10,11), 12 := Addi(11,11,-1), 16 := Jal(0,-12)], `ghost predicate Assn(N, s)` by `match s.pc`, StepAssn with TriMono/TriBound(n) (`Tri(n) == n * (n + 1) / 2 && Tri(n) < XLEN` for n <= 65535), {:induction false} RunAssn, and the frozen SumLoop -> 26 verified, 0 errors |
| MSI 3-cache atomic-bus invariant (SWMR + data value) | yes | p13_msi.dfy re-run at 5M: InitInv, LoadOk (returns s.last), StoreOk, EvictOk verify with empty bodies once Inv is written (14 verified) |
| MESI with a ghost-free abstraction function Abs | yes | p32_mesi.dfy re-run at 5M: 15 verified |
| write-back direct-mapped cache refines memory via View | yes | p29_wbcache.dfy re-run at 5M: View as `seq(16, a requires 0 <= a < 16 => ...)`, LoadOk/StoreOk with empty bodies once Inv says valid clean lines agree with memory: 15 verified |
| inclusive two-level write-back hierarchy is NOT automatic once Inv/View are right | yes | r03_incl.dfy (reviewer, 10M): with a correct View (L1 hit, else L2 hit, else mem) and Inv (inclusion, clean L1 == L2, clean L2 == mem), EvictL2Ok/LoadOk/StoreOk with empty bodies are all `out of resource`, so the hard tier is honest. r06_incl.dfy (5M): the helper EvictL1Ok verifies with an AddrFacts(j, tag) lemma, a per-address `forall b \| 0 <= b < 16 ensures View(t)[b] == View(s)[b]` statement and {:isolate_assertions}; EvictL2Ok/FillOk not finished (same technique expected) |
| register renaming: injective map, free list, set cardinality | yes | p30_rename.dfy re-run at 5M: Inv with `\|s.free\| == NP - NA` and injectivity; ExecOk and FreeNonEmpty: 10 verified |
| SB litmus: SC invariant + TSO witness trace | yes | p31_sb.dfy re-run at 5M: 10 verified (TSO witness needs step-by-step `assert Run(s3, es[3..]) == Some(s4)` and `assert Lookup([W(X, 1)], Y, 0) == 0`) |
| SIMT stack masks as bv32 inside a quantified seq invariant | **no** | p33/p35/p36: BranchOk out of resource even with opaque Sub/Disj predicates and split bv lemmas. p37_simtset.dfy with `set<Lane>` masks re-run at 5M: 9 verified. Decision: masks are sets |
| DRAM timed command trace, closed-page and open-page schedulers | yes | p38_dram.dfy re-run at 5M (closed page): 8 verified. r07_dram_open.dfy (reviewer, open page with `ensures ... && Acts(cs) == RowRuns(reqs)`): `Verification inconclusive (Schedule)` at 5M; r08_dram_open.dfy adds `method {:isolate_assertions} Schedule` and explicit `assert Reads(cs1) == Reads(cs) + [(r, c)]`, `assert Acts(cs2) == Acts(cs) + 1`, `assert RowRuns(reqs[..k + 1]) == RowRuns(reqs[..k]) + 1` -> 102 verified, 0 errors. Trap: `Closed(-tRP)` with tRP: nat breaks the nat subset type; write `0 - tRP as int` |
| 3-stage (bypass) pipeline Burch-Dill commuting lemma | yes | p40_pipe3.dfy and p41.dfy re-run at 5M: 13 verified each; Commute has an empty body once Flush/Fwd are correct |
| 4-stage pipeline with data memory, bypass and load-use stall (stutter step) | yes | p42_pipe4.dfy re-run by reviewer at 5M: `p42_pipe4.dfy(60,6): Error: Verification out of resource (Commute)` (it passed only at 10M). The strict-limit solution must split Commute into StallStep/NormalStep case lemmas (the milestones); the learner limit accepts the one-shot version |
| Sklansky parallel-prefix scan equals sequential scan, `{:isolate_assertions}` allowed | yes | p46_prefix.dfy re-run at 5M: 23 verified with `lemma {:induction false} {:isolate_assertions} SkIsScan`. tools/check.py Dafny forbidden regexes are assume, expect, {:axiom}, {:extern}, {:verify false}, {:only}/{:focus}: isolate_assertions is allowed |
| set comprehension producing datatype messages; store-buffer forwarding | yes | p47_misc.dfy re-run at 5M: `set j \| j in s && j != c :: Inv(j)` membership lemmas and `lemma {:induction false} Forward(sb, m, a) ensures Lookup(sb, m, a) == Mem(Apply(m, sb), a)` via ApplySnoc: 7 verified |
| chained != in boolean expressions | **no** | p11: `(x != y != cin, ...)` -> `Error: a chain cannot have more than one != operator`; write `(x != y) != cin` (trap for the adder problems) |

**Open questions for the topic pilot:**

- Toy 16-bit encoding for instruction decode instead of real RV32I field positions (RV32 with bv5 fields ran out of resource in p14/p15). Acceptable, or should a later pass try RV32I bit positions with per-opcode lemmas?
- Several mediums (MSI, MESI, renaming, write-back cache, SIMT, 3-stage bypass, SECDED) verify with empty lemma bodies once the learner writes the right Inv/View/Abs/Flush/Decode. They are honest 'design the invariant/abstraction' mediums, but a reviewer of the built problems should confirm each stub's placeholder (true / constant) fails at least one frozen lemma.
- The 4-stage pipeline's one-shot Commute passes at the learner limit (10M) but not at the strict 5M, so the reference solution must use the milestone split. Speculative fetch may need the same; confirm when writing solutions.
- Sklansky (SkIsScan) and the DRAM scheduler rely on `{:isolate_assertions}`. The checker allows it; the guide should teach it as a budget tool rather than ban it.
- SIMT masks are set<Lane> instead of bv32 because bv32 inside quantified stack invariants exhausts the solver (p33-p36). Acceptable for the 'warp 32' brief, or add an easy warm-up on bv32 mask operations (popcount-free: and/andnot/is-empty) in isolation?
- Hard count is 8 (DRAM retiered from medium) against a target of about 7; medium count is now 12. Directory MSI, speculative fetch, TSO part B, the remaining inclusive-cache helpers and the Sklansky CarriesMatch milestone are not probed end to end; writing their solutions may require reshaping (for example N = 3 caches in the directory problem).

<details><summary>Reviewer's changes to the draft</summary>

- alu_subtract_flags: added `BANNED: int`. Probe r01 showed that a compiled re-implementation of the ghost Signed (`v := (MySigned(a) < MySigned(b)) != n`) verifies, so ghost alone does not force the bit-level overflow formula. Updated the modeling rule on ghost spec functions to match.
- sign_extend_imm12: added `BANNED: int` for the same reason (the honest body uses no int).
- dram_open_page_scheduler: moved from medium to hard (30-60 min) and added milestones. The reviewer's open-page probe was inconclusive at 5M with only the invariant (r07) and needed {:isolate_assertions} plus about 10 explicit trace asserts to verify (r08). It moved to the end of the hard list. RowRuns is now defined precisely.
- inclusive_two_level_cache: reshaped from a write-through L1 (likely automatic like the write-back medium) to a write-back L1 over a write-back L2. Added a tag-less L1 writeback that is correct only under inclusion, an external EvictL2 with back-invalidation, and the lemmas EvictL2Ok and FlushAllOk. Probe r03 confirms it is not automatic at 10M; r06 proves the key EvictL1Ok helper at 5M. Milestones rewritten to match.
- machine_code_sum_loop: verified end to end by the reviewer (r02, 26 verified at 5M) and retimed from 45-90 to 30-60 min. The statement now gives the program as a map literal and the lemma signature.
- four_stage_pipeline_load_use: re-running p42 at the strict 5M gives Commute out of resource. Recorded that the reference solution must use the StallStep/NormalStep split, and made Inv explicitly frozen in the statement.
- speculative_fetch_any_predictor: added a frozen EmptyInv lemma (every empty pipeline satisfies Inv) so that Inv = false cannot pass, made Inv preservation part of Commute, and specified halting for out-of-range targets.
- directory_msi_invalidations: made the statement precise enough to freeze. The GetM owner goes to I at once; Grant sets owner/sharers/busy/data; GetS/GetM/Evict are disabled while busy. Added a data-invariant milestone and a fallback (N = 3) if the general N is too slow.
- Re-ran every cited probe at the strict 5M solution limit (the draft quoted several at 10M only). All pass except p42 Commute, and the features_checked evidence was updated.
- Smaller precision fixes: ripple-carry now defines B and Val's base case; SECDED requires d < 16 in each lemma; the 3-stage pipeline's RunRefines requires Inv and states that a wrong Fwd fails Commute; MSI/MESI spell out Init and the Inv-preservation clauses; SIMT Safe includes |st| >= 1 and the bottom mask, and Pop never removes the bottom entry; TSO MP Safety is stated in full.
- Duplicate check: no overlap with dafny/INDEX.md. Ripple-carry vs M42 (binary round trip) and machine-code vs H07 (stack-machine compiler) teach different things, and this is noted in the scope. MSI and MESI stay separate because the brief asks for both, and the MESI notes say what is new (refinement mapping, E-state clean invariant). Final counts: 3 easy, 12 medium, 8 hard.

</details>
