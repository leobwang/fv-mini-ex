# Lean 12 · Computer architecture and memory models

Catalog section for `lean/medium|hard/12_computer_architecture_and_memory_models/` (warm-ups in `lean/easy/`). Part of `plan/BUILD_SPEC.md`; index and change log in [`../lean.md`](../lean.md). Source: catalog run, reviewed.

## Topic conventions

**Topic conventions (lean 12_computer_architecture_and_memory_models)**, from the pilot E131–E134 and M205. Learner run on M205: solved, no hints, first `./check` passed (weak evidence of difficulty). Items marked † were compiled at the pin while writing this block. Items marked ‡ are proposals the pilot did not build.

- **Files and imports.** Four files per folder. The import comes right after the header comment, then `namespace <ID>` (guide: `<ID>Guide`, same import as the problem). Import the narrowest module: none (E131), `Mathlib.Logic.Function.Basic` (E132, E133), `Batteries.Data.BitVec` (M205). E134 uses `import Mathlib`, but its spec and proof also compile with `Mathlib.Logic.Relation`†; prefer that. Use the `mathlib` tag for Mathlib imports and `batteries` for M205's.
- **BANNED.** Put `BANNED: bv_decide` in every header (E134 lacks it; do not copy that), plus per-problem names, e.g. M205's `adc, adc_spec, add_eq_adc`.
- **Adders (E131, M205).** Bits are `x.getLsbD i`; xor is `^^` on Bool and `^^^` on words. Names: `fa a b c : Bool × Bool` (sum, carry-out), `rcCarry x y c : Nat → Bool`, `rcSum x y c := BitVec.ofFnLE fun i => …`. M205 has a general carry-in `c`, not the catalog's fixed `false`. The reference carry is always `BitVec.carry i x y c`; M206 and H125 use `c := false`. Define g and p from `getLsbD` with `{w : Nat}`.
- **ISA block.** M207, M208 and H124 copy E133's first SPEC block verbatim, docstrings included: `Word`, `Reg`, `wr`, `Instr` (`add`/`xor`/`addi`/`beq`), `St` (`pc`, `rf`), `exec i s`, `istep prog s`, `run prog n s`. Use E133's text, not E132's (different order and comments). Programs go in a second SPEC block (`swapProg`). Start states are `⟨0, rf⟩`. H127 uses the ALU subset with the same `wr`.
- **`run` steps first, then recurses:** `run prog (n+1) s = run prog n (istep prog s)` by `rfl`†. So inductions on `n` need `generalizing s`; without it `ih` has the wrong state†. "Last step outside" is not a `simp [run]` fact†; get it from `run_add`.
- **Step relations (E134).** `structure SC` with `pc0 pc1 x y r0 r1 : Nat`; `def init : SC`; `inductive SCStep (s : SC) : SC → Prop`. The old state is a **parameter**, there is one constructor per instruction (`st0 ld0 st1 ld1`), the guard is named `h`, and the new state is `{ s with … }`. Runs are `Relation.ReflTransGen SCStep init s`. M212 copies this block verbatim. Coherence and ROB relations use the same shape.
- **TSO/PSO‡.** The pilot has no store buffer. The first problem to need one (M212) fixes it, and M213 and H130 follow. This shape compiles, and the six-step witness closes with `.head (… rfl)`†: `TSO` = SC's fields plus `b0 b1 : List (Bool × Nat)`, `tinit`, `TStep` with `st0 ld0 st1 ld1 drain0 drain1`, stores as `s.b0 ++ [(l, v)]`, drain guard `h : s.b0 = (l, v) :: rest`, loads through a named lookup on `b.reverse`. Say in the spec which Bool is `x`.
- **Channels, crashes, leakage.** None in this topic. State in the GOAL what is atomic (one instruction, one bus transaction, one drain) and which ISA or memory-model subset is modeled.
- **Spec text.** The GOAL defines each hardware word in place (litmus test, program counter, aliasing, carry in/out). Each definition has a one- or two-line comment. Theorem statements end in `:=` inside the SPEC; the hole follows `-- END SPEC`.
- **SKELETONs.** One per theorem, `/- SKELETON · <name>`, with numbered plain-word steps and right-aligned refs (`R14 → R15 → R16`). Show a state as a bare `⊢ …` line, or as `Checkpoint:` with an abbreviation (`with S = …`). State in full any `have` the learner must introduce (E133's `cancel`). Name earlier theorems as `rw [rcCarry_eq]`.
- **HINTS** after `end <ID>`: H1 the idea, H2 the route with R-refs, H3 near-code.
- **Guide toys (never the exercise's objects).** Circuits: `ha` (half adder), `parity`, `allOnes` (incrementer). Definition by `if`: `larger`. ISA: `Op` (`copy`, `inc`), `Mach` (`pos`, `cell`), `put` (cell 3 read-only), `act`, `tick`, `go`. Step relation: `Lift` (`floor`, `call`), `idle`, `Move` (`press`, `ride`). Reuse them per strand. The cheatsheet maps toy to exercise in a table, as E133 does. Pipelines, caches, coherence and buffers need new toys.
- **Running code.** `simp [run, istep, <prog>, exec, wr, <register facts>]` runs a concrete program. Give disequalities in the read direction (`hab.symm`). `Function.update_of_ne` takes read ≠ written; choose the `if` branch of `wr` before using it.
- **x0 facts†.** `wr rf rd v 0 = rf 0` closes by `unfold wr; split`, then `rfl` / `rw [Function.update_of_ne (Ne.symm ‹_›)]`; `simp [wr, h]` alone leaves `Function.update rf rd v 0 = rf 0`. With that lemma, one `istep` closes by `unfold istep; split`, `cases i`, `simp [exec, …]`, and a `split` for `beq`. `grind [istep, exec, …]` fails even with the lemma.
- **Litmus facts†.** `induction h with | refl | tail _ hs ih`, then `cases hs with | st0 h …`. SB's catalog invariant closes by `cases hs <;> simp_all [Inv]`, and by `grind [Inv]` per case. Without the invariant, `cases hs <;> grind` fails on the 0/0 theorem, and `grind [SCStep, init]` does not find E134's witness. The difficulty is therefore in finding the invariant: name its role in the SKELETON, not its formula.
- **Witness runs.** Give the final state in full, then `refine .head (.st0 rfl) ?_` per step and `exact .refl`. `dsimp only [init]` after the first step and plain `dsimp only` later are for reading only. A wrong unconstrained field fails only at the last `.refl`.
- **Tier warnings†.** After `induction`, `grind` with the definitions closes `rcCarry_eq` (`[rcCarry, BitVec.carry_succ, BitVec.carry_zero]`) and `run_add` (`[run]`, generalizing `s`). After `apply BitVec.eq_of_getLsbD_eq`, it closes `rcSum_eq_add` given `rcCarry_eq`. Without the induction or bit step, `grind` fails on both adder theorems. So test "induction, then grind" on every main spec, not only one-shot tactics. Fixed 4-bit instances close by `decide`; keep `{w : Nat}`.
- **BitVec/omega facts.** `omega` knows `x.toNat < 2 ^ w`, but not `c.toNat ≤ 1` for a Bool† (`have hc := c.toNat_le`), and it does not evaluate `true.toNat`. It treats `2 ^ w` as an atom; remove `%` first. `getLsbD_ofFnLE` leaves a dependent `if`: use `dif_pos hi` before rewriting inside it. Split on **both** input bits.
- **Learner feedback to act on.** (a) If an entry is used twice, say so in the SKELETON ("R14 twice"). (b) If a checkpoint prints differently from its description (`↑⟨i, hi⟩` against `i`), say so there, not only in the cheatsheet. (c) A trap lists every goal the wrong step leaves (both the `true` and the `false` case). (d) Bullet every case in guide examples; M205's W3 bullets only the second.
- **Cheatsheet.** Keep the pilot's order: Assumed/New here, How to read an entry, Reading the goals, one Part per theorem (statement in words, entries, W-examples), Traps, Cheatsheet table. Quote real error text in traps.
- **Not covered by the pilot:** pipelines (H124, H127), ROB (M209, H128), cache (M210), MSI (M211, H129), multiplier (H126). The first problem in each strand fixes its names from the catalog entry and the Modeling rules; later ones copy them verbatim.


**Scope:** Topic 12 teaches hardware and memory-system correctness through small, frozen state machines. It has four strands. (1) Arithmetic circuits proved equal to BitVec + and *: full adder, ripple-carry, the carry-lookahead closed form, a Sklansky parallel-prefix network, and a sequential shift-add multiplier. (2) The semantics of a tiny RISC ISA whose x0 is hardwired to zero. (3) Microarchitecture that refines the ISA: Burch-Dill flushing with a branch squash and with forwarding, a reorder buffer, out-of-order completion with in-order commit, a write-back cache, and directory and snooping MSI coherence. (4) Weak memory: SC vs TSO and TSO vs PSO litmus tests, store-to-load forwarding, and fenced TSO programs having only SC outcomes. Boundary: compilers, IMP semantics and Hoare logic stay in topic 03. Here the object of study is always a hardware model or a memory model, never a source language. Nothing uses floats, probability or physlib.

**Libraries and features:** Core Lean 4.32 BitVec: getLsbD, carry, carry_succ, carry_zero, getLsbD_add, eq_of_getLsbD_eq, toNat_add, toNat_mul, toNat_shiftLeft, toNat_ushiftRight, shiftRight_add, shiftLeft_eq_mul_twoPow, ushiftRight_eq_zero, xor_assoc, xor_self, xor_zero. Core Bool: toNat, ^^, atLeastTwo. Core List: getElem?, take, drop, foldl, find?, reverse, getLast?, getD, set, map_map, range_succ, range_eq_range', range'_eq_append_iff, take_add_one, find?_append. Function.iterate (iterate_succ_apply'). From Batteries (pulled in by Mathlib): BitVec.ofFnLE and getLsbD_ofFnLE, via `import Batteries.Data.BitVec`; they are not in core. From Mathlib: Mathlib.Logic.Relation for Relation.ReflTransGen (not in core) with refl, tail, head, single, trans and head_induction_on; Mathlib.Logic.Function.Basic for Function.update, update_self, update_of_ne and update_apply; Mathlib.Data.BitVec together with Mathlib.Tactic.Ring for `ring` on BitVec w (it needs both imports); Mathlib.Data.Fintype.Prod so that `decide` works on ∀ over Bool × Bool. Also omega. No physlib.

**Modeling rules** (every problem in this topic states these):

- Words are `BitVec w`. The fixed instances use `abbrev Word := BitVec 8` and `abbrev Reg := Fin 8`. The one exception is the out-of-order hard, which uses `Reg := Fin 4` with Nat values. Every general-width theorem quantifies over `{w : Nat}`. Small fixed widths come first and general widths later, because a fixed 4-bit instance closes by `decide` (checked: the 4-bit shift-add multiplier).
- x0 is hardwired to zero through one frozen writer, `wr rf rd v := if rd = 0 then rf else Function.update rf rd v`. Every problem that uses the tiny ISA copies the same frozen definitions into its own namespace: Instr = add/xor/addi/beq; St = {pc : Nat, rf : Reg → Word}; exec; istep; run. There are no cross-file imports.
- A program is a `List Instr` indexed by the PC. `prog[pc]? = none` means the machine has halted, and istep is then the identity. A branch target is `((pc : Int) + off).toNat` with `off : Int`.
- Time is an integer step or cycle count. `run : Nat → St → St` is defined by structural recursion, or as `f^[n]`. One call is one clock cycle. There is no real time.
- Deterministic hardware (adders, the multiplier, pipelines) is a total function on a state structure. Nondeterministic systems (memory models, coherence, out-of-order machines) are inductive step relations. Reachability is `Relation.ReflTransGen Step init s`, and outcomes are predicates on reachable states.
- Memory is a total function `Loc → Val`, with Loc = Bool or Nat and Val = Nat, updated by `Function.update`. Values are Nat or BitVec, never floats.
- The TSO model is a NAMED subset of x86-TSO and is frozen as follows. Each thread has a FIFO store buffer `List (Loc × Val)` with the oldest entry at the head. A store appends to the buffer. A separate drain step may move the head into memory at any time. A load reads the newest matching entry of its own buffer, and otherwise memory. `fence` (mfence) is enabled only when the thread's own buffer is empty. Nothing else is relaxed: no load-load reordering, no speculation, no non-temporal stores, no locked RMW. SC is the same machine without buffers. PSO, used only in the MP medium, is TSO except that a drain may remove the OLDEST entry for any location (stores to different locations may leave out of order, stores to the same location may not).
- Caches and coherence use an atomic bus: each coherence transaction is one step of the relation. No message is lost, reordered or duplicated, and no component crashes. A block holds one word. The direct-mapped cache has 4 lines, with `idx a = a % 4` and `tag a = a / 4`. A victim is written back only if it is valid and dirty.
- Pipelines are verified by Burch-Dill flushing. The spec gives `flush : Pipe → St` and states the commuting square `flush (pstep p) = (istep prog)^[k p] (flush p)`. The number of ISA steps per cycle is frozen in the spec: k = 1 for ALU-only pipelines, and k ∈ {0,1} with a frozen `k` function in the branch-squash pipeline. The square is stated under a frozen pipeline invariant when one is needed.
- `bv_decide` is BANNED in every problem of this topic. On small goals it closes with only the [propext] axiom and so passes the axiom gate (checked: 4-bit commutativity of +). `grind`/`try?` are banned only where the tier check shows that they close the main spec.

| ID | Title | Tier | Time | Was |
|---|---|---|---|---|
| E131 | Full adder cell | easy | 2-3 min |  |
| E132 | Register file with hardwired x0 | easy | 2-3 min |  |
| E133 | Running the tiny ISA: XOR swap and aliasing | easy | 3 min |  |
| E134 | An SC interleaving witness | easy | 2-3 min |  |
| M205 | Ripple-carry adder equals BitVec + | medium | 10-15 min |  |
| M206 | Carry-lookahead closed form | medium | 15-20 min |  |
| M207 | x0 stays zero on every run | medium | 5-10 min |  |
| M208 | A countdown loop terminates and multiplies | medium | 15-20 min |  |
| M209 | A reorder buffer commits in program order | medium | 10-15 min |  |
| M210 | A write-back cache refines flat memory | medium | 15-20 min |  |
| M211 | Directory MSI keeps a single writer | medium | 15-20 min |  |
| M212 | Store buffering: forbidden under SC, allowed under TSO | medium | 15-20 min |  |
| M213 | Message passing: forbidden under TSO, allowed under PSO | medium | 20 min |  |
| M214 | Store-to-load forwarding is invisible to one thread | medium | 20 min |  |
| H124 | Burch-Dill flushing for a 2-stage pipeline with branch squash | hard | 15-20 min |  |
| H125 | Parallel-prefix (Sklansky) carry network | hard | 1-1.5 h |  |
| H126 | Sequential shift-add multiplier | hard | 45-75 min |  |
| H127 | 3-stage pipeline with forwarding refines the ISA | hard | 45-75 min |  |
| H128 | Out-of-order completion with in-order commit is correct | hard | 1.5-2 h |  |
| H129 | Snooping MSI coherence refines an atomic memory | hard | 1-1.5 h |  |
| H130 | Fence before every load makes TSO sequentially consistent | hard | 1.5-2 h |  |

#### E131 · Full adder cell

`full_adder_cell` · easy · 2-3 min

- **Spec:** Frozen gate netlist `def fa (a b c : Bool) : Bool × Bool := (a ^^ b ^^ c, (a && b) || (c && (a ^^ b)))` (sum, carry-out). Prove `fa_value : (fa a b c).1.toNat + 2 * (fa a b c).2.toNat = a.toNat + b.toNat + c.toNat`: the cell adds three bits. Also prove `fa_carry_majority : (fa a b c).2 = Bool.atLeastTwo a b c`: the carry is the library's majority function, which later problems meet inside `BitVec.carry_succ`.
- **Constructs:** Bool.toNat, ^^, Bool.atLeastTwo, exhaustive case split (cases <;> cases <;> cases <;> rfl, decide +revert)
- **Notes:** Introduces the bit-level vocabulary. A proof by `decide` is intended: the lesson is that a finite Boolean circuit is checked exhaustively. Core only. BANNED: bv_decide (topic-wide).

#### E132 · Register file with hardwired x0

`register_file_x0` · easy · 2-3 min

- **Spec:** Frozen: `abbrev Reg := Fin 8`, `abbrev Word := BitVec 8`, and `def wr (rf : Reg → Word) (rd : Reg) (v : Word) : Reg → Word := if rd = 0 then rf else Function.update rf rd v`. Prove three read-after-write laws: `wr_x0 : wr rf 0 v = rf`; `wr_same (h : rd ≠ 0) : wr rf rd v rd = v`; `wr_other (h : r ≠ rd) : wr rf rd v r = rf r`.
- **Constructs:** Function.update, Function.update_self, Function.update_of_ne, if_pos/if_neg (rw [wr, if_neg h])
- **Notes:** Introduces Function.update (Mathlib.Logic.Function.Basic) and the frozen `wr` that every ISA and pipeline problem reuses. Trap: `Function.update_of_ne` takes `a ≠ a'` with the READ index first (`r ≠ rd`), and wr_other must split on `rd = 0`.

#### E133 · Running the tiny ISA: XOR swap and aliasing

`tiny_isa_xor_swap` · easy · 3 min

- **Spec:** Introduces the frozen tiny ISA that the next mediums copy: `inductive Instr | add (rd rs1 rs2 : Reg) | xor (rd rs1 rs2 : Reg) | addi (rd rs1 : Reg) (imm : Word) | beq (rs1 rs2 : Reg) (off : Int)`, `structure St := (pc : Nat) (rf : Reg → Word)`, `exec`, `istep prog` and `run prog : Nat → St → St`. In `exec`, ALU ops write through `wr` and set pc+1; beq jumps to `((pc:Int)+off).toNat` if the registers are equal, else to pc+1. In `istep`, `prog[pc]? = none` means halted, and then istep is the identity. With `swapProg a b := [.xor a a b, .xor b a b, .xor a a b]`, prove `xor_swap (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)`: the state `s := run (swapProg a b) 3 ⟨0, rf⟩` satisfies s.pc = 3, s.rf a = rf b, s.rf b = rf a, and s.rf r = rf r for every other r. Also prove `xor_swap_alias (ha : a ≠ 0) : (run (swapProg a a) 3 ⟨0, rf⟩).rf a = 0`: when the two registers alias, the value is destroyed.
- **Constructs:** symbolic execution of run/istep/exec by simp, Function.update_apply with register disequalities, BitVec.xor_assoc/xor_self/xor_zero
- **Notes:** Moved down from medium: one simp call with the unfoldings and update_apply leaves only `rf a ^^^ rf b ^^^ rf b = rf a`, which xor_assoc/xor_self/xor_zero close. The aliasing theorem closes by simp alone (both checked). It is kept as the ISA warm-up: domain content is register aliasing and the frame condition. The aliasing theorem rules out reading the spec as if hab were not needed. BANNED: bv_decide (it closes the residual xor goal).

#### E134 · An SC interleaving witness

`sc_litmus_witness` · easy · 2-3 min

- **Spec:** A frozen SC machine for the store-buffering (SB) litmus test: T0 runs `x := 1; r0 := y` and T1 runs `y := 1; r1 := x`. The state is `structure SC := (pc0 pc1 x y r0 r1 : Nat)`. `inductive SCStep` has the constructors st0, ld0, st1, ld1, each guarded by its thread's pc (st0 needs pc0 = 0 and sets x := 1, pc0 := 1, and so on). `init` is all zeros. Prove `sb_01_allowed : ∃ s, Relation.ReflTransGen SCStep init s ∧ s.pc0 = 2 ∧ s.pc1 = 2 ∧ s.r0 = 0 ∧ s.r1 = 1`.
- **Constructs:** Relation.ReflTransGen, .refl/.tail (or .head/.single), anonymous-constructor witness, rfl for the guards
- **Notes:** Introduces the litmus framework and how to build a ReflTransGen chain. The schedule is st0, ld0, st1, ld1. The SB medium reuses this exact SCStep. `decide` cannot evaluate the existential over Nat states. Needs Mathlib.Logic.Relation (ReflTransGen is not in core).

#### M205 · Ripple-carry adder equals BitVec +

`ripple_carry_adder` · medium · 10-15 min

- **Spec:** For `{w : Nat} (x y : BitVec w)`, the frozen definitions are `rcCarry x y : Nat → Bool`, with `rcCarry 0 = false` and `rcCarry (i+1) = (x_i && y_i) || (rcCarry i && (x_i ^^ y_i))` where `x_i = x.getLsbD i`, and `rcSum x y : BitVec w := BitVec.ofFnLE (fun i => x.getLsbD i ^^ y.getLsbD i ^^ rcCarry x y i)`. Prove `rcCarry_eq : rcCarry x y i = BitVec.carry i x y false` for every i, and `rcSum_eq_add : rcSum x y = x + y`.
- **Constructs:** BitVec.carry / carry_succ / carry_zero, induction on the bit index, BitVec.eq_of_getLsbD_eq, getLsbD_ofFnLE (Batteries), getLsbD_add, Bool.xor_assoc
- **Notes:** BANNED: bv_decide, add_eq_adc, adc (adc is itself a ripple adder built with iunfoldr). The lesson: the library's `carry`, which is defined arithmetically (toNat mod 2^i), satisfies the netlist recurrence. The draft's tier check: simp, grind, ext+simp_all and bv_decide fail on general w, and try? only reuses the theorem. Import Batteries.Data.BitVec for ofFnLE (it is not in core). Trap: after getLsbD_ofFnLE the index is `↑⟨i, hi⟩` and the two sides differ by xor associativity.

#### M206 · Carry-lookahead closed form

`carry_lookahead_carries` · medium · 15-20 min

- **Spec:** For `x y : BitVec w`, the frozen definitions are generate `g x y i := x.getLsbD i && y.getLsbD i`, propagate `p x y i := x.getLsbD i ^^ y.getLsbD i`, and the lookahead carry `claCarry x y i : Prop := ∃ j < i, g x y j = true ∧ ∀ k, j < k → k < i → p x y k = true`. Prove `cla_iff : claCarry x y i ↔ BitVec.carry i x y false = true` for every i: there is a carry into bit i iff some lower bit generates and every bit in between propagates.
- **Constructs:** ∃/∀ over bounded Nat ranges, induction on i with carry_succ, Bool.atLeastTwo case analysis, Nat.lt_succ_iff_lt_or_eq, omega for the index bookkeeping
- **Notes:** BANNED: bv_decide. Tier check re-run: `grind [claCarry, g, p, BitVec.carry_succ]` fails and try? only reuses the theorem. It is stated for general w because a 4-bit unrolled CLA formula would close by decide. Uses the library carry directly, so it does not depend on the ripple-carry medium. Trap: in the succ step, the new generate at j = i has an empty in-between range. The parallel-prefix hard builds on this g/p pair.

#### M207 · x0 stays zero on every run

`x0_stays_zero` · medium · 5-10 min

- **Spec:** The frozen tiny ISA from the XOR-swap warm-up, copied verbatim (Instr with add/xor/addi/beq, St, exec through wr, istep, run). Prove `run_add : run prog (m + n) s = run prog n (run prog m s)` and `run_x0 : s.rf 0 = 0 → (run prog n s).rf 0 = 0` for every program, n and s. Branches included: no execution of any program can write x0.
- **Constructs:** induction generalizing s, match on prog[pc]?, cases on Instr including the beq if, wr lemmas (register_file_x0), Function.update_of_ne with Ne.symm
- **Notes:** Lower end of medium: two inductions plus an Instr case split. The draft's tier check: grind fails and try? only reuses the theorem. Trap: `Function.update_of_ne` needs `0 ≠ rd`, not `rd ≠ 0`. run_add is reused in the countdown loop. BANNED: bv_decide.

#### M208 · A countdown loop terminates and multiplies

`countdown_loop` · medium · 15-20 min

- **Spec:** Same frozen ISA. `loopProg := [.beq 1 0 4, .add 2 2 3, .addi 1 1 0xFF#8, .beq 0 0 (-3)]`, so pc 4 is the exit. For `n < 256` and an rf with `rf 0 = 0` and `rf 1 = BitVec.ofNat 8 n`, prove `loop_correct : ∃ k, let s := run loopProg k ⟨0, rf⟩; s.pc = 4 ∧ s.rf 0 = 0 ∧ s.rf 1 = 0 ∧ s.rf 2 = rf 2 + BitVec.ofNat 8 n * rf 3 ∧ s.rf 3 = rf 3`: termination plus a postcondition, over integer step counts.
- **Constructs:** loop invariant over machine states, run_add composition, a one-iteration lemma (4 steps), induction on the trip count, BitVec decrement via 0xFF (toNat + omega), ring on BitVec
- **Notes:** Liveness on a deterministic machine. Witness k = 4n + 1. Trap: the beq at pc 0 compares with x0, so `rf 0 = 0` is needed and must be carried through the invariant. Checked: `BitVec.ofNat 8 (n+1) + 0xFF#8 = BitVec.ofNat 8 n` by eq_of_toNat_eq + simp [toNat_add] + omega. `ring` on BitVec needs Mathlib.Data.BitVec and Mathlib.Tactic.Ring. BANNED: bv_decide.

#### M209 · A reorder buffer commits in program order

`reorder_buffer_program_order` · medium · 10-15 min

- **Spec:** State `{issued : Nat, rob : List (Nat × Bool), committed : List Nat}`, where a rob entry is (tag, done). `inductive RStep` has three rules. `issue` appends (issued, false) and increments issued. `complete t` marks the entry with tag t done by `rob.map (fun e => if e.1 = t then (e.1, true) else e)`, in any order. `commit` requires `rob = (t, true) :: rest` and moves t to the end of committed. Prove `rob_order : ReflTransGen RStep init s → s.committed ++ s.rob.map Prod.fst = List.range s.issued`, the corollary `committed_in_order : ReflTransGen RStep init s → s.committed = List.range s.committed.length`, and the sanity witness `ooo_possible : ∃ s, ReflTransGen RStep init s ∧ (1, true) ∈ s.rob ∧ (0, false) ∈ s.rob`: completion really can happen out of order, so the order theorem is not vacuous.
- **Constructs:** rule induction on ReflTransGen, List.map over a modified list (map_map, fst unchanged), List.range_succ, List.range_eq_range' + List.range'_eq_append_iff, witness chain
- **Notes:** Tier check re-run: `cases st <;> grind [List.range_succ]` fails in the complete case. Checked: `List.range_eq_append_iff` does NOT exist; the corollary goes through `List.range_eq_range'` and `List.range'_eq_append_iff`. The ROB hard adds values and operand forwarding.

#### M210 · A write-back cache refines flat memory

`write_back_cache_refinement` · medium · 15-20 min

- **Spec:** A direct-mapped cache with 4 lines. `Line := {valid dirty : Bool, tag data : Nat}`, `Sys := {c : Fin 4 → Line, m : Nat → Nat}`, `idx a := a % 4`, `tag a := a / 4`. Frozen: `view s a` (the line's data on a hit, i.e. valid with a matching tag, otherwise `m a`); `fill` (on a miss, write the victim back to `tag*4 + i` iff it is valid and dirty, then load the block clean); `read s a : Nat × Sys`; `write s a v` (write-allocate, set dirty); and the invariant `Clean s := ∀ i, (c i).valid ∧ ¬(c i).dirty → (c i).data = m ((c i).tag * 4 + i)`. Prove `read_ok : Clean s → (read s a).1 = view s a ∧ view (read s a).2 = view s ∧ Clean (read s a).2` and `write_ok : Clean s → view (write s a v) = Function.update (view s) a v ∧ Clean (write s a v)`.
- **Constructs:** abstraction-function refinement (view), the invariant needed for silent clean evictions, Function.update, funext, div/mod address arithmetic with omega
- **Notes:** Lesson: abstraction-function refinement, and why the clean-line invariant is needed (a stale clean line would be dropped silently on eviction and the view would change). Optionally add `stale_counterexample : ∃ s a, ¬ (view (read s a).2 = view s)`. Trap: `(t*4 + i) % 4 = i` and `(t*4 + i) / 4 = t` need `i < 4` (omega with `i.isLt`). The victim's write-back address differs from a on a miss.

#### M211 · Directory MSI keeps a single writer

`directory_msi_single_writer` · medium · 15-20 min

- **Spec:** For `{n : Nat}` and `inductive MSI | M | S | I`, the state is `Sys n := {st : Fin n → MSI, owner : Option (Fin n), sharers : Fin n → Bool}`, initially all I, no owner and no sharers. Requests consult ONLY the directory, never the other caches. `getS i` (requires st i = I): if there is an owner o, downgrade o to S and add it to sharers; then clear the owner, set i to S and add it to sharers. `getM i` (requires st i ≠ M): invalidate every j with `sharers j` or `owner = some j`, leave the other caches untouched, set i to M, `owner := some i`, and clear the sharers. `evict i`: set i to I, remove it from sharers, and clear the owner if it was i. Prove `swmr : ReflTransGen DStep init s → ∀ i j, i ≠ j → s.st i = M → s.st j = I`.
- **Constructs:** invariant strengthening (directory agrees with caches), rule induction, if-then-else on Fin n functions, Option case analysis
- **Notes:** Replaces the draft's snooping-MSI SWMR medium: with getM invalidating everyone, `induction h; cases st <;> grind [getS, getM, evict]` closes SWMR directly for general n (checked). Here SWMR alone is not inductive (the same grind fails, try? only reuses the theorem; checked). The learner needs the directory-consistency invariant `(∀ j, st j = M ↔ owner = some j) ∧ (∀ j, st j = S → sharers j) ∧ (owner.isSome → ∀ j, st j ≠ S)`. The first two clauses were checked to be inductive by grind; without the third the SWMR consequence fails. The snooping MSI-with-data hard uses SWMR as its first milestone.

#### M212 · Store buffering: forbidden under SC, allowed under TSO

`store_buffering_sc_vs_tso` · medium · 15-20 min

- **Spec:** The SB litmus test (T0: x := 1; r0 := y. T1: y := 1; r1 := x) under two machines. SCStep is copied from the SC-witness warm-up. TStep has per-thread FIFO buffers `b0 b1 : List (Bool × Nat)`, stores that append, loads that forward from the newest entry of their own buffer (else memory), and drain0/drain1 steps that move a head into memory. Prove `sc_forbids : ReflTransGen SCStep init s → s.pc0 = 2 → s.pc1 = 2 → ¬(s.r0 = 0 ∧ s.r1 = 0)` and `tso_allows : ∃ s, ReflTransGen TStep tinit s ∧ s.pc0 = 2 ∧ s.pc1 = 2 ∧ s.b0 = [] ∧ s.b1 = [] ∧ s.r0 = 0 ∧ s.r1 = 0`.
- **Constructs:** inductive invariant strengthening (pc facts plus the final disjunction), rule induction on ReflTransGen with cases on the step, TSO store-buffer semantics, witness chain
- **Notes:** The draft's tier check: simp, simp_all, aesop, grind, omega, decide, exact? and try? all fail on both specs. Solution path: the invariant `(pc0 ≥ 1 → x = 1) ∧ (pc1 ≥ 1 → y = 1) ∧ pc0 ≤ 2 ∧ pc1 ≤ 2 ∧ (pc0 = 2 → pc1 = 2 → r0 = 1 ∨ r1 = 1)` closes by `cases st <;> simp_all`. Witness schedule: st0, st1, ld0, ld1, drain0, drain1. Trap: the naive invariant without the pc facts is not inductive.

#### M213 · Message passing: forbidden under TSO, allowed under PSO

`message_passing_tso_vs_pso` · medium · 20 min

- **Spec:** The MP litmus test: T0 runs `x := 1; y := 1` and T1 runs `r0 := y; r1 := x`. In TStep, T0's buffer drains only at its head (FIFO). PStep is identical except that a drain may remove the OLDEST buffered entry for ANY location (PSO: stores to different locations may leave out of order, stores to the same location may not). Prove `mp_tso : ReflTransGen TStep tinit s → s.pc1 = 2 → s.r0 = 1 → s.r1 = 1` and `mp_pso : ∃ s, ReflTransGen PStep tinit s ∧ s.pc1 = 2 ∧ s.r0 = 1 ∧ s.r1 = 0`.
- **Constructs:** invariant over store-buffer contents (the buffer is the right suffix of [(x,1),(y,1)] for pc0 and the drained count), memory monotonicity (mem y = 1 → mem x = 1), List cases on the buffer, contrasting witness chain
- **Notes:** Teaches why TSO's FIFO drain order matters, which SB does not show. The PSO drain rule was fixed: the draft's 'drain any entry' would also reorder same-address stores, which is not PSO. The invariant has to mention the buffer shape for each pc0. The PSO witness drains (y,1) before (x,1). Run the §11 tactic list once the definitions are frozen. Expected to fail, as for SB. Ban grind/try? if they close it.

#### M214 · Store-to-load forwarding is invisible to one thread

`store_forwarding_single_thread` · medium · 20 min

- **Spec:** One thread runs `prog : List Op` with `Op := st (l v : Nat) | ld (r l : Nat)`. The TSO1 state is `{pc, mem : Nat → Nat, buf : List (Nat × Nat), regs : Nat → Nat}`: a store appends to buf, a load uses `rd mem buf l` (the newest matching entry, found by `find?` on `buf.reverse`, else `mem l`), and drain moves the head into mem. The SC state is `{pc, mem, regs}`. Frozen `applyBuf mem buf := buf.foldl (fun m e => Function.update m e.1 e.2) mem`. Prove `forward_sound : rd mem buf l = applyBuf mem buf l` and `tso1_is_sc : ReflTransGen T1Step init s → ReflTransGen SCStep scInit ⟨s.pc, applyBuf s.mem s.buf, s.regs⟩`.
- **Constructs:** List foldl/reverse/find? reasoning (foldl_cons, reverse_cons, find?_append), induction on buf generalizing mem, abstraction function with stuttering (a drain maps to zero SC steps), ReflTransGen.tail in the simulation
- **Notes:** The small fixed version of 'well-synchronized TSO programs behave as SC'. The fenced-TSO hard generalizes it to two threads. Trap: forwarding must pick the NEWEST entry. A `find?` on `buf` itself makes forward_sound false, and the card should say so. A drain is definitional on applyBuf (foldl on a cons).

#### H124 · Burch-Dill flushing for a 2-stage pipeline with branch squash

`branch_squash_pipeline_flush` · hard · 15-20 min

- **Spec:** The full tiny ISA (with beq) and `istep prog`. Pipeline `Pipe := {pc : Nat, rf : Reg → Word, latch : Option (Nat × Instr)}`, where the latch holds an instruction together with its own pc. Stages are IF | EX, with predict-not-taken. In one `pstep prog`: if the latch holds a taken beq, the cycle redirects pc to the target, empties the latch and fetches nothing (squash). Otherwise it executes the latched instruction into rf, fetches `prog[pc]?` into the latch and advances pc iff something was fetched. Frozen: `flush p` (none ↦ ⟨pc, rf⟩; some (q, i) ↦ `exec i ⟨q, rf⟩`), `k p := if taken p.latch p.rf then 0 else 1`, and `Inv prog p := ∀ q i, p.latch = some (q, i) → prog[q]? = some i ∧ p.pc = q + 1`. Prove `inv_init : Inv prog ⟨pc0, rf, none⟩`, `inv_step : Inv prog p → Inv prog (pstep prog p)`, `commute : Inv prog p → flush (pstep prog p) = (istep prog)^[k p] (flush p)`, and `progress : k p = 0 → k (pstep prog p) = 1` (a squash cycle is always followed by a cycle that makes progress, so the stuttering refinement is not vacuous).
- **Constructs:** Burch-Dill flush abstraction, stuttering refinement (k ∈ {0,1}), pipeline invariant relating latch pc to fetch pc, Option/beq case splits, Function.iterate
- **Notes:** Replaces the draft's ALU-only 2-stage pipeline. That version's commute is closed by `grind [flush, pstep, istep, complete]` and by `unfold ...; split <;> simp_all` (checked), so it was a trivial problem. Tier check on this version: `grind [flush, pstep, istep, k, fetch, taken, exec, Inv]` fails on commute, and try? only reuses the theorem (checked). The same grind closes inv_step and progress, which is acceptable for side lemmas, but each spec region's stub must still fail. Lesson: control hazards, squash, and why the square needs a variable number of ISA steps. The forwarding hard adds data hazards.

#### H125 · Parallel-prefix (Sklansky) carry network

`parallel_prefix_adder` · hard · 1-1.5 h

- **Spec:** The frozen definitions are: the generic inclusive scan `iscan op : List α → List α` (`[] ↦ []`, `a :: as ↦ a :: (iscan op as).map (op a)`); the Sklansky divide-and-conquer network `sk op` (split at half, recurse on both halves, then combine the last prefix of the left half into every element of the right half; well-founded on length); the carry operator `gpOp (lo hi : Bool × Bool) := (hi.1 || (hi.2 && lo.1), lo.2 && hi.2)`; and `gpList x y := (List.range w).map (fun i => (x.getLsbD i && y.getLsbD i, x.getLsbD i ^^ y.getLsbD i))`. Prove `sk_eq_iscan (assoc : ∀ a b c, op (op a b) c = op a (op b c)) : sk op xs = iscan op xs` and `prefix_carry (h : i < w) : ((sk gpOp (gpList x y)).getD i (false, false)).1 = BitVec.carry (i + 1) x y false`.
- **Constructs:** well-founded recursion and its functional induction (sk.induct, or strong induction on length), associativity, a scan-append lemma, List.getD/getElem with map/range, BitVec.carry_succ
- **Milestones:**
  1. gpOp_assoc : gpOp (gpOp a b) c = gpOp a (gpOp b c) (by decide with Mathlib.Data.Fintype.Prod, or destructure the pairs and revert; decide)
  2. iscan_append (assoc) (hl : l ≠ []) : iscan op (l ++ r) = iscan op l ++ (iscan op r).map (op ((iscan op l).getLast (by simpa using hl)))
  3. sk_eq_iscan by sk.induct (or strong induction on xs.length) using iscan_append and List.take_append_drop
  4. iscan_gp_carry : i < w → ((iscan gpOp (gpList x y)).getD i (false,false)).1 = BitVec.carry (i+1) x y false, by induction on i with carry_succ
- **Notes:** Solution path in one line: decide assoc, prove iscan_append by induction on l (map_map + assoc), prove sk = iscan by functional induction, then link to the carry by induction on i. Checked: sk compiles with the given termination_by/decreasing_by, `sk.induct` exists, #eval agrees with iscan, `grind [sk, iscan]` fails, and decide on gpOp assoc needs Mathlib.Data.Fintype.Prod. Builds on the carry-lookahead medium. BANNED: bv_decide. Caveat: the `none` branch of `match l.getLast?` is unreachable; keep it in the frozen def (the termination proof was checked only for this form).

#### H126 · Sequential shift-add multiplier

`shift_add_multiplier` · hard · 45-75 min

- **Spec:** For `{w : Nat}`, the datapath is `structure MulSt w := (acc a b : BitVec w)`. One clock cycle is `mstep s := {acc := if s.b.getLsbD 0 then s.acc + s.a else s.acc, a := s.a <<< 1, b := s.b >>> 1}`, and `mrun : Nat → MulSt w → MulSt w` iterates it. Prove `mul_correct (x y : BitVec w) : (mrun w ⟨0#w, x, y⟩).acc = x * y`: after exactly w cycles the accumulator holds the product mod 2^w.
- **Constructs:** loop invariant acc + a * b = x * y on a sequential circuit, lsb decomposition b = 2*(b >>> 1) + lsb via toNat, shiftLeft as multiplication by 2, iterated shifts (shiftRight_add), ushiftRight_eq_zero, ring on BitVec
- **Milestones:**
  1. split_b : a * b = (a <<< 1) * (b >>> 1) + (if b.getLsbD 0 then a else 0)
  2. inv_step : s.acc + s.a * s.b = x * y → (mstep s).acc + (mstep s).a * (mstep s).b = x * y
  3. mrun_b : (mrun k s).b = s.b >>> k, then y >>> w = 0#w by BitVec.ushiftRight_eq_zero
  4. mrun_inv : the invariant holds after k cycles (induction on k generalizing s)
- **Notes:** Solution path in one line: prove split_b through toNat, then the step invariant with ring, then iterate, and finish with b >>> w = 0. BANNED: bv_decide, getLsbD_mul, mulRec (core's bit-blasted multiplication is itself shift-add; both names were checked to exist). Checked: the w = 4 instance is closed by `decide` (axioms propext, Quot.sound), which is why the statement is for general w. `ring` needs Mathlib.Data.BitVec + Mathlib.Tactic.Ring, and it does not normalize `1#w`/`0#w` literals: keep `if … then a else 0`.

#### H127 · 3-stage pipeline with forwarding refines the ISA

`forwarding_pipeline_burch_dill` · hard · 45-75 min

- **Spec:** An ALU-only ISA (add/xor/addi through `wr`), with frozen source selectors `rs1 i`, `rs2 i` and an ALU function `alu i a b`. The pipeline is `{pc, rf, d : Option Instr, e : Option (Instr × Word × Word)}` with stages IF | ID (operand read) | EX+WB. In one `pstep`: e writes back with `wr`; d moves to e carrying operands read by `fwd e rf r`, which is the ALU result of j if `e = some (j, a, b)`, `j.rd ≠ 0` and `j.rd = r`, and `rf r` otherwise (rf here is the OLD rf); and `prog[pc]?` is fetched into d. Frozen `flush` completes e (with its stored operands) and then d. `Inv p := ∀ i a b, p.e = some (i, a, b) → a = p.rf (rs1 i) ∧ b = p.rf (rs2 i)`. Prove `inv_step : Inv (pstep prog p)` (for every p), `commute (h : Inv p) : flush (pstep prog p) = istep prog (flush p)`, `refines (h : Inv p) : flush ((pstep prog)^[n] p) = (istep prog)^[n] (flush p)`, and `no_forward_bug : ∃ prog p, Inv p ∧ flush (pstepNF prog p) ≠ istep prog (flush p)`, where pstepNF reads `rf` directly instead of `fwd`.
- **Constructs:** Burch-Dill with an invariant, bypass/forwarding correctness, the x0 guard in the forwarding condition, Option/product case splits, Function.iterate induction, a concrete counterexample
- **Milestones:**
  1. fwd_ok : fwd e rf r = (completeE e rf) r (the bypass returns the value the register holds after writeback; it needs the j.rd ≠ 0 guard to match wr)
  2. inv_step : Inv (pstep prog p), which holds unconditionally from fwd_ok
  3. commute under Inv
  4. refines by induction on n using inv_step and commute (iterate_succ_apply')
  5. no_forward_bug with e = some (addi 1 0 5, 0, 0), d = some (add 2 1 1), all-zero rf: forwarding gives x2 = 10, pstepNF gives 0
- **Notes:** Solution path in one line: fwd_ok by cases on e and wr's if, then Inv by fwd_ok, then commute by unfolding with Inv rewriting the stored operands, then iterate induction, then evaluate the counterexample at register 2 (`congrArg (·.rf 2)` + decide/rfl). The counterexample shows that the forwarding hardware is necessary. The draft's counterexample (add 1 0 0) wrote 0 and could not differ from the stale value; replaced. Trap: forwarding a result into a read of x0 would be wrong. Retimed from 1-1.5 h. Builds on the branch-squash medium (control hazards); this one is about data hazards. BANNED: bv_decide.

#### H128 · Out-of-order completion with in-order commit is correct

`rob_operand_forwarding` · hard · 1.5-2 h

- **Spec:** `Reg := Fin 4`, Nat values, an arbitrary ALU `f : Nat → Nat → Nat` (an explicit parameter), `Instr := {dst src1 src2 : Reg}`, `exec f rf i := Function.update rf i.dst (f (rf i.src1) (rf i.src2))` and the in-order reference `ref f prog rf0 k := (prog.take k).foldl (exec f) rf0`. The machine is `{rf, rob : List Entry, next : Nat}` with `Entry := {ins : Instr, val : Option Nat}`. Steps: `issue` (next < prog.length) appends `prog[next]` with val none and increments next. `complete k` (k < rob.length) sets `rob[k].val := some (f a b)`, provided `src (rob.take k) rf (src1/src2) = some a / some b`; here `src older rf r` reads the youngest older entry writing r (its val, where none means not ready and blocks), and otherwise `some (rf r)`. `commit` pops a head with `val = some v` into `rf` at its dst. Prove `rob_correct : ReflTransGen (OStep f prog) ⟨rf0, [], 0⟩ s → s.rob = [] → s.rf = ref f prog rf0 s.next`.
- **Constructs:** refinement against a fold-defined reference, an invariant with indexed list facts, youngest-writer lookup via reverse/find?, List.set/take/drop/getElem? lemmas, rule induction
- **Milestones:**
  1. ref_succ : prog[k]? = some i → ref f prog rf0 (k+1) = exec f (ref f prog rf0 k) i (List.take_add_one + List.foldl_append)
  2. Inv s : with c = s.next - s.rob.length: s.rf = ref c ∧ ∀ j < rob.length, rob[j].ins = prog[c+j] ∧ (rob[j].val = some v → v = f (ref (c+j) src1) (ref (c+j) src2))
  3. src_ok : Inv s → src (s.rob.take j) s.rf r = some v → v = ref f prog rf0 (c + j) r
  4. inv_preserved : Inv s → OStep f prog s s' → Inv s'
  5. rob_correct from Inv at rob = [] (then c = next)
- **Notes:** Solution path in one line: ref_succ by take_add_one + foldl_append, then src_ok by induction on j (no writer found means no intervening write, so rf agrees with ref (c+j) at r), then step cases (complete may recompute the same value), then the final instance. Upper end of the hard band: a Tomasulo-lite. If authoring runs past 2 h, cut to Reg := Fin 2 and a single source operand, or give src_ok in the spec. Builds on the reorder-buffer medium.

#### H129 · Snooping MSI coherence refines an atomic memory

`msi_refines_atomic_memory` · hard · 1-1.5 h

- **Spec:** For `{n : Nat}` and one block, the state is `{st : Fin n → MSI, dat : Fin n → Nat, mem : Nat}`, initially all I with mem = 0. The labeled step relation is `MStep : Sys → Option Ev → Sys → Prop` with `Ev := ld (i : Fin n) (v : Nat) | st (i : Fin n) (v : Nat)`. Internal steps (label none): `getS_owner i j` (j in M is downgraded to S and writes back; i gets S with dat j), `getS_mem i` (no M anywhere; i gets S with mem), `getM_owner i j` (i takes M with dat j; all others go to I), `getM_mem i` (no M anywhere; i takes M with mem; all others go to I), and `evict i` (an M line writes back; i goes to I). Visible steps: `load i` requires `st i ≠ I` and emits `ld i (dat i)`; `store i v` requires `st i = M`, sets dat i := v and emits `st i v`. The atomic spec `ASpec : Nat → Option Ev → Nat → Prop`: a load returns the current value, a store sets it, none stutters. With the labeled multi-step closures `MTrace`/`ATrace` over `List Ev`, prove trace inclusion `msi_refines : MTrace init tr s → ∃ v, ATrace 0 tr v`.
- **Constructs:** labeled transition systems and trace inclusion, forward simulation with an abstraction value, SWMR plus the data-value invariant, Fin n function updates, case split on the owner
- **Milestones:**
  1. swmr : reachable s → ∀ i j, i ≠ j → s.st i = M → s.st j = I
  2. data_value : reachable s → ∃ v, (∀ i, s.st i ≠ I → s.dat i = v) ∧ ((∀ i, s.st i ≠ M) → s.mem = v)
  3. step_sim : the joint invariant with value v → MStep s e s' → ∃ v', ASpec v e v' ∧ the invariant holds for s' with v'
  4. msi_refines by induction on the trace, carrying v
- **Notes:** Solution path in one line: prove SWMR + data-value jointly by rule induction (SWMR rules out an S line coexisting with M), then simulate each labeled step by ASpec, then do trace induction. Resolved a draft open question: the spec is trace inclusion, so no abstraction function needs to be frozen; the existential is only the final atomic value. For these snooping definitions the SWMR milestone is quick (grind-closable after induction, checked on the data-free version), so the weight is in the data-value invariant and the trace simulation. The directory MSI medium is the warm-up. n stays general.

#### H130 · Fence before every load makes TSO sequentially consistent

`fenced_tso_is_sc` · hard · 1.5-2 h

- **Spec:** Two threads `prog : Fin 2 → List Op` with `Op := st (l v : Nat) | ld (r l : Nat) | fence`. The TSO state is `{pc : Fin 2 → Nat, mem : Nat → Nat, buf : Fin 2 → List (Nat × Nat), regs : Fin 2 → Nat → Nat}` with the frozen TSO rules (a store appends, a load forwards, fence is enabled only when the thread's own buffer is empty, drain at the head). The SC state is `{pc, mem, regs}`, where stores write memory directly and fence is a no-op. With `Fenced p := ∀ i r l, p[i]? = some (.ld r l) → ∃ j, i = j + 1 ∧ p[j]? = some .fence`, prove `fenced_tso_sc (h : ∀ t, Fenced (prog t)) : ReflTransGen (TSOStep prog) tinit s → (∀ t, s.buf t = []) → ReflTransGen (SCStep prog) scInit ⟨s.pc, s.mem, s.regs⟩`.
- **Constructs:** lagging-PC forward simulation (SC pc = TSO pc − |buf|), buffer-window invariant (buffered entries are exactly the store instructions just before pc), stuttering simulation, rule induction, List drop/take/getElem? reasoning
- **Milestones:**
  1. window : reachable s → ∀ t, (s.buf t).length ≤ s.pc t ∧ s.buf t = the (l, v) of the store instructions of prog t at positions pc t − |buf t| … pc t − 1 (all of them stores)
  2. fenced_empty : Fenced (prog t) → window → (prog t)[s.pc t]? = some (.ld r l) → s.buf t = [] (the instruction before a load is a fence, so it is not in the window)
  3. sim_step : R s σ → TSOStep s s' → ∃ σ', ReflTransGen SCStep σ σ' ∧ R s' σ', where R = (SC pc t = pc t − |buf t|, SC mem = TSO mem, regs equal); a drain matches the lagging SC store, and a buffered store matches zero SC steps
  4. fenced_tso_sc from R when the buffers are empty
- **Notes:** Solution path in one line: prove the window invariant by rule induction, then a step simulation into the lagging relation R, then induction on the TSO trace. This is the topic's DRF-SC-style theorem (the fenced special case of triangular-race freedom). The SB medium shows the hypothesis is necessary, and the single-thread forwarding medium is the small fixed version. Trap for the card: a simulation that flushes all buffers (SC mem = TSO mem with every buffer applied) fails, because another thread's buffered value would become visible to a fenced load.

**Features checked at the pin:**

| Feature | OK | Evidence |
|---|---|---|
| BitVec.ofFnLE / getLsbD_ofFnLE location (draft said core) | yes | Core-only file: `Unknown constant BitVec.ofFnLE`. Defined in Batteries/Data/BitVec/Basic.lean and Lemmas.lean. With `import Batteries.Data.BitVec`: `@BitVec.getLsbD_ofFnLE : (BitVec.ofFnLE f).getLsbD i = if h : i < n then f ⟨i, h⟩ else false`. The ripple-carry problem must import Batteries.Data.BitVec (or Mathlib). |
| BitVec.carry_succ, carry_zero, getLsbD_add, eq_of_getLsbD_eq, Bool.atLeastTwo | yes | #check: `BitVec.carry_succ : carry (i + 1) x y c = (x.getLsbD i).atLeastTwo (y.getLsbD i) (carry i x y c)`; `carry_zero : carry 0 x y c = c`; `getLsbD_add : i < w → (x + y).getLsbD i = (x.getLsbD i ^^ (y.getLsbD i ^^ carry i x y false))`; `eq_of_getLsbD_eq : (∀ i, i < w → x.getLsbD i = y.getLsbD i) → x = y`; `Bool.atLeastTwo : Bool → Bool → Bool → Bool` |
| ring on BitVec w (imports corrected) | yes | `example {w} (a b c : BitVec w) : a * (b * c + a) = a * a + c * (a * b) := by ring` compiles with `import Mathlib.Data.BitVec` + `import Mathlib.Tactic.Ring`. With only Mathlib.Tactic.Ring: `ring_nf made no progress` (no CommRing instance). With only Mathlib.Data.BitVec: `unknown tactic`. |
| Relation.ReflTransGen requires Mathlib | yes | Core-only file: `Unknown identifier Relation.ReflTransGen`. With `import Mathlib.Logic.Relation`, `#check @Relation.ReflTransGen.head_induction_on` resolves. |
| Function.update API (Mathlib.Logic.Function.Basic) | yes | `Function.update_of_ne : a ≠ a' → ∀ v f, Function.update f a' v a = f a`; `Function.update_self : Function.update f a v a = v` (read index first in update_of_ne) |
| bv_decide axioms (ban rationale) and its import | yes | Needs `import Std.Tactic.BVDecide` (or Mathlib); without it: `to use bv_decide, please include import Std.Tactic.BVDecide`. With Mathlib, 4-bit `x + y = y + x := by bv_decide` -> axioms [propext]; 8-bit `x * y = y * x` -> [propext, Classical.choice, Quot.sound, t8._native.bv_decide.ax_1_5] |
| Tier check: simple ALU-only 2-stage pipeline commute (draft medium) | **no** | `grind [flush, pstep, istep, complete]` CLOSES `flush (pstep prog p) = istep prog (flush p)`, and so does `unfold flush pstep istep; split <;> simp_all [complete]`; try? suggests `grind only [...]`. The draft medium was trivial and has been reshaped to a branch-squash pipeline. |
| Tier check: 2-stage pipeline with predict-not-taken beq and squash (revised medium) | yes | With `Pipe := {pc, rf, latch : Option (Nat × Instr)}`, `k p := if taken p.latch p.rf then 0 else 1` and `Inv prog p := ∀ q i, p.latch = some (q,i) → prog[q]? = some i ∧ p.pc = q+1`, the spec `commute (h : Inv prog p) : flush (pstep prog p) = (istep prog)^[k p] (flush p)` is NOT closed: `grind [flush, pstep, istep, k, fetch, taken, exec, Inv]` fails, and try? only offers `grind only [commute]`. The supporting `inv_step` and `k p = 0 → k (pstep prog p) = 1` ARE closed by that grind (acceptable as side lemmas). |
| Tier check: snooping MSI SWMR for general n (draft medium) | **no** | With getS/getM/evict defined as functions `Fin n → MSI`, `induction h with \| refl => grind \| tail _ s ih => cases s <;> grind [getS, getM, evict]` CLOSES swmr for general n. SWMR is directly inductive, so the proof is 3 lines. The draft claim 'grind fails on general n' does not hold for these definitions; the medium has been reshaped to a directory protocol. |
| Tier check: directory MSI SWMR (revised medium) | yes | Requests consult only the directory (owner : Option (Fin n), sharers : Fin n → Bool). `induction h; cases st <;> grind [getS, getM, evict]` FAILS on SWMR, and try? only offers `grind only [swmr]`. Feasibility: the strengthened invariant `(∀ j, st j = M ↔ owner = some j) ∧ (∀ j, st j = S → sharers j = true)` is inductive (closed by `cases st <;> (unfold Inv at *; grind [getS, getM, evict])`). The SWMR consequence also needs the clause `owner.isSome → ∀ j, st j ≠ S`; without it grind finds the countermodel (an S line next to an M owner). |
| Tier check: XOR swap on the tiny ISA (draft medium) | **no** | `simp [run, istep, swapProg, exec, wr, ha, hb, hab, Function.update_apply, Ne.symm hab, ← BitVec.xor_assoc]` leaves only `rf a ^^^ rf b ^^^ rf b = rf a`, which closes with xor_assoc/xor_self/xor_zero. The aliasing theorem `(run (swapProg a a) 3 ⟨0, rf⟩).rf a = 0` is closed by `simp [run, istep, swapProg, exec, wr, ha]` alone. Retiered to easy. |
| Tier check: carry-lookahead closed form | yes | `grind [claCarry, g, p, BitVec.carry_succ]` fails on `claCarry x y i ↔ BitVec.carry i x y false = true`, and try? only offers `grind only [t1]` (itself) |
| ROB program-order invariant and corollary | yes | `induction h; cases st <;> grind [List.range_succ]` fails in the complete case (the map preserving fst needs map_map). `List.range_eq_append_iff` does NOT exist. The corollary `l ++ r = List.range n → l = List.range l.length` was proved by `rw [List.range_eq_range'] at h ⊢; obtain ⟨k, hk, h1, h2⟩ := List.range'_eq_append_iff.mp h.symm; subst h1; simp` (compiled). |
| Shift-add multiplier at w = 4 is decide-closable; core multiplication lemmas exist (ban list) | yes | `theorem m4 : ∀ x y : BitVec 4, (mrun 4 ⟨0, x, y⟩).acc = x * y := by decide` succeeded with axioms [propext, Quot.sound]. #check: `BitVec.mulRec : BitVec w → BitVec w → ℕ → BitVec w`; `BitVec.getLsbD_mul : (x * y).getLsbD i = (x.mulRec y w).getLsbD i`; `BitVec.add_eq_adc : x + y = (x.adc y false).2`; `BitVec.ushiftRight_eq_zero : w ≤ n → x >>> n = 0#w`; `BitVec.shiftRight_add : x >>> (n + m) = x >>> n >>> m`; `BitVec.shiftLeft_eq_mul_twoPow` |
| Sklansky scan definition, its functional induction, and gpOp associativity | yes | `sk` with `termination_by xs => xs.length` and `decreasing_by all_goals (simp only [List.length_take, List.length_drop, List.length_cons]; omega)` compiles. `#check @sk.induct` resolves. #eval sk (·+·) [1..7] = iscan = [1,3,6,10,15,21,28]. `grind [sk, iscan]` fails on `sk op xs = iscan op xs`. `gpOp_assoc` by `decide` FAILS in core (`failed to synthesize Decidable (∀ a b c : Bool × Bool, ...)`); it works with `import Mathlib.Data.Fintype.Prod`, or by destructuring the pairs and `revert ...; decide`. |
| BitVec 8 decrement via addi 0xFF | yes | `BitVec.ofNat 8 (n + 1) + 0xFF#8 = BitVec.ofNat 8 n := by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega` compiled; it holds even without `n + 1 < 256` |
| Tier check: SB under SC and TSO (from the draft, not re-run) | yes | Draft p6_tier.lean: simp, simp_all, aesop, grind, omega, decide, exact? and try? all fail on sc_forbids and tso_allows. The invariant `(pc0 ≥ 1 → x = 1) ∧ (pc1 ≥ 1 → y = 1) ∧ pc0 ≤ 2 ∧ pc1 ≤ 2 ∧ (pc0 = 2 → pc1 = 2 → r0 = 1 ∨ r1 = 1)` closes by `cases st <;> simp_all`. |
| Missing names (do not put on cards) | **no** | Unknown: List.range_eq_append_iff, BitVec.getLsbD_eq_testBit, BitVec.toNat_ofBoolListLE, BitVec.ofBoolListLE_cons, BitVec.ushiftRight_ushiftRight, BitVec.ushiftRight_add, BitVec.atLeastTwo (it is Bool.atLeastTwo). List.take_succ is deprecated (use List.take_add_one : take (i+1) l = take i l ++ l[i]?.toList). |
| BitVec.saddOverflow_eq (reason an ALU-flag problem stays dropped) | yes | `BitVec.saddOverflow_eq : x.saddOverflow y = (x.msb == y.msb && !(x + y).msb == x.msb)` resolves; it states the whole overflow-flag spec in one lemma |

**Open questions for the topic pilot:**

- IDs: topic 12's easy warm-ups (now 4) must be appended after the existing easy IDs (E128+ if topic 11 adds none), and medium/hard IDs follow topic 11's. The orchestrator must assign them consistently with the topic-11 catalog.
- Shared ISA: tiny_isa_xor_swap (easy), x0_stays_zero, countdown_loop and branch_squash_pipeline_flush should carry byte-identical frozen Instr/St/wr/exec/istep/run (the forwarding hard uses the ALU subset). Confirm that duplicating spec definitions across files is acceptable, since problems cannot import each other.
- True DRF-SC (happens-before over lock/unlock plus race-freedom of every SC execution) is still out of scope: it needs a much larger frozen spec. Decide whether to add a fixed instance such as 'SB with mfence between the store and the load forbids 0/0 under TSO'. It would partly repeat the buffer-shape invariant that the MP medium teaches.
- A load-use stall (a memory stage with k ∈ {0,1} from stalls rather than squashes) would be another pipeline lesson. It was left out because branch_squash_pipeline_flush already teaches stuttering refinement.
- rob_operand_forwarding may exceed 2 h. If authoring confirms that, shrink it to Reg := Fin 2 with a single source operand, or give src_ok in the spec.
- The §11 tactic list still has to be run on the frozen definitions of message_passing_tso_vs_pso, write_back_cache_refinement, store_forwarding_single_thread, countdown_loop and the hard problems. Tier checks were re-run here only for CLA, both pipeline variants, both MSI variants, XOR swap and the ROB order invariant.
- branch_squash_pipeline_flush and directory_msi_single_writer: side theorems (inv_step and progress in the pipeline, the invariant step in MSI) are grind-closable once the learner has the invariant. Decide whether to ban grind on those problems, or accept it because the main spec (commute / SWMR) is not closed by any automation.

<details><summary>Reviewer's changes to the draft</summary>

- XOR swap retiered from medium to easy (tiny_isa_xor_swap). One simp call with xor lemmas closes the main theorem, and plain simp closes the aliasing theorem (checked). It now serves as the warm-up that introduces the frozen ISA, so there are 4 easy problems.
- Replaced two_stage_pipeline_flush with branch_squash_pipeline_flush. The ALU-only version's commute is closed by grind and by unfold+split+simp_all (checked). The new medium adds predict-not-taken beq with squash, a frozen stutter count k ∈ {0,1}, a latch-pc invariant and a progress lemma. grind and try? fail on its commute (checked).
- Replaced msi_single_writer with directory_msi_single_writer. Snooping SWMR for general n is closed by `induction; cases <;> grind` (checked, contradicting the draft). In the directory version SWMR is not inductive, and the learner must find the directory-consistency invariant (checked: it fails without the invariant, the invariant is inductive, and the third clause is needed).
- Corrected features: BitVec.ofFnLE/getLsbD_ofFnLE come from Batteries (Batteries.Data.BitVec), not core. `ring` on BitVec needs both Mathlib.Data.BitVec and Mathlib.Tactic.Ring. ReflTransGen is not in core. `decide` on gpOp associativity needs Mathlib.Data.Fintype.Prod. bv_decide needs Std.Tactic.BVDecide. List.range_eq_append_iff does not exist; use range_eq_range' + range'_eq_append_iff (checked).
- Fixed the PSO model in message_passing_tso_vs_pso and in the modeling rules: a drain removes the oldest entry for any location. The draft's 'any entry' would reorder same-address stores, which PSO does not allow.
- forwarding_pipeline_burch_dill: replaced the broken counterexample (add 1 0 0 writes 0, so stale and forwarded values agree) with addi 1 0 5 ; add 2 1 1. Noted that inv_step holds unconditionally. Retimed to 45-75 min.
- reorder_buffer_program_order: the out-of-order sanity witness is now part of the spec (ooo_possible); the corollary is stated over reachable states; the library path for the corollary is recorded. Retimed to 10-15 min.
- msi_refines_atomic_memory: resolved the absVal open question. The spec is trace inclusion, so the abstraction stays the learner's choice (the data_value milestone is now ∃ v). Spelled out the internal and visible steps.
- x0_stays_zero retimed to 5-10 min (lower end of medium). countdown_loop adds `s.rf 0 = 0` to the postcondition so the x0 invariant is part of the spec.
- write_back_cache_refinement: froze 'write back only if valid and dirty' and the hit condition. parallel_prefix_adder: noted that sk.induct exists and that grind fails on sk_eq_iscan; gpOp_assoc milestone now names the import it needs.
- Duplicate check: no overlap with lean/INDEX.md. E083 (bit vectors) is syntax only; topic-03 compilers, IMP and stack machines are source-language semantics. Within the topic, every adder, pipeline, ROB, coherence and litmus pair teaches a distinct lesson. No existing problems absorbed. Final count: 4 easy, 11 medium, 6 hard.

</details>
