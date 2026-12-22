/- E134 | An SC interleaving witness | 2-3 min | memory model, sequential consistency, litmus test, store buffering, interleaving, structure update, inductive relation, Relation.ReflTransGen, existential witness, dsimp only, mathlib
GOAL
  Two threads share the memory cells `x` and `y`, both 0 at the start. The store-buffering (SB)
  litmus test is a fixed two-thread program:
      T0:  x := 1;  r0 := y          T1:  y := 1;  r1 := x
  (`r0`, `r1` are registers, private to their thread). Under sequential consistency (SC), one
  instruction runs at a time, each thread's own instructions run in program order, and every load reads
  the latest value from memory. In a state `s : SC`, the program counter `s.pc0` is the number of
  instructions T0 has run, and `s.pc1` the same for T1. `SCStep s s'` runs one instruction, and
  `Relation.ReflTransGen SCStep init s` says that zero or more steps lead from the start to `s`.
  Prove that SC allows the outcome `r0 = 0`, `r1 = 1`: some run finishes both threads with these values.

GUIDE
  Entries R1–R5: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace E134

-- BEGIN SPEC
-- A state of the machine: how many instructions each thread has run, the memory cells `x` and `y`,
-- T0's register `r0` and T1's register `r1`.
structure SC where
  pc0 : Nat
  pc1 : Nat
  x : Nat
  y : Nat
  r0 : Nat
  r1 : Nat

def init : SC := { pc0 := 0, pc1 := 0, x := 0, y := 0, r0 := 0, r1 := 0 }

-- `SCStep s s'`: one instruction leads from `s` to `s'`. The guard `h` says it is that thread's next one.
inductive SCStep (s : SC) : SC → Prop
  | st0 (h : s.pc0 = 0) : SCStep s { s with x := 1, pc0 := 1 }     -- T0: x := 1
  | ld0 (h : s.pc0 = 1) : SCStep s { s with r0 := s.y, pc0 := 2 }  -- T0: r0 := y
  | st1 (h : s.pc1 = 0) : SCStep s { s with y := 1, pc1 := 1 }     -- T1: y := 1
  | ld1 (h : s.pc1 = 1) : SCStep s { s with r1 := s.x, pc1 := 2 }  -- T1: r1 := x
-- END SPEC

/- SKELETON · sb_01_allowed
  1. On paper, order the four instructions so that `r0` ends as 0 and `r1` as 1. Then write down all
     six fields of the final state.
  2. Give that state as the witness. The four equations hold by computation                  R1
     Checkpoint: one goal, `Relation.ReflTransGen SCStep init { pc0 := 2, pc1 := 2, … }`.
  3. Run the four instructions in your order. For each one:
       take the step; its guard holds by computation                                         R2 with R3
       evaluate the new state, so that you can read it                                       R4
     Checkpoint (after the fourth): the two states in the goal are the same, field by field.
  4. Zero steps are left                                                                     R5
-/
-- BEGIN SPEC
theorem sb_01_allowed :
    ∃ s, Relation.ReflTransGen SCStep init s ∧ s.pc0 = 2 ∧ s.pc1 = 2 ∧ s.r0 = 0 ∧ s.r1 = 1 :=
-- END SPEC
  by
    refine ⟨{ pc0 := 2, pc1 := 2, x := 1, y := 1, r0 := 0, r1 := 1 }, ?_, rfl, rfl, rfl, rfl⟩
    refine .head (.st0 rfl) ?_
    dsimp only [init]
    refine .head (.ld0 rfl) ?_
    dsimp only
    refine .head (.st1 rfl) ?_
    dsimp only
    refine .head (.ld1 rfl) ?_
    dsimp only
    exact .refl

end E134

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. A run is a list of steps, and you choose the list. `r0 = 0` means that T0 read `y` before T1 stored
    1 there. Together with the program order of each thread, this fixes the order of all four
    instructions.
H2. T0 runs completely, then T1. Both stores have happened at the end, so `x = 1` and `y = 1` in the
    witness (R1). Each instruction is one use of `Relation.ReflTransGen.head` (R2), whose step is a
    constructor of `SCStep` with `rfl` for the guard (R3).
H3. `refine ⟨{ pc0 := 2, pc1 := 2, x := 1, y := 1, r0 := 0, r1 := 1 }, ?_, rfl, rfl, rfl, rfl⟩`, then
    `refine .head (.st0 rfl) ?_` and `dsimp only [init]`. Do the same for `ld0`, `st1`, `ld1` (with
    plain `dsimp only`), and end with `exact .refl`.
-/
