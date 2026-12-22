/- M213 | Message passing: forbidden under TSO, allowed under PSO | 20 min | memory model, TSO, PSO, store buffer, FIFO, litmus test, message passing, inductive invariant, invariant strengthening, inductive relation, Relation.ReflTransGen, induction, rcases, grind, existential witness, List, mathlib
GOAL
  Two threads share the memory cells `x` and `y`, both 0 at the start. The message-passing (MP)
  litmus test is a fixed two-thread program:
      T0:  x := 1;  y := 1          T1:  r0 := y;  r1 := x
  (`r0`, `r1` are T1's private registers). T0 writes a message to `x`, then raises the flag `y`. If T1
  sees the flag, `r0 = 1`, must it also see the message, `r1 = 1`? A store does not write memory at
  once: it enters T0's store buffer, a list of pairs (cell, value) with the oldest entry first. A
  separate drain step may later move an entry to memory. The memory model says which entry:
  (1) under total store order (TSO) only the oldest entry of the buffer (first in, first out). Prove
      that `r0 = 1` forces `r1 = 1` in every run;
  (2) under partial store order (PSO) the oldest entry for either cell. Stores to different cells may
      leave out of order, stores to the same cell may not. Prove that some run ends with `r0 = 1`, `r1 = 0`.
  In a state `s` the program counter `s.pc0` is the number of instructions that T0 has run, and `s.pc1`
  the same for T1. `TStep s s'` (TSO) and `PStep s s'` (PSO) make one step, and
  `Relation.ReflTransGen TStep tinit s` says that zero or more steps lead from the start to `s`.
  Model: one instruction, or one drain, is one atomic step. T1 never stores, so its buffer would stay
  empty: it is left out, and T1's loads read memory. No fences, no locked instructions, no speculation,
  and loads are never reordered with each other.
BANNED: bv_decide

GUIDE
  Entries R1–R12: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib.Logic.Relation

namespace M213

-- BEGIN SPEC
-- A state of the machine: how many instructions each thread has run, the memory cells `x` and `y`,
-- T1's registers `r0` and `r1`, and T0's store buffer `b0`, oldest entry first.
-- An entry is (cell, value), where the cell `false` is `x` and the cell `true` is `y`.
structure TSO where
  pc0 : Nat
  pc1 : Nat
  x : Nat
  y : Nat
  r0 : Nat
  r1 : Nat
  b0 : List (Bool × Nat)

def tinit : TSO := { pc0 := 0, pc1 := 0, x := 0, y := 0, r0 := 0, r1 := 0, b0 := [] }

-- Write the value `v` to the memory cell `l`.
def write (l : Bool) (v : Nat) (s : TSO) : TSO :=
  match l with
  | false => { s with x := v }
  | true => { s with y := v }

-- `TStep s s'`: one instruction, or one drain, leads from `s` to `s'` under TSO.
inductive TStep (s : TSO) : TSO → Prop
  | stx (h : s.pc0 = 0) : TStep s { s with b0 := s.b0 ++ [(false, 1)], pc0 := 1 }  -- T0: x := 1
  | sty (h : s.pc0 = 1) : TStep s { s with b0 := s.b0 ++ [(true, 1)], pc0 := 2 }   -- T0: y := 1
  | ldy (h : s.pc1 = 0) : TStep s { s with r0 := s.y, pc1 := 1 }                   -- T1: r0 := y
  | ldx (h : s.pc1 = 1) : TStep s { s with r1 := s.x, pc1 := 2 }                   -- T1: r1 := x
  -- the entry `(l, v)` goes to memory; the guard says that it is the oldest one in the buffer
  | drain0 (l : Bool) (v : Nat) (rest : List (Bool × Nat)) (h : s.b0 = (l, v) :: rest) :
      TStep s { write l v s with b0 := rest }

-- `PStep s s'`: the same under PSO. The states and the four instructions are those of TSO.
inductive PStep (s : TSO) : TSO → Prop
  | stx (h : s.pc0 = 0) : PStep s { s with b0 := s.b0 ++ [(false, 1)], pc0 := 1 }  -- T0: x := 1
  | sty (h : s.pc0 = 1) : PStep s { s with b0 := s.b0 ++ [(true, 1)], pc0 := 2 }   -- T0: y := 1
  | ldy (h : s.pc1 = 0) : PStep s { s with r0 := s.y, pc1 := 1 }                   -- T1: r0 := y
  | ldx (h : s.pc1 = 1) : PStep s { s with r1 := s.x, pc1 := 2 }                   -- T1: r1 := x
  -- the entry `(l, v)` may have older entries `pre` before it, but `hold`: none of them is for cell `l`
  | drain0 (l : Bool) (v : Nat) (pre post : List (Bool × Nat))
      (h : s.b0 = pre ++ (l, v) :: post) (hold : ∀ e ∈ pre, e.1 ≠ l) :
      PStep s { write l v s with b0 := pre ++ post }
-- END SPEC

/- SKELETON · mp_tso
  1. On paper: T1 never changes `pc0`, `b0`, `x` or `y`. So make a table of the values that these four
     fields can have together. Start from `tinit`, and from every row take each T0 step that its guard
     allows (`stx`, `sty`, `drain0`), until no new row appears. The table is short.
  2. State one conjunction, before any `intro`:
       have hinv : (…) ∧ (…) ∧ (s.pc1 = 2 → s.r0 = 1 → s.r1 = 1) := by
     First part: `s` is in one of the rows of your table, a disjunction with one `∧` per row.
     Second part: between its two loads, T1 knows only `r0`. What does `r0 = 1` say about memory, from
     then on? Third part: the statement itself.
  3. Prove it by induction on the run `hr`                                                    R1
     Checkpoint: two goals, `refl` (your conjunction about `tinit`) and `tail` (from `hs : TStep b✝ c✝`
     and `ih`, your conjunction about `b✝`, prove it about `c✝`).
     `refl`: by computation                                                                   R2
     `tail`: one goal per step, then one per row of the table, then close each                R3, R4, R5
     If `grind` fails, look for `h` in its message: that is the row before the step. Work out by
     hand the row after the step (R6, W2); if your table does not have it, add it.
  4. The statement is the last part of `hinv`                                                 exact hinv.2.2
-/
-- BEGIN SPEC
theorem mp_tso (s : TSO) (hr : Relation.ReflTransGen TStep tinit s) :
    s.pc1 = 2 → s.r0 = 1 → s.r1 = 1 :=
-- END SPEC
  by
    -- WHY: the claim alone is not inductive. The six rows are all that T0 and the drains can produce:
    -- in no row is `y = 1` while the entry for `x` is still in the buffer.
    have hinv :
        ((s.pc0 = 0 ∧ s.b0 = [] ∧ s.x = 0 ∧ s.y = 0) ∨
         (s.pc0 = 1 ∧ s.b0 = [(false, 1)] ∧ s.x = 0 ∧ s.y = 0) ∨
         (s.pc0 = 1 ∧ s.b0 = [] ∧ s.x = 1 ∧ s.y = 0) ∨
         (s.pc0 = 2 ∧ s.b0 = [(false, 1), (true, 1)] ∧ s.x = 0 ∧ s.y = 0) ∨
         (s.pc0 = 2 ∧ s.b0 = [(true, 1)] ∧ s.x = 1 ∧ s.y = 0) ∨
         (s.pc0 = 2 ∧ s.b0 = [] ∧ s.x = 1 ∧ s.y = 1)) ∧
        (s.r0 = 1 → s.x = 1) ∧
        (s.pc1 = 2 → s.r0 = 1 → s.r1 = 1) := by
      induction hr with
      | refl => simp [tinit]
      | tail _ hs ih =>
        cases hs <;> rcases ih with ⟨h | h | h | h | h | h, h1, h2⟩ <;> grind [write]
    exact hinv.2.2

/- SKELETON · mp_pso
  1. On paper: four instructions and two drains. T1 must find the flag in memory while the message is
     still in the buffer. Order the six steps, and write down all seven fields at the end.
  2. Give that state as the witness. The five equations hold by computation                   R7
     Checkpoint: one goal, `Relation.ReflTransGen PStep tinit { pc0 := 2, pc1 := 2, … }`.
  3. Take the six steps in your order. For each one:
       an instruction: its guard holds by computation                                         R8 with R9
       a drain: say which entry leaves, and what is before and after it in the buffer         R8 with R10
       evaluate the new state, so that you can read it                                        R11
     Checkpoint (after the sixth): the two states in the goal are the same, field by field.
  4. Zero steps are left                                                                      R12
-/
-- BEGIN SPEC
theorem mp_pso :
    ∃ s, Relation.ReflTransGen PStep tinit s ∧
      s.pc0 = 2 ∧ s.pc1 = 2 ∧ s.b0 = [] ∧ s.r0 = 1 ∧ s.r1 = 0 :=
-- END SPEC
  by
    refine ⟨{ pc0 := 2, pc1 := 2, x := 1, y := 1, r0 := 1, r1 := 0, b0 := [] }, ?_,
      rfl, rfl, rfl, rfl, rfl⟩
    refine .head (.stx rfl) ?_
    dsimp [tinit]
    refine .head (.sty rfl) ?_
    dsimp
    -- WHY: `y` overtakes `x`. TSO has no such step, because `(true, 1)` is not at the head.
    refine .head (.drain0 true 1 [(false, 1)] [] rfl (by simp)) ?_
    dsimp [write]
    refine .head (.ldy rfl) ?_
    dsimp
    refine .head (.ldx rfl) ?_
    dsimp
    refine .head (.drain0 false 1 [] [] rfl (by simp)) ?_
    dsimp [write]
    exact .refl

end M213

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. (1) `y = 1` in memory means that the entry for `y` has left the buffer. Under first in, first out,
    the entry for `x` left before it. The invariant has to say what is in the buffer, because that is
    where the order of the two stores is kept. (2) Under PSO the entry for `y` may leave first.
H2. (1) The table has six rows: one with `pc0 = 0`, two with `pc0 = 1`, three with `pc0 = 2` (R4). The
    second part of `hinv` is `s.r0 = 1 → s.x = 1`. Prove it with R1, and split into steps and rows
    (R3, R4) before you call `grind [write]` (R5): without the split into rows, `grind` gives up.
    (2) The order is `stx`, `sty`, drain `y`, `ldy`, `ldx`, drain `x`. At the end both cells are 1.
H3. (1) The rows with `pc0 = 1` are `(s.pc0 = 1 ∧ s.b0 = [(false, 1)] ∧ s.x = 0 ∧ s.y = 0)` and
    `(s.pc0 = 1 ∧ s.b0 = [] ∧ s.x = 1 ∧ s.y = 0)`. The `tail` case is
    `cases hs <;> rcases ih with ⟨h | h | h | h | h | h, h1, h2⟩ <;> grind [write]`.
    (2) `refine .head (.stx rfl) ?_`, then `dsimp [tinit]`. The first drain is
    `refine .head (.drain0 true 1 [(false, 1)] [] rfl (by simp)) ?_`, then `dsimp [write]`.
-/
