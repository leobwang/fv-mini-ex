/- M212 | Store buffering: forbidden under SC, allowed under TSO | 15-20 min | memory model, sequential consistency, TSO, store buffer, litmus test, store buffering, inductive invariant, invariant strengthening, inductive relation, Relation.ReflTransGen, induction, cases, simp_all, existential witness, List, mathlib
GOAL
  Two threads share the memory cells `x` and `y`, both 0 at the start. The store-buffering (SB)
  litmus test is a fixed two-thread program:
      T0:  x := 1;  r0 := y          T1:  y := 1;  r1 := x
  (`r0`, `r1` are registers, private to their thread). Can both threads finish with `r0 = 0` and
  `r1 = 0`? That depends on the memory model, the rules for when a store becomes visible. Prove
  (1) under sequential consistency (SC) no run ends that way. One instruction runs at a time, a store
      writes memory at once, and a load reads memory;
  (2) under total store order (TSO) some run does. A store only enters its own thread's store buffer, a
      first-in first-out queue of pairs (cell, value). A separate drain step may later move the oldest
      entry to memory. A load takes the newest entry for its cell in its own thread's buffer, and reads
      memory if there is none; it never sees the other thread's buffer.
  In a state `s` the program counter `s.pc0` is the number of instructions that T0 has run, and `s.pc1`
  the same for T1. `SCStep s s'` and `TStep s s'` make one step, and `Relation.ReflTransGen SCStep init s`
  says that zero or more steps lead from the start to `s`.
  Model: one instruction, or one drain, is one atomic step, and each thread runs its instructions in
  program order. This is a subset of x86-TSO, the memory model of x86 processors. It leaves out fences
  (instructions that wait until the thread's buffer is empty) and locked instructions (a load and a
  store of one cell as a single atomic step, which also empties the buffer).
BANNED: bv_decide

GUIDE
  Entries R1–R12: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib.Logic.Relation

namespace M212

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

/- SKELETON · sc_forbids
  1. On paper: the statement speaks only about states where both threads are finished, so by itself it
     is too weak for an induction. Look at the moment just before the last load, say `ld0`: T1 is
     finished. What must `y` be, and which instruction of T1 is the reason? Turn that into a fact about
     EVERY reachable state, one fact for `x` and one for `y`.
  2. State one conjunction before any `intro`: your two facts, then the statement itself.
       have hinv : (…) ∧ (…) ∧ (s.pc0 = 2 → s.pc1 = 2 → ¬(s.r0 = 0 ∧ s.r1 = 0)) := by
     Prove it by induction on the run `hr`                                                    R1
     Checkpoint: two goals, `refl` (your conjunction about `init`) and `tail` (from `hs : SCStep b✝ c✝`
     and `ih`, your conjunction about `b✝`, prove it about `c✝`).
     `refl`: by computation                                                                   R2
     `tail`: one goal per instruction, then close each from the guard `h` and `ih`            R3, R4
     If a goal is left, read it: which fact about `b✝` would close it, and is that fact in
     your conjunction?                                                                        W1
     To see one case by hand: evaluate the new state, then prove each part                    R5, R6
  3. The statement is the last part of `hinv`                                                 R7
-/
-- BEGIN SPEC
theorem sc_forbids (s : SC) (hr : Relation.ReflTransGen SCStep init s) :
    s.pc0 = 2 → s.pc1 = 2 → ¬(s.r0 = 0 ∧ s.r1 = 0) :=
-- END SPEC
  by
    -- WHY: the statement alone is not inductive. The first two parts say what each store left in memory.
    have hinv : (s.pc0 ≠ 0 → s.x = 1) ∧ (s.pc1 ≠ 0 → s.y = 1) ∧
        (s.pc0 = 2 → s.pc1 = 2 → ¬(s.r0 = 0 ∧ s.r1 = 0)) := by
      induction hr with
      | refl => simp [init]
      | tail _ hs ih => cases hs <;> simp_all
    exact hinv.2.2

-- BEGIN SPEC
-- The TSO machine has the fields of `SC` and one store buffer per thread, `b0` for T0 and `b1` for T1.
-- An entry is (cell, value), where the cell `false` is `x` and the cell `true` is `y`. Oldest entry first.
structure TSO where
  pc0 : Nat
  pc1 : Nat
  x : Nat
  y : Nat
  r0 : Nat
  r1 : Nat
  b0 : List (Bool × Nat)
  b1 : List (Bool × Nat)

def tinit : TSO := { pc0 := 0, pc1 := 0, x := 0, y := 0, r0 := 0, r1 := 0, b0 := [], b1 := [] }

-- What a load of cell `l` returns: the newest entry for `l` in the thread's own buffer `b`. If there is
-- none, `mem`, the value of the cell in memory. (`reverse` puts the newest entry first.)
def load (b : List (Bool × Nat)) (l : Bool) (mem : Nat) : Nat :=
  match b.reverse.find? (fun e => e.1 == l) with
  | some e => e.2
  | none => mem

-- Write the value `v` to the memory cell `l`.
def write (l : Bool) (v : Nat) (s : TSO) : TSO :=
  match l with
  | false => { s with x := v }
  | true => { s with y := v }

-- `TStep s s'`: one instruction, or one drain, leads from `s` to `s'`.
inductive TStep (s : TSO) : TSO → Prop
  | st0 (h : s.pc0 = 0) : TStep s { s with b0 := s.b0 ++ [(false, 1)], pc0 := 1 }    -- T0: x := 1
  | ld0 (h : s.pc0 = 1) : TStep s { s with r0 := load s.b0 true s.y, pc0 := 2 }      -- T0: r0 := y
  | st1 (h : s.pc1 = 0) : TStep s { s with b1 := s.b1 ++ [(true, 1)], pc1 := 1 }     -- T1: y := 1
  | ld1 (h : s.pc1 = 1) : TStep s { s with r1 := load s.b1 false s.x, pc1 := 2 }     -- T1: r1 := x
  -- the oldest entry `(l, v)` of a buffer goes to memory; the guard says that it is at the head
  | drain0 (l : Bool) (v : Nat) (rest : List (Bool × Nat)) (h : s.b0 = (l, v) :: rest) :
      TStep s { write l v s with b0 := rest }
  | drain1 (l : Bool) (v : Nat) (rest : List (Bool × Nat)) (h : s.b1 = (l, v) :: rest) :
      TStep s { write l v s with b1 := rest }
-- END SPEC

/- SKELETON · tso_allows
  1. On paper: four instructions and two drains. Each load must read its cell in memory before the other
     thread's store arrives there. Order the six steps, and write down all eight fields at the end.
  2. Give that state as the witness. The six equations hold by computation                    R8
     Checkpoint: one goal, `Relation.ReflTransGen TStep tinit { pc0 := 2, pc1 := 2, … }`.
  3. Take the six steps in your order. For each one:
       take the step; its guard holds by computation                                          R9 with R10
       evaluate the new state, so that you can read it                                        R11
     Checkpoint (after the sixth): the two states in the goal are the same, field by field.
  4. Zero steps are left                                                                      R12
-/
-- BEGIN SPEC
theorem tso_allows :
    ∃ s, Relation.ReflTransGen TStep tinit s ∧
      s.pc0 = 2 ∧ s.pc1 = 2 ∧ s.b0 = [] ∧ s.b1 = [] ∧ s.r0 = 0 ∧ s.r1 = 0 :=
-- END SPEC
  by
    refine ⟨{ pc0 := 2, pc1 := 2, x := 1, y := 1, r0 := 0, r1 := 0, b0 := [], b1 := [] },
      ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    -- WHY: both loads run while the two 1s are still in the buffers, so each reads 0 from memory.
    refine .head (.st0 rfl) ?_
    simp [tinit]
    refine .head (.st1 rfl) ?_
    simp
    refine .head (.ld0 rfl) ?_
    simp [load]
    refine .head (.ld1 rfl) ?_
    simp [load]
    refine .head (.drain0 false 1 [] rfl) ?_
    simp [write]
    refine .head (.drain1 true 1 [] rfl) ?_
    simp [write]
    exact .refl

end M212

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. (1) Under SC, a thread that has passed its store has already changed memory. So its program counter
    tells you the value of the cell. (2) Under TSO it does not: the 1 can wait in the buffer while the
    other thread loads. A buffer that is never drained too early is all you need.
H2. (1) The two facts have the form "if this thread has run at least one instruction, then its cell is
    1". Write that as `s.pc0 ≠ 0 → …`: with `s.pc0 = 1 → …` the fact is lost when the load runs. After
    `induction hr` (R1), the tail case is `cases hs` and the same tactic on all four goals (R3, R4).
    (2) Both stores, then both loads, then both drains. At the end `x` and `y` are 1 and both buffers
    are empty (R8). Each step is one `refine .head (…) ?_` (R9, R10).
H3. (1) `have hinv : (s.pc0 ≠ 0 → s.x = 1) ∧ (s.pc1 ≠ 0 → s.y = 1) ∧ (s.pc0 = 2 → s.pc1 = 2 →
    ¬(s.r0 = 0 ∧ s.r1 = 0)) := by`, then R1 with `simp [init]` and `cases hs <;> simp_all`; at the end
    `exact hinv.2.2`.
    (2) `refine ⟨{ pc0 := 2, pc1 := 2, x := 1, y := 1, r0 := 0, r1 := 0, b0 := [], b1 := [] }, ?_, rfl,
    rfl, rfl, rfl, rfl, rfl⟩`, then `.st0 rfl`, `.st1 rfl`, `.ld0 rfl`, `.ld1 rfl`,
    `.drain0 false 1 [] rfl`, `.drain1 true 1 [] rfl`, each inside `refine .head (…) ?_`, and `exact .refl`.
-/
