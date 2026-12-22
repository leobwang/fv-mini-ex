/- M214 | Store-to-load forwarding is invisible to one thread | 20 min | computer architecture, memory model, TSO, store buffer, store-to-load forwarding, simulation, refinement, abstraction function, List.foldl, List.find?, induction generalizing, Relation.ReflTransGen, Function.update, mathlib [R35]
GOAL
  A processor does not wait until a store has reached memory. The store enters a store buffer: a
  first-in first-out queue of pairs (location, value), oldest at the head. A drain step may later move the
  oldest entry to memory. So memory can be out of date, and a load must look in the buffer first: it
  returns the value of the NEWEST entry for its location, and reads memory only if there is none. This is
  store-to-load forwarding. Prove that a single thread cannot notice any of it:
  (1) `forward_sound`: a load returns what memory would hold if the whole buffer were written out first,
      oldest entry first;
  (2) `tso1_is_sc`: take any run of the machine with the buffer (TSO, total store order). The machine
      without one (SC, sequential consistency: stores write memory at once) has a run of the same program
      to the state `view s`: the same program counter, the same registers, and the memory with the buffer
      written out.
  `Relation.ReflTransGen (TStep prog) a b` says that zero or more steps lead from `a` to `b`.
  `prog[i]?` is the element of the list `prog` at position `i`, counted from 0: `some op`, or `none` past the
  end. So `prog[s.pc]? = some (.st l v)` says: the next instruction is `st l v`.
  Model: one thread, whose program is a list of stores and loads. One instruction, or one drain, is one
  atomic step. This is a subset of x86-TSO: no fences, no locked instructions, no speculation.
BANNED: bv_decide

GUIDE
  Entries R1–R20: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Relation

namespace M214

-- BEGIN SPEC
-- An instruction: `st l v` stores the value `v` at location `l`; `ld r l` loads location `l` into register `r`.
inductive Op
  | st (l v : Nat)
  | ld (r l : Nat)

-- The machine with a store buffer. `pc` (program counter) is the position of the next instruction, `mem`
-- the memory, `buf` the buffer of (location, value) pairs with the oldest at the head, `regs` the registers.
structure TSO where
  pc : Nat
  mem : Nat → Nat
  buf : List (Nat × Nat)
  regs : Nat → Nat

-- The machine without a buffer.
structure SC where
  pc : Nat
  mem : Nat → Nat
  regs : Nat → Nat

-- What a load of location `l` returns: the newest entry for `l` in `buf`. If there is none, memory.
-- (`find?` returns the first match, and `reverse` puts the newest entry first.)
def rd (mem : Nat → Nat) (buf : List (Nat × Nat)) (l : Nat) : Nat :=
  match buf.reverse.find? (fun e => e.1 == l) with
  | some e => e.2
  | none => mem l

-- The memory after all entries of `buf` are written out, the oldest first.
def applyBuf (mem : Nat → Nat) (buf : List (Nat × Nat)) : Nat → Nat :=
  buf.foldl (fun m e => Function.update m e.1 e.2) mem

-- `TStep prog s s'`: one step of the machine with the buffer. The guard `h` says when it is allowed.
inductive TStep (prog : List Op) (s : TSO) : TSO → Prop
  -- a store enters the buffer at the back; memory does not change
  | st (l v : Nat) (h : prog[s.pc]? = some (.st l v)) :
      TStep prog s { s with buf := s.buf ++ [(l, v)], pc := s.pc + 1 }
  -- a load goes through the buffer
  | ld (r l : Nat) (h : prog[s.pc]? = some (.ld r l)) :
      TStep prog s { s with regs := Function.update s.regs r (rd s.mem s.buf l), pc := s.pc + 1 }
  -- the oldest entry goes to memory; no instruction runs
  | drain (l v : Nat) (rest : List (Nat × Nat)) (h : s.buf = (l, v) :: rest) :
      TStep prog s { s with mem := Function.update s.mem l v, buf := rest }

-- `SCStep prog s s'`: one step of the machine without a buffer. Loads and stores use memory directly.
inductive SCStep (prog : List Op) (s : SC) : SC → Prop
  | st (l v : Nat) (h : prog[s.pc]? = some (.st l v)) :
      SCStep prog s { s with mem := Function.update s.mem l v, pc := s.pc + 1 }
  | ld (r l : Nat) (h : prog[s.pc]? = some (.ld r l)) :
      SCStep prog s { s with regs := Function.update s.regs r (s.mem l), pc := s.pc + 1 }

-- The start states: memory `m`, all registers 0, and an empty buffer.
def tinit (m : Nat → Nat) : TSO := { pc := 0, mem := m, buf := [], regs := fun _ => 0 }
def init (m : Nat → Nat) : SC := { pc := 0, mem := m, regs := fun _ => 0 }

-- The abstraction function: the SC state that a TSO state stands for.
def view (s : TSO) : SC := { pc := s.pc, mem := applyBuf s.mem s.buf, regs := s.regs }
-- END SPEC

/- SKELETON · forward_sound
  1. Induct on the buffer. `mem` must be allowed to change, because writing out the oldest entry
     changes it. The empty buffer holds by computation                                       R1, R8
  2. Now the buffer is `e :: rest`, with `e` the oldest entry. Say on the right side that `e` is
     written out first, then `rest`                                                          R2
     Then use `ih` from right to left, so that both sides are loads                          R3
     Checkpoint:
       ⊢ rd mem (e :: rest) l = rd (Function.update mem e.fst e.snd) rest l
     (Draining the oldest entry does not change what a load returns.)
  3. Unfold both loads. On the left, split the search: first `rest`, newest entry first, then `e`
                                                                                R4 → R5 → R6
     Checkpoint, with F = List.find? (fun e => e.fst == l) rest.reverse:
       ⊢ (match F.or (List.find? (fun e => e.fst == l) [e]) with | some e => e.snd | none => mem l)
           = match F with | some e => e.snd | none => Function.update mem e.fst e.snd l
     (Lean prints F in full, and each `match` on several lines.)
  4. Case split on F                                                                         R7
       some x:  both sides return the entry `x`                                              R8
       none:    `rest` has no entry for `l`. Is `e` an entry for `l`?                        R9
                Close both cases                                                             R10, R11
-/
-- BEGIN SPEC
theorem forward_sound (mem : Nat → Nat) (buf : List (Nat × Nat)) (l : Nat) :
    rd mem buf l = applyBuf mem buf l :=
-- END SPEC
  by
    induction buf generalizing mem with
    | nil => rfl
    | cons e rest ih =>
      change rd mem (e :: rest) l = applyBuf (Function.update mem e.1 e.2) rest l
      rw [← ih]
      unfold rd
      rw [List.reverse_cons, List.find?_append]
      cases rest.reverse.find? (fun e => e.1 == l) with
      | some x => rfl
      | none =>
        by_cases hl : e.1 = l
        · simp [hl]
        · simp [hl, Ne.symm hl]

/- SKELETON · tso1_is_sc
  1. Induct over the run. Zero steps: `view (tinit m)` is `init m` by computation            R12, R13
  2. One more step: one goal per rule of `TStep`                                             R14
     `b✝` is the state before the step; `ih` is an SC run to `view b✝`.
  3. st: make one more SC step after `ih`, and evaluate the two states                       R15 → R16
     Split `foldl` over `++`, and evaluate it on the one entry that is left                  R17 → R18
     Checkpoint: the memory after the step is
       Function.update (List.foldl (…) b✝.mem b✝.buf) (l, v).fst (l, v).snd
     and that is the SC rule for a store                                                     R19
  4. ld: again one more SC step after `ih`                                                   R15 → R16
     The new register holds `rd b✝.mem b✝.buf l`. The SC rule wants `applyBuf b✝.mem b✝.buf l`:
                                                                         rw [forward_sound], R19
  5. drain: SC does nothing here. Evaluate `view` in `ih` and in the goal, and use the guard `h`
     in `ih`                                                                                 R16 → R20
     Checkpoint: `ih` and the goal are the same run, except that the memory is
       ih:    applyBuf b✝.mem ((l, v) :: rest)
       goal:  applyBuf (Function.update b✝.mem l v) rest
     These are equal by computation, so `ih` closes the goal.
-/
-- BEGIN SPEC
theorem tso1_is_sc (prog : List Op) (m : Nat → Nat) (s : TSO)
    (hrun : Relation.ReflTransGen (TStep prog) (tinit m) s) :
    Relation.ReflTransGen (SCStep prog) (init m) (view s) :=
-- END SPEC
  by
    induction hrun with
    | refl => exact .refl
    | tail _ hs ih =>
      cases hs with
      | st l v h =>
        refine ih.tail ?_
        dsimp only [view, applyBuf]
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
        exact .st l v h
      | ld r l h =>
        refine ih.tail ?_
        dsimp only [view]
        rw [forward_sound]
        exact .ld r l h
      | drain l v rest h =>
        -- WHY: SC does not move, so there is no `ih.tail` here: the goal is `ih` itself.
        dsimp only [view] at ih ⊢
        rw [h] at ih
        exact ih

end M214

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. (1) Take the oldest entry `e` out of the buffer and put it into memory. Why does no load notice? If a
    newer entry for `l` exists, neither `e` nor memory matters. If not, the load finds the value of `e`
    either way. (2) Which SC steps match a store, a load, a drain? One, one, and none.
H2. (1) `induction buf generalizing mem` (R1); in `cons`, `change` the right side (R2) and `rw [← ih]`
    (R3). After R4–R6, `cases` on the search in `rest` (R7), and in `none` split on `e.1 = l` (R9).
    (2) `induction hrun`, then `cases hs` (R12, R14). `st` and `ld` start with `refine ih.tail ?_` (R15).
    `ld` is where (1) is needed. `drain` is `ih` itself, after `rw [h] at ih` (R20).
H3. (1) `change rd mem (e :: rest) l = applyBuf (Function.update mem e.1 e.2) rest l`; later
    `cases rest.reverse.find? (fun e => e.1 == l) with | some x => rfl | none => …`, and there
    `by_cases hl : e.1 = l`, closed by `simp [hl]` and `simp [hl, Ne.symm hl]`.
    (2) st: `dsimp only [view, applyBuf]`, `rw [List.foldl_append, List.foldl_cons, List.foldl_nil]`,
    `exact .st l v h`. ld: `dsimp only [view]`, `rw [forward_sound]`, `exact .ld r l h`.
    drain: `dsimp only [view] at ih ⊢`, `rw [h] at ih`, `exact ih`.
-/
