/- H130 | Fence before every load makes TSO sequentially consistent | 1.5-2 h | computer architecture, memory model, TSO, store buffer, fence, sequential consistency, simulation relation, stuttering, inductive invariant, Relation.ReflTransGen, Function.update, List lookup, convert, mathlib
GOAL
  Two threads share one memory. On TSO (total store order, the memory model of x86) a store does not go to
  memory at once. It enters the thread's own store buffer: a first-in first-out queue of pairs (location,
  value), oldest at the head. A drain step may later move the oldest pair to memory. Until then the thread
  itself sees the store, and the other thread does not. So a TSO machine has results that the machine
  without buffers (SC, sequential consistency: every store writes memory at once) cannot have.
  A `fence` instruction waits until the thread's own buffer is empty.
  Prove that a fence directly before every load is enough to exclude such results:
  `fenced_tso_sc`: take two programs in which the instruction before each load is a fence, any TSO run of
  them, and its last state `s`. If both buffers are empty in `s`, then SC has a run of the same programs from
  the same memory to the same program counters, the same memory and the same registers.
  `prog t` is the program of thread `t` (0 or 1), a list of instructions. `TStep prog` is one step of the TSO
  machine, and `SCStep prog` is one step of the SC machine.
  `Relation.ReflTransGen (TStep prog) a b` says that zero or more TSO steps lead from `a` to `b`.
  Model: one instruction, or one drain, is one atomic step, and the steps of the threads interleave in any
  order. This is a subset of x86-TSO: stores, loads and `mfence` only. There are no locked instructions, no
  speculation, and no branches.
BANNED: bv_decide

GUIDE
  Entries R1–R19: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each hole below has a SKELETON: the order in which those entries are used.
-/
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic.Convert

namespace H130

-- BEGIN SPEC
-- An instruction: `st l v` stores the value `v` at location `l`; `ld r l` loads location `l` into register
-- `r`; `fence` waits until the thread's own buffer is empty.
inductive Op
  | st (l v : Nat)
  | ld (r l : Nat)
  | fence

-- The machine with store buffers. Thread `t` (0 or 1) has the program counter `pc t` (the position of its
-- next instruction), the buffer `buf t` (oldest pair at the head) and the registers `regs t`. The memory
-- `mem` is shared.
structure TSO where
  pc : Fin 2 → Nat
  mem : Nat → Nat
  buf : Fin 2 → List (Nat × Nat)
  regs : Fin 2 → Nat → Nat

-- The machine without buffers.
structure SC where
  pc : Fin 2 → Nat
  mem : Nat → Nat
  regs : Fin 2 → Nat → Nat

-- What a load of location `l` returns: the newest pair for `l` in the thread's own buffer `buf`. If there is
-- none, memory. (`find?` returns the first match, and `reverse` puts the newest pair first.)
def rd (mem : Nat → Nat) (buf : List (Nat × Nat)) (l : Nat) : Nat :=
  match buf.reverse.find? (fun e => e.1 == l) with
  | some e => e.2
  | none => mem l

-- `TStep prog s s'`: one step of thread `t` on the machine with buffers. `prog t` is the program of `t`, and
-- the guard `h` says when the step is allowed.
inductive TStep (prog : Fin 2 → List Op) (s : TSO) : TSO → Prop
  -- a store enters the thread's buffer at the back; memory does not change
  | st (t : Fin 2) (l v : Nat) (h : (prog t)[s.pc t]? = some (.st l v)) :
      TStep prog s { s with
        buf := Function.update s.buf t (s.buf t ++ [(l, v)])
        pc := Function.update s.pc t (s.pc t + 1) }
  -- a load goes through the thread's own buffer
  | ld (t : Fin 2) (r l : Nat) (h : (prog t)[s.pc t]? = some (.ld r l)) :
      TStep prog s { s with
        regs := Function.update s.regs t (Function.update (s.regs t) r (rd s.mem (s.buf t) l))
        pc := Function.update s.pc t (s.pc t + 1) }
  -- a fence runs only when the thread's own buffer is empty
  | fence (t : Fin 2) (h : (prog t)[s.pc t]? = some .fence) (hb : s.buf t = []) :
      TStep prog s { s with pc := Function.update s.pc t (s.pc t + 1) }
  -- the oldest pair goes to memory; no instruction runs
  | drain (t : Fin 2) (l v : Nat) (rest : List (Nat × Nat)) (h : s.buf t = (l, v) :: rest) :
      TStep prog s { s with
        mem := Function.update s.mem l v
        buf := Function.update s.buf t rest }

-- `SCStep prog s s'`: one step on the machine without buffers. Loads and stores use memory directly, and a
-- fence only moves on.
inductive SCStep (prog : Fin 2 → List Op) (s : SC) : SC → Prop
  | st (t : Fin 2) (l v : Nat) (h : (prog t)[s.pc t]? = some (.st l v)) :
      SCStep prog s { s with
        mem := Function.update s.mem l v
        pc := Function.update s.pc t (s.pc t + 1) }
  | ld (t : Fin 2) (r l : Nat) (h : (prog t)[s.pc t]? = some (.ld r l)) :
      SCStep prog s { s with
        regs := Function.update s.regs t (Function.update (s.regs t) r (s.mem l))
        pc := Function.update s.pc t (s.pc t + 1) }
  | fence (t : Fin 2) (h : (prog t)[s.pc t]? = some .fence) :
      SCStep prog s { s with pc := Function.update s.pc t (s.pc t + 1) }

-- The start states: memory `m`, all registers 0, and empty buffers.
def tinit (m : Nat → Nat) : TSO :=
  { pc := fun _ => 0, mem := m, buf := fun _ => [], regs := fun _ _ => 0 }
def init (m : Nat → Nat) : SC := { pc := fun _ => 0, mem := m, regs := fun _ _ => 0 }

-- The instruction directly before every load is a fence. (So a program cannot start with a load.)
def Fenced (p : List Op) : Prop :=
  ∀ i r l, p[i]? = some (.ld r l) → ∃ j, i = j + 1 ∧ p[j]? = some .fence
-- END SPEC

/- SKELETON · Inv   (milestone 1: the inductive invariant; replace `sorry` by a formula)
  What is true in every reachable state, and connects a buffer with the program? For every thread `t`:
    a. the thread has already run at least as many instructions as its buffer has pairs;
    b. where the pairs come from: which instruction of `prog t` put the pair at position `k` of
       `s.buf t` there, and at which position of the program does that instruction stand?
  Role b holds only because the programs are fenced. On paper, run `st 1 5; st 2 6; fence; ld 0 1` on one
  thread, and mark in the program the stores that are in the buffer now. What shape do the marks have?
  Say role b with lookups: `∀ k l v, (s.buf t)[k]? = some (l, v) → …`.
-/
-- MILESTONE (optional: change or delete; fenced_empty, inv_step and sim_step use Inv)
def Inv (prog : Fin 2 → List Op) (s : TSO) : Prop :=
  ∀ t, (s.buf t).length ≤ s.pc t ∧
    ∀ k l v, (s.buf t)[k]? = some (l, v) →
      (prog t)[s.pc t - (s.buf t).length + k]? = some (.st l v)

/- SKELETON · lag   (milestone 2: the SC state that a TSO state stands for)
  Decide what the SC machine has done while some stores of the TSO machine are still in a buffer.
    memory: the two threads must agree on it. Do not write the buffers out into it, as one does for a
            single thread: the other thread's fenced load would then see a store that is not visible yet.
    registers: a load has run on both machines, or on neither.
    pc: follows from the memory. Which instructions has the SC machine NOT run yet?
  Two tests: with empty buffers, `lag s` must be `⟨s.pc, s.mem, s.regs⟩`. And a TSO `st` must leave `lag s`
  as it is, while a `drain` must be one SC `st`.
-/
-- MILESTONE (optional: change or delete; sim_step uses lag)
def lag (s : TSO) : SC :=
  -- WHY: the SC machine runs a store when it is drained, so it lags behind by the stores in the buffer.
  { pc := fun t => s.pc t - (s.buf t).length, mem := s.mem, regs := s.regs }

/- SKELETON · fenced_empty   (milestone 3: used by `inv_step` and `sim_step`, case `ld`)
  A thread that is about to load has an empty buffer.
  1. The instruction before the load is a fence. Take `hf` apart at the load:               R1
       hj : s.pc t = j + 1,  hfence : (prog t)[j]? = some Op.fence
     and take apart what `Inv` says about `t`:                                              R1
  2. The buffer is empty, or it has a newest pair `e`:                                      R2
       empty: that is the goal
       hb : s.buf t = pre.concat e        (the same as `pre ++ [e]`)
  3. Role b for `e`, which is at position `pre.length`. (`simp [hb]` proves the lookup.)    R3
       hlast : some position of `prog t` holds `Op.st e.1 e.2`
  4. Prove that this position is `j`:                                                       R3, R4
  5. Rewrite `hlast` with step 4 and `hfence`. It is now impossible:                        rw … at, R5
       Checkpoint: hlast : some Op.fence = some (Op.st e.fst e.snd)
-/
-- MILESTONE (optional: change or delete)
theorem fenced_empty (prog : Fin 2 → List Op) (s : TSO) (t : Fin 2) (r l : Nat)
    (hf : Fenced (prog t)) (hi : Inv prog s) (h : (prog t)[s.pc t]? = some (.ld r l)) :
    s.buf t = [] := by
  obtain ⟨j, hj, hfence⟩ := hf _ r l h
  obtain ⟨hlen, hwin⟩ := hi t
  rcases List.eq_nil_or_concat (s.buf t) with hb | ⟨pre, e, hb⟩
  · exact hb
  · have hlast := hwin pre.length e.1 e.2 (by simp [hb])
    have hidx : s.pc t - (s.buf t).length + pre.length = j := by
      simp [hb] at hlen ⊢
      omega
    rw [hidx, hfence] at hlast
    cases hlast

/- SKELETON · inv_step   (milestone 4: every TSO step keeps `Inv`)
  1. One goal per rule of `TStep`:                                                          R6
       Checkpoint, case `drain`:
         ⊢ Inv prog { pc := s.pc, mem := Function.update s.mem l v,
                      buf := Function.update s.buf t rest, regs := s.regs }
     In `ld`, get `hb : s.buf t = []` from milestone 3 first. In `fence`, the guard `hb` says it.
  2. In each case, fix a thread `u`. The goal is long and hard to read. Go on:              R7
     is `u` the thread `t` that took the step?                                              R8
       no:  nothing changed for `u`, so `hi u` is the goal after simplification:            R11 → R12
       yes: replace `t` by `u`:                                                             R9
  3. `ld` and `fence`, thread `u`: the buffer is empty, so there is nothing to prove:       R3
  4. `st` and `drain`, thread `u`: take `hi u` apart, then evaluate the goal:               R1, R10
     (in `drain`, first put the guard `h` into the two facts)                               rw … at
     Role a:                                                                                R4
     Role b: fix `k` and the pair. How do the old positions relate to the new ones?
       st:    `k` is an old position, or it is the new last one:                            R13
       drain: position `k` in `rest` was position `k + 1` in the old buffer. Use role b
              there, then finish:                                                           R12, R13
-/
-- MILESTONE (optional: change or delete)
theorem inv_step (prog : Fin 2 → List Op) (s s' : TSO) (hf : ∀ t, Fenced (prog t))
    (hi : Inv prog s) (hs : TStep prog s s') : Inv prog s' := by
  cases hs with
  | st t l v h =>
    intro u
    by_cases hu : u = t
    · subst hu
      obtain ⟨hlen, hwin⟩ := hi u
      simp
      refine ⟨by omega, ?_⟩
      intro k l' v' hk
      grind
    · simpa [hu] using hi u
  | ld t r l h =>
    have hb := fenced_empty prog s t r l (hf t) hi h
    intro u
    by_cases hu : u = t
    · subst hu
      simp [hb]
    · simpa [hu] using hi u
  | fence t h hb =>
    intro u
    by_cases hu : u = t
    · subst hu
      simp [hb]
    · simpa [hu] using hi u
  | drain t l v rest h =>
    intro u
    by_cases hu : u = t
    · subst hu
      obtain ⟨hlen, hwin⟩ := hi u
      rw [h] at hlen hwin
      simp at hlen ⊢
      refine ⟨by omega, ?_⟩
      intro k l' v' hk
      have hk' := hwin (k + 1) l' v' (by simpa using hk)
      grind
    · simpa [hu] using hi u

/- SKELETON · sim_step   (milestone 5: one TSO step is zero or one SC steps between the `lag` states)
  1. One goal per rule of `TStep`:                                                          R6
  2. In `ld`, `fence` and `drain`, prove that the SC machine is at the right instruction, for example
       h' : (prog t)[(lag s).pc t]? = some (.ld r l)
     `ld`, `fence`: the buffer of `t` is empty (milestone 3, or the guard), and `h` says it:       R12
     `drain`: role b of `Inv` for the oldest pair, which is at position 0:                         R1, R3
  3. Give the SC run, and leave the equation between the two end states as the goal:        R14
       st:                zero steps                                                        R15
       ld, fence, drain:  one step, with `h'`                                               R16
       Checkpoint, case `fence`:
         ⊢ lag { pc := Function.update s.pc t (s.pc t + 1), mem := s.mem, buf := s.buf,
                 regs := s.regs }
           = { pc := Function.update (lag s).pc t ((lag s).pc t + 1), mem := (lag s).mem,
               regs := (lag s).regs }
  4. Unfold `lag`, and compare field by field:                                              R17
       Only the equation for `pc` is left. In `ld` there is a second one, for `regs`: a load
       through an empty buffer reads memory:                                                R3 with `rd`
  5. The equation for `pc` is between functions. Take a thread `u`, and split as before:    R18 → R8
       u = t:  evaluate, with what you know about `s.buf t`:                                R9 → R10
               `drain` leaves arithmetic, and it needs role a:                              R4
       u ≠ t:  nothing changed:                                                             R11
-/
-- MILESTONE (optional: change or delete)
theorem sim_step (prog : Fin 2 → List Op) (s s' : TSO) (hf : ∀ t, Fenced (prog t))
    (hi : Inv prog s) (hs : TStep prog s s') :
    Relation.ReflTransGen (SCStep prog) (lag s) (lag s') := by
  cases hs with
  | st t l v h =>
    convert Relation.ReflTransGen.refl using 1
    simp only [lag, SC.mk.injEq, and_true]
    funext u
    by_cases hu : u = t
    · subst hu
      simp
    · simp [hu]
  | ld t r l h =>
    have hb := fenced_empty prog s t r l (hf t) hi h
    have h' : (prog t)[(lag s).pc t]? = some (.ld r l) := by simpa [lag, hb] using h
    convert Relation.ReflTransGen.single (SCStep.ld t r l h') using 1
    simp only [lag, SC.mk.injEq, true_and]
    constructor
    · funext u
      by_cases hu : u = t
      · subst hu
        simp [hb]
      · simp [hu]
    · simp [rd, hb]
  | fence t h hb =>
    have h' : (prog t)[(lag s).pc t]? = some .fence := by simpa [lag, hb] using h
    convert Relation.ReflTransGen.single (SCStep.fence t h') using 1
    simp only [lag, SC.mk.injEq, and_true]
    funext u
    by_cases hu : u = t
    · subst hu
      simp [hb]
    · simp [hu]
  | drain t l v rest h =>
    obtain ⟨hlen, hwin⟩ := hi t
    have h' : (prog t)[(lag s).pc t]? = some (.st l v) := hwin 0 l v (by simp [h])
    convert Relation.ReflTransGen.single (SCStep.st t l v h') using 1
    simp only [lag, SC.mk.injEq, and_true]
    funext u
    by_cases hu : u = t
    · subst hu
      simp [h] at hlen ⊢
      omega
    · simp [hu]

/- SKELETON · fenced_tso_sc
  Prove milestones 3, 4 and 5 first.
  1. Prove a fact about every reachable state, with buffers that need not be empty:         have
       key : Inv prog s ∧ Relation.ReflTransGen (SCStep prog) (init m) (lag s)
     Both parts together, because milestone 5 needs `Inv` of the state before the step.
  2. Inside `key`, forget `hdone` first: it is about the last state only. Then induct:      R19
       refl: `Inv` holds at the start: fix a thread, then simplify with `tinit`:            R7, R3
             zero SC steps:                                                                 R15
       tail: Checkpoint, after taking `ih` apart:
               hi : Inv prog b✝
               hr : Relation.ReflTransGen (SCStep prog) (init m) (lag b✝)
             `Inv` is milestone 4. For the run, put milestone 5 behind `hr`:                R16
  3. All buffers are empty in `s`, so `lag s` is the state in the goal:                     R12
-/
-- BEGIN SPEC
theorem fenced_tso_sc (prog : Fin 2 → List Op) (m : Nat → Nat) (s : TSO)
    (hf : ∀ t, Fenced (prog t))
    (hrun : Relation.ReflTransGen (TStep prog) (tinit m) s)
    (hdone : ∀ t, s.buf t = []) :
    Relation.ReflTransGen (SCStep prog) (init m) { pc := s.pc, mem := s.mem, regs := s.regs } :=
-- END SPEC
  by
    have key : Inv prog s ∧ Relation.ReflTransGen (SCStep prog) (init m) (lag s) := by
      -- WHY: `hdone` is about the last state only; if it stays, the induction asks for it in `ih`.
      clear hdone
      induction hrun with
      | refl =>
        refine ⟨?_, .refl⟩
        intro t
        simp [tinit]
      | tail _ hs ih =>
        obtain ⟨hi, hr⟩ := ih
        exact ⟨inv_step prog _ _ hf hi hs, hr.trans (sim_step prog _ _ hf hi hs)⟩
    simpa [lag, hdone] using key.2

end H130

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Let the SC machine run late. It executes a store at the moment when the TSO machine drains it, and not
    when the TSO machine issues it. Then both machines always have the same memory. How far behind is thread
    `t` of the SC machine? And why is it not behind at all when `t` loads?
H2. The SC machine is behind by exactly the stores in the buffer, so its pc is `s.pc t` minus the length of
    `s.buf t`. For this to be right, the pairs in the buffer must be the last instructions that `t` has run,
    all of them stores, in program order, with nothing in between. That is `Inv`. Loads and fences run only
    with an empty buffer, so they cannot get between two buffered stores. For a load this is `fenced_empty`.
    A `st` is zero SC steps (R15), and the three others are one SC step each (R16). `convert … using 1` (R14)
    saves you from writing the end states.
H3. `Inv`:  `∀ t, (s.buf t).length ≤ s.pc t ∧ ∀ k l v, (s.buf t)[k]? = some (l, v) →`
            `(prog t)[s.pc t - (s.buf t).length + k]? = some (.st l v)`
    `lag`:  `{ pc := fun t => s.pc t - (s.buf t).length, mem := s.mem, regs := s.regs }`
    `inv_step`, drain, `u = t`: `rw [h] at hlen hwin; simp at hlen ⊢; refine ⟨by omega, ?_⟩`, then
      `intro k l' v' hk`, `have hk' := hwin (k + 1) l' v' (by simpa using hk)`, `grind`.
    `sim_step`, drain: `have h' : (prog t)[(lag s).pc t]? = some (.st l v) := hwin 0 l v (by simp [h])`,
      `convert Relation.ReflTransGen.single (SCStep.st t l v h') using 1`,
      `simp only [lag, SC.mk.injEq, and_true]`, `funext u`, `by_cases hu : u = t`.
    `fenced_tso_sc`, tail: `exact ⟨inv_step prog _ _ hf hi hs, hr.trans (sim_step prog _ _ hf hi hs)⟩`.
-/
