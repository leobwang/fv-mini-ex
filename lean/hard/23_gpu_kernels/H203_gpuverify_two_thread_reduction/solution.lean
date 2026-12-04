/- H203 | Race freedom in a barrier interval implies schedule independence | 45-75 min | GPUVerify race freedom, barrier interval, data race, shared memory, structure with a proof field, Function.update, Function.update_comm, inductive relation, induction generalizing, list induction, counterexample, mathlib
GOAL
  Shared memory is `m : ℕ → ℤ` (address ↦ value). An instruction `x : Op` writes one address `x.wr`
  with the value `x.f m`, and the field `x.dep` says that value depends only on the addresses in the
  read set `x.rd : Finset ℕ`. `x.run m` executes it (`Function.update m x.wr (x.f m)`: `m` with
  address `x.wr` set to that value); `runP p m` runs a thread's instructions `p : List Op` in program
  order. Between two `__syncthreads()` the scheduler may run two threads' instructions in any
  interleaving `z` (`Interleave p q z`: z merges p and q, each in its own order). `RaceFree p q`:
  for every instruction x of p and y of q, x and y do not write the same address (`x.wr ≠ y.wr`),
  and neither writes an address the other reads (`x.wr ∉ y.rd`, `y.wr ∉ x.rd`). Prove the
  race-free ⇒ schedule-independent lemma behind GPUVerify's two-thread reduction (the reduction
  itself, checking one arbitrary pair of threads for n threads, is not modeled): if `RaceFree p q`,
  every interleaving gives the memory of running p, then q (`runP z m = runP q (runP p m)`). Then
  show the hypothesis is needed: two stores `store a c`, `store a d` of different constants to one
  address `a` race, and their two interleavings leave different values at `a`.

GUIDE
  Entries R1–R15: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace H203

-- BEGIN SPEC
-- `sdata[wr] = f(sdata[r1], …, sdata[rk])` with {r1, …, rk} = rd: one shared-memory instruction.
-- Example: in the CUDA samples' tree reduction, `if (tid < s) sdata[tid] += sdata[tid + s]` is,
-- for an active thread, wr = tid and rd = {tid, tid + s}.
-- `dep`: two memories that agree on the read set give the same value.
structure Op where
  wr : ℕ
  rd : Finset ℕ
  f : (ℕ → ℤ) → ℤ
  dep : ∀ m m' : ℕ → ℤ, (∀ a ∈ rd, m a = m' a) → f m = f m'

-- Executing `sdata[wr] = f(…)`: the value is computed from the old memory, then stored at `wr`.
def Op.run (x : Op) (m : ℕ → ℤ) : ℕ → ℤ :=
  Function.update m x.wr (x.f m)

-- One thread's instructions between two `__syncthreads()`, executed in program order.
def runP : List Op → (ℕ → ℤ) → (ℕ → ℤ)
  | [], m => m
  | x :: p, m => runP p (x.run m)

-- The scheduler inside one barrier interval: `z` interleaves thread 0's `p` and thread 1's `q`,
-- each kept in program order (`left`: thread 0 issues next, `right`: thread 1 issues next).
inductive Interleave : List Op → List Op → List Op → Prop
  | nil : Interleave [] [] []
  | left {x : Op} {p q z : List Op} : Interleave p q z → Interleave (x :: p) q (x :: z)
  | right {y : Op} {p q z : List Op} : Interleave p q z → Interleave p (y :: q) (y :: z)

-- GPUVerify's race check for the pair: no write-write race (`x.wr ≠ y.wr`) and no read-write race
-- in either direction (neither thread writes an address the other reads).
def RaceFree (p q : List Op) : Prop :=
  ∀ x ∈ p, ∀ y ∈ q, x.wr ≠ y.wr ∧ x.wr ∉ y.rd ∧ y.wr ∉ x.rd

-- `sdata[a] = c;`: a store of a constant, reading nothing.
def store (a : ℕ) (c : ℤ) : Op :=
  ⟨a, ∅, fun _ => c, fun _ _ _ => rfl⟩
-- END SPEC

/- SKELETON · f_run_of_not_mem   (milestone 1)
  1. Use y's proof field `dep`: the goal becomes "x.run m and m agree on y.rd"   R5
  2. Take an address `a` and `ha : a ∈ y.rd`                                    R6
  3. Unfold `Op.run`, then read the update at `a`: since `a ≠ x.wr` it is
     `m a`, and the rewrite closes the main goal; the side goal `a ≠ x.wr`
     is left                                                                   R1, R2
  4. If `a` were `x.wr`, then `x.wr ∈ y.rd`, against `h`                       R7, R8
-/
-- MILESTONE (optional: change or delete)
-- A write outside y's read set does not change the value y computes.
theorem f_run_of_not_mem (x y : Op) (h : x.wr ∉ y.rd) (m : ℕ → ℤ) : y.f (x.run m) = y.f m := by
  apply y.dep
  intro a ha
  unfold Op.run
  rw [Function.update_of_ne]
  rintro rfl
  exact h ha

/- SKELETON · op_comm   (milestone 2; uses milestone 1)
  1. Milestone 1 twice: e1 for y after x (needs h2), e2 for x after y (needs h3)   have
  2. Unfold `Op.run` in e1, e2 and the goal: four `Function.update`s            R1
  3. rw with e1 and e2: each update now stores the value computed from `m`
  4. Swap the two updates at the different addresses x.wr ≠ y.wr; the
     rewrite closes the goal                                                    R4
-/
-- MILESTONE (optional: change or delete)
-- Two race-free instructions commute.
theorem op_comm (x y : Op) (h1 : x.wr ≠ y.wr) (h2 : x.wr ∉ y.rd) (h3 : y.wr ∉ x.rd)
    (m : ℕ → ℤ) : y.run (x.run m) = x.run (y.run m) := by
  have e1 := f_run_of_not_mem x y h2 m
  have e2 := f_run_of_not_mem y x h3 m
  -- WHY: unfold everywhere at once; unfolding only the goal would leave e1, e2 about `x.run m`.
  unfold Op.run at e1 e2 ⊢
  rw [e1, e2, Function.update_comm h1]

/- SKELETON · op_past   (milestone 3; uses milestone 2)
  1. Induction on p, generalizing m: the cons step runs p's tail from a
     different memory                                                          R11
  2. nil: `runP [] …` is its argument on both sides (rfl)
  3. cons x p: take x's three side conditions out of h (x is the head)          R12
  4. Run one step of `runP` on both sides                                       R10
  5. rw ← milestone 2 to move y past x (`y.run (x.run _)`: x runs first,
     then y), then rw ih (its premise is h restricted to the tail); the
     rewrite closes the goal                                                   R13
-/
-- MILESTONE (optional: change or delete)
-- One instruction y that races with nothing in p can be moved past all of p.
theorem op_past (p : List Op) (y : Op) (h : ∀ x ∈ p, x.wr ≠ y.wr ∧ x.wr ∉ y.rd ∧ y.wr ∉ x.rd)
    (m : ℕ → ℤ) : runP p (y.run m) = y.run (runP p m) := by
  induction p generalizing m with
  | nil => rfl
  | cons x p ih =>
    obtain ⟨h1, h2, h3⟩ := h x List.mem_cons_self
    simp only [runP]
    rw [← op_comm x y h1 h2 h3, ih (fun x' hx' => h x' (List.mem_cons_of_mem _ hx'))]

/- SKELETON · schedule_independent
  Prove milestones 1–3 first.
  1. Induction on the interleaving `hi`, generalizing m: one goal per
     constructor. `h` mentions p and q, so it comes along by itself: in each
     case `h` is about the bigger lists and `ih` takes the smaller RaceFree    R14
  2. nil: both sides are `m` (rfl)
  3. left (thread 0's x issues first): run one step of `runP` on both sides
     (optional here: `exact` also sees through the unrun form); then it is
     ih at `x.run m`, with h restricted to p's tail                            R10, R13
  4. right (thread 1's y issues first): run one step on both sides; rw ih
     (h restricted to q's tail), then rw milestone 3 to move y past all of
     p, with y's conditions read off h at the head of y :: q; the rewrite
     closes the goal                                                           R10, R13, R12
-/
-- BEGIN SPEC
-- Race freedom in a barrier interval: every schedule of the two threads equals "thread 0, then 1".
theorem schedule_independent (p q z : List Op) (h : RaceFree p q) (hi : Interleave p q z)
    (m : ℕ → ℤ) : runP z m = runP q (runP p m) :=
-- END SPEC
  by
    -- WHY: `induction` reverts `h` itself (it mentions p and q), so `ih` asks for the tails' RaceFree.
    induction hi generalizing m with
    | nil => rfl
    | @left x p q z hi ih =>
      simp only [runP]
      exact ih (fun x' hx' y hy => h x' (List.mem_cons_of_mem _ hx') y hy) (x.run m)
    | @right y p q z hi ih =>
      simp only [runP]
      rw [ih (fun x hx y' hy' => h x hx y' (List.mem_cons_of_mem _ hy')),
        op_past p y (fun x hx => h x hx y List.mem_cons_self)]

/- SKELETON · write_write_race
  1. Split the `∧` and give the two schedules: c's store first, d's store
     first, with an Interleave derivation for each                            R15
  2. Not race-free: `simp` with RaceFree and store (automatic)
  3. Different results: `simp` with runP, Op.run and store evaluates both
     memories at `a`, leaving `¬d = c`                                         R10, R3
  4. Flip `hcd : c ≠ d`                                                         R9
-/
-- BEGIN SPEC
-- A write-write race: two stores of different constants to `a` are not schedule independent.
theorem write_write_race (a : ℕ) (c d : ℤ) (hcd : c ≠ d) (m : ℕ → ℤ) :
    ¬ RaceFree [store a c] [store a d] ∧
      ∃ z z', Interleave [store a c] [store a d] z ∧ Interleave [store a c] [store a d] z' ∧
        runP z m a ≠ runP z' m a :=
-- END SPEC
  by
    refine ⟨?_, [store a c, store a d], [store a d, store a c], .left (.right .nil),
      .right (.left .nil), ?_⟩
    · simp [RaceFree, store]
    · simp [runP, Op.run, store]
      exact hcd.symm

end H203

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Two race-free instructions commute (op_comm): the second one's value does not see the first one's
    write (milestone 1), and two updates at different addresses commute. Then move one instruction of
    thread 1 past all of thread 0 (op_past, induction on p), and finish by induction on `hi`: a `left`
    step is already in sequential order, a `right` step needs op_past.
H2. Milestone 1: `apply y.dep` (R5), `intro a ha`, `unfold Op.run`, `rw [Function.update_of_ne]` (R2),
    and the side goal with `rintro rfl` (R7). op_comm: two `have`s from milestone 1,
    `unfold Op.run at e1 e2 ⊢` (R1), then `Function.update_comm` (R4). op_past:
    `induction p generalizing m` (R11) and `simp only [runP]` (R10). The theorem:
    `induction hi generalizing m` (R14). write_write_race: `refine ⟨?_, [..], [..], ?_, ?_, ?_⟩` with
    `.left (.right .nil)` (R15).
H3. op_comm: `unfold Op.run at e1 e2 ⊢; rw [e1, e2, Function.update_comm h1]`.
    op_past cons: `obtain ⟨h1, h2, h3⟩ := h x List.mem_cons_self; simp only [runP]`, then
    `rw [← op_comm x y h1 h2 h3, ih (fun x' hx' => h x' (List.mem_cons_of_mem _ hx'))]`.
    schedule_independent: `induction hi generalizing m with | nil => rfl | @left x p q z hi ih => ?_
    | @right y p q z hi ih => ?_`; left: `simp only [runP]; exact ih (fun x' hx' y hy => h x'
    (List.mem_cons_of_mem _ hx') y hy) (x.run m)`; right: `simp only [runP]`, then
    `rw [ih (fun x hx y' hy' => h x hx y' (List.mem_cons_of_mem _ hy')),
    op_past p y (fun x hx => h x hx y List.mem_cons_self)]`.
    write_write_race: `refine ⟨?_, [store a c, store a d], [store a d, store a c], .left (.right .nil),
    .right (.left .nil), ?_⟩`, then `simp [RaceFree, store]` and
    `simp [runP, Op.run, store]; exact hcd.symm`.
-/
