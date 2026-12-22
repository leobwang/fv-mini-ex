/- M361 | Disjoint page tables isolate processes | 10-15 min | operating systems, process isolation, page table, Function.update, update_of_ne, list induction, generalizing, existential witness, mathlib
GOAL
  Physical memory `phys : ℕ → ℤ` is split into numbered blocks called frames; `phys p` is the content of
  frame `p`, here one integer. A process names memory by page numbers `v : Fin 4`, that is 0, 1, 2 or 3,
  and its page table `pt : Fin 4 → ℕ` sends each page to the frame that holds it. Process B runs a
  program, a list of `store` and `copy` instructions, through its table `ptB`. The view of a process is
  what it reads in its four pages. Prove that if the tables of A and B have no frame in common, then no
  program of B changes the view of A. Prove also that one shared frame is enough to break this, whatever
  the memory holds.
  Model: each instruction is atomic, and only B runs. Left out: unmapped pages and faults (both tables are
  total), permission bits, the offset inside a page, branches, changes to the tables, caches.
  Isolation here means that B cannot change what A reads. What B can read is not covered.

GUIDE
  Entries R1–R10: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each hole below has a SKELETON: the order in which those entries are used.
  To start on a theorem that ends in `:=`, replace its `sorry` by `by` and an indented tactic block.
-/
import Mathlib.Data.Int.Notation
import Mathlib.Data.Nat.Notation
import Mathlib.Logic.Function.Basic

namespace M361

-- BEGIN SPEC
/-- An instruction: write the value `x` to page `v`, or copy the content of page `src` to page `dst`. -/
inductive Instr
  | store (v : Fin 4) (x : ℤ)
  | copy (dst src : Fin 4)

/-- The memory after one instruction. Every page number goes through the page table `pt`. -/
def exec (pt : Fin 4 → ℕ) (phys : ℕ → ℤ) : Instr → ℕ → ℤ
  | .store v x => Function.update phys (pt v) x
  | .copy dst src => Function.update phys (pt dst) (phys (pt src))

/-- The memory after a whole program, first instruction first. -/
def run (pt : Fin 4 → ℕ) : List Instr → (ℕ → ℤ) → ℕ → ℤ
  | [], phys => phys
  | i :: prog, phys => run pt prog (exec pt phys i)

/-- What the process with page table `pt` reads in each of its pages. -/
def view (pt : Fin 4 → ℕ) (phys : ℕ → ℤ) : Fin 4 → ℤ := fun v => phys (pt v)
-- END SPEC

/- SKELETON · exec_other_frame   (milestone: one instruction leaves a foreign frame `p` alone)
  1. Which instruction is it? One goal for each:                                    R1
  2. In each goal, unfold `exec`:                                                   R2
     Checkpoint (store): `Function.update phys (pt v) x p = phys p`
  3. The read is at `p`, the write at a page of `pt`. `h` says they differ:         R3
-/
-- MILESTONE (optional: change or delete)
theorem exec_other_frame (pt : Fin 4 → ℕ) (phys : ℕ → ℤ) (i : Instr) (p : ℕ) (h : ∀ w, p ≠ pt w) :
    exec pt phys i p = phys p := by
  cases i with
  | store v x =>
    simp only [exec]
    rw [Function.update_of_ne (h v)]
  | copy dst src =>
    simp only [exec]
    rw [Function.update_of_ne (h dst)]

/- SKELETON · view_run_of_disjoint
  1. Equal views → equal at every page `v`; unfold `view`:                          R4, R2
     Checkpoint: `run ptB prog phys (ptA v) = phys (ptA v)`
  2. Induction on the program. First decide what must be allowed to vary: the rest of the program does
     not start from `phys`. Name the hypothesis `ih`:                               R5 or R6
  3. Empty program: both sides are the same by definition:                          rfl
  4. Program `i :: prog`: unfold one step of `run`:                                 R2
     Checkpoint: `run ptB prog (exec ptB phys i) (ptA v) = phys (ptA v)`
  5. Use `ih` for the rest of the program:                                          R7
     Checkpoint: `exec ptB phys i (ptA v) = phys (ptA v)`
  6. That is the milestone, at the frame `ptA v`.
-/
-- BEGIN SPEC
theorem view_run_of_disjoint (ptA ptB : Fin 4 → ℕ) (h : ∀ v w, ptA v ≠ ptB w) (prog : List Instr)
    (phys : ℕ → ℤ) : view ptA (run ptB prog phys) = view ptA phys :=
-- END SPEC
  by
    funext v
    simp only [view]
    -- WHY: without `generalizing phys`, `ih` speaks about `phys` only, and the goal about `exec ptB phys i`.
    induction prog generalizing phys with
    | nil => rfl
    | cons i prog ih =>
      simp only [run]
      rw [ih]
      exact exec_other_frame ptB phys i (ptA v) (h v)

/- SKELETON · exists_run_changes_view
  1. Choose a program of B. It may mention `w` and `phys`, and it must work for every `phys`:  R8
  2. Unfold everything; the goal is then about one frame, named once by `ptA v`
     and once by `ptB w`. Make the names agree:                                     R2, rw [h]
  3. Read the frame that B has just written:                                        R9
     Checkpoint: `… ≠ phys (ptB w)`, where `…` is the value that your program wrote.
  4. Your choice in step 1 decides whether this is true. Close it:                  R10
-/
-- BEGIN SPEC
theorem exists_run_changes_view (ptA ptB : Fin 4 → ℕ) (v w : Fin 4) (h : ptA v = ptB w)
    (phys : ℕ → ℤ) : ∃ prog, view ptA (run ptB prog phys) v ≠ view ptA phys v :=
-- END SPEC
  by
    refine ⟨[.store w (phys (ptB w) + 1)], ?_⟩
    simp only [view, run, exec]
    rw [h]
    rw [Function.update_self]
    omega

end M361

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. A whole program is a chain of single instructions, so ask first what one instruction can do to a
    frame outside B's table (R3). For the second theorem, one instruction is enough.
H2. `view_run_of_disjoint`: after the first instruction the memory is `exec ptB phys i`, not `phys`. The
    induction hypothesis must therefore hold for every starting memory (R6), and R7 then uses it.
    `exists_run_changes_view`: store to page `w` a value different from the one that is there (R8).
H3. The induction is `induction prog generalizing phys with`; in the case `cons i prog ih`, after
    `simp only [run]` and `rw [ih]`, the goal closes by `exact exec_other_frame ptB phys i (ptA v) (h v)`.
    The program for the second theorem: `[.store w (phys (ptB w) + 1)]`.
-/
