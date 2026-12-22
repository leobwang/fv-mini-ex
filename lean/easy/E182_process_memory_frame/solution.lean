/- E182 | A store changes only its own process's memory | 2-3 min | operating systems, process isolation, frame lemma, Function.update, update_of_ne, update_self, mathlib
GOAL
  Two processes, `A` and `B`, each own a private memory of 4 cells, numbered by `Fin 4`, and each cell
  holds an integer. The whole memory is a function `m : Mem`: `m p` is the memory of process `p`, and
  `m p a` is the value in its cell `a`. `store m p a v` is the memory after process `p` writes the
  value `v` into its own cell `a`. Prove the frame law (a store by `p` leaves the whole memory of every
  other process `q` unchanged) and that the store took effect (reading the cell back returns `v`).
  Model: one store is one atomic step, and there are no page tables, caches or shared pages.

GUIDE
  Entries R1–R4: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib.Data.Int.Notation
import Mathlib.Logic.Function.Basic

namespace E182

-- BEGIN SPEC
inductive Proc | A | B
  deriving DecidableEq

-- `m p a` is the value in cell `a` of the memory of process `p`.
abbrev Mem := Proc → Fin 4 → ℤ

-- The memory after process `p` writes `v` into its own cell `a`: the memory of `p` is replaced by a
-- copy of itself in which cell `a` holds `v`.
def store (m : Mem) (p : Proc) (a : Fin 4) (v : ℤ) : Mem :=
  Function.update m p (Function.update (m p) a v)
-- END SPEC

/- SKELETON · store_other_process
  1. Unfold `store`:                                                        R1
       ⊢ Function.update m p (Function.update (m p) a v) q = m q
  2. The outer update is at `p` and the read is at `q`. `h` says they differ,
     so the read skips the whole update:                                    R2
-/
-- BEGIN SPEC
theorem store_other_process (m : Mem) (p q : Proc) (a : Fin 4) (v : ℤ) (h : q ≠ p) :
    store m p a v q = m q :=
-- END SPEC
  by
    rw [store]
    rw [Function.update_of_ne h]

/- SKELETON · store_same_cell
  1. Unfold `store`:                                                        R1
       ⊢ Function.update m p (Function.update (m p) a v) p a = v
  2. Read the outer update at the updated process `p`:                      R4
       ⊢ Function.update (m p) a v a = v
  3. Read the inner update at the updated cell `a`:                         R3
-/
-- BEGIN SPEC
theorem store_same_cell (m : Mem) (p : Proc) (a : Fin 4) (v : ℤ) : store m p a v p a = v :=
-- END SPEC
  by
    rw [store]
    rw [Function.update_self]
    rw [Function.update_self]

end E182

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Unfold `store` first (R1). It is two updates, one inside the other: the outer one picks a process,
    the inner one picks a cell. For each update ask whether the read is at the updated input or not.
H2. A read at another input is `Function.update_of_ne` (R2), and it drops the inner update as well.
    A read at the updated input is `Function.update_self` (R3, R4), once per update.
H3. `store_other_process`: after `rw [store]`, the hypothesis `h : q ≠ p` is already in the order that
    `rw [Function.update_of_ne h]` wants.
    `store_same_cell`: after `rw [store]`, one `rw [Function.update_self]` leaves the inner update, so
    use it twice.
-/
