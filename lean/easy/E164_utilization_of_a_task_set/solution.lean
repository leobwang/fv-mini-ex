/- E164 | Utilization of a periodic task set | 2 min | Fin.sum_univ_three, Matrix.cons_val, casts ℕ → ℚ, norm_num, mathlib
GOAL
  One processor runs `n` periodic tasks in unit time slots. Task `i` releases a job every `T i` slots (its
  period, `0 < T i`), and each job needs `C i` slots of work. The utilization `∑ i, C i / T i` is the
  fraction of the processor's time that the tasks ask for. Compute it for three tasks with work
  `C = ![1, 2, 1]` and periods `T = ![4, 6, 12]`: it is `2 / 3`.

GUIDE
  Entries R1–R4: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace E164

-- BEGIN SPEC
def utilization {n : ℕ} (C T : Fin n → ℕ) : ℚ :=
  ∑ i, (C i : ℚ) / T i
-- END SPEC

/- SKELETON · utilization_three_tasks
  1. Replace `utilization` by its body:                                     R1
       ∑ i, ↑(![1, 2, 1] i) / ↑(![4, 6, 12] i) = 2 / 3
  2. The sum over `Fin 3` → three terms, for `i = 0, 1, 2`:                 R2
  3. Read each entry off its vector:                                        R3
       ↑1 / ↑4 + ↑2 / ↑6 + ↑1 / ↑12 = 2 / 3
  4. Finish the arithmetic in `ℚ`:                                          R4
-/
-- BEGIN SPEC
theorem utilization_three_tasks : utilization ![1, 2, 1] ![4, 6, 12] = 2 / 3 :=
-- END SPEC
  by
    rw [utilization]
    rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val]
    norm_num

end E164

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Nothing can be computed while the goal says `utilization`. Open the definition first (R1).
H2. Three rewriting steps lead to plain fractions: the definition (R1), the sum (R2), the vector entries (R3).
    Fractions of numerals are R4's job.
H3. `rw [utilization, Fin.sum_univ_three]`, then `simp only [Matrix.cons_val]` leaves
    `↑1 / ↑4 + ↑2 / ↑6 + ↑1 / ↑12 = 2 / 3`, which `norm_num` closes.
-/
