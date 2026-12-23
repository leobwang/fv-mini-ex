/- E188 | The sup norm on value functions | 2 min | sup norm, Pi type, abs, rw, mathlib
GOAL
  `S` is a finite type of states (`[Fintype S]`), and a value function `V : S → ℝ` gives each state a real
  value. Mathlib's norm `‖V‖` on such functions is the sup norm: the largest `|V s|` over all states `s`
  (and `0` if there are no states). Prove the two directions of "largest": the gap between two value
  functions at any one state is at most `‖V - W‖`, and a bound `c ≥ 0` that holds at every state bounds `‖V‖`.

GUIDE
  Entries R1–R4: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace E188

/- SKELETON · coord_le
  1. Write the absolute value as a norm:                         R1 (right to left)
       ‖V s - W s‖ ≤ ‖V - W‖
  2. Write the difference as one function at one state:          R2 (right to left)
       ‖(V - W) s‖ ≤ ‖V - W‖
  3. One entry is at most the sup norm:                          R3
-/
-- BEGIN SPEC
theorem coord_le {S : Type} [Fintype S] (V W : S → ℝ) (s : S) :
    |V s - W s| ≤ ‖V - W‖ :=
-- END SPEC
  by
    rw [← Real.norm_eq_abs, ← Pi.sub_apply]
    exact norm_le_pi_norm (V - W) s

/- SKELETON · norm_le_of_coord
  1. Bound on the sup norm → a bound at every state; `hc` allows it:   R4
       ∀ (i : S), ‖V i‖ ≤ c
  2. Take one state `s` with `intro s`, then norm → absolute value:    R1 (left to right)
       |V s| ≤ c
  3. This is `h` at `s`.
-/
-- BEGIN SPEC
theorem norm_le_of_coord {S : Type} [Fintype S] (V : S → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ s, |V s| ≤ c) : ‖V‖ ≤ c :=
-- END SPEC
  by
    rw [pi_norm_le_iff_of_nonneg hc]
    intro s
    rw [Real.norm_eq_abs]
    exact h s

end E188

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Mathlib states facts about the sup norm with `‖V s‖`, not `|V s|`. Switch between the two first (R1).
H2. `coord_le` is R3 for the function `V - W`, so make the goal mention `(V - W) s` (R2).
    `norm_le_of_coord` starts with R4, which turns the goal into one inequality per state.
H3. `coord_le` ends with `exact norm_le_pi_norm (V - W) s`. `norm_le_of_coord` starts with
    `rw [pi_norm_le_iff_of_nonneg hc]` and, after `intro s` and R1, ends with `exact h s`.
-/
