/- E161 | Saturation keeps a command in range | 2-3 min | control, saturation, max, min, Set.Icc, Set.mem_Icc, unfold, max_le, min_eq_right, max_eq_right, mathlib
GOAL
  A controller computes a command `u : ℝ`, but the actuator (motor, valve, …) can only deliver values
  between its limits `lo : ℝ` and `hi : ℝ`. Saturation replaces the command by
  `sat lo hi u = max lo (min hi u)`: cut it at `hi` from above, then at `lo` from below. `Set.Icc lo hi`
  is the closed interval of all `x` with `lo ≤ x` and `x ≤ hi`. Prove that, when `lo ≤ hi`, the
  saturated command is always in `Set.Icc lo hi`, and that a command already in the interval is
  unchanged.

GUIDE
  Entries R1–R9: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace E161

-- BEGIN SPEC
/-- Saturation: the command `u` cut to the actuator limits `lo` (lowest) and `hi` (highest). -/
def sat (lo hi u : ℝ) : ℝ := max lo (min hi u)
-- END SPEC

/- SKELETON · sat_mem_Icc
  1. Replace `sat` by its body, and the membership by two inequalities:      R1, R2
       ⊢ lo ≤ max lo (min hi u) ∧ max lo (min hi u) ≤ hi
  2. Split the `∧`:                                                          constructor
  3. Lower limit: a `max` is at least its first argument:                    R3
  4. Upper limit: bound both arguments of the `max` separately:              R4
       ⊢ lo ≤ hi          this is the hypothesis `h`                         exact h
       ⊢ min hi u ≤ hi    a `min` is at most its first argument              R5
-/
-- BEGIN SPEC
theorem sat_mem_Icc {lo hi : ℝ} (h : lo ≤ hi) (u : ℝ) : sat lo hi u ∈ Set.Icc lo hi :=
-- END SPEC
  by
    unfold sat
    rw [Set.mem_Icc]
    constructor
    · exact le_max_left lo (min hi u)
    · apply max_le
      · exact h
      · exact min_le_left hi u

/- SKELETON · sat_eq_self
  1. Turn the hypothesis `hu` into two inequalities and name them:           R6, R7
       h₁ : lo ≤ u, h₂ : u ≤ hi
  2. Replace `sat` by its body:                                              R1
       ⊢ max lo (min hi u) = u
  3. Remove the inner `min`, using `h₂`:                                     R8
       ⊢ max lo u = u
  4. Remove the `max`, using `h₁`; `rw` then closes `u = u` itself:          R9
-/
-- BEGIN SPEC
theorem sat_eq_self {lo hi u : ℝ} (hu : u ∈ Set.Icc lo hi) : sat lo hi u = u :=
-- END SPEC
  by
    rw [Set.mem_Icc] at hu
    obtain ⟨h₁, h₂⟩ := hu
    unfold sat
    rw [min_eq_right h₂]
    rw [max_eq_right h₁]

end E161

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. `u ∈ Set.Icc lo hi` means `lo ≤ u ∧ u ≤ hi`. Make both `sat` and the interval
    visible before you do anything else (R1, R2, R6).
H2. In range: one goal per limit. `lo ≤ max lo _` is a library lemma (R3); for `max lo _ ≤ hi` bound
    the two arguments one at a time (R4), the second with R5. Unchanged: the two halves of `hu`
    say which argument each of `min` and `max` picks (R8, then R9).
H3. In range, after `constructor`: `exact le_max_left _ _`, and `exact max_le h (min_le_left _ _)`.
    Unchanged, after `obtain ⟨h₁, h₂⟩ := hu` and `unfold sat`: `rw [min_eq_right h₂, …]`, where the
    second lemma does the same for `max` with `h₁`.
-/
