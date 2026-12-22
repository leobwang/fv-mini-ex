/- M298 | Matching pennies has a unique Nash equilibrium | 20 min | stdSimplex, Matrix, dotProduct, mulVec, Fin.sum_univ_two, Pi.single, fin_cases, linarith, mixed strategy, Nash equilibrium, game theory, mathlib
GOAL
  Matching pennies: two players each show one side of a coin, index 0 or 1. The row player wins 1 if the
  sides match and loses 1 if they differ; `A i j` is his win when he shows `i` and the column player
  shows `j`. A mixed strategy is a vector of two probabilities, i.e. an element of `stdSimplex ℝ (Fin 2)`
  (weights ≥ 0 with sum 1). If the row player mixes with `x` and the column player with `y`, then
  `payoff x y` is the row player's expected win, and the column player's is `-payoff x y`.
  `IsNash x y` (Nash equilibrium): neither player can gain by changing only his own mixed strategy.
  Prove a formula for the payoff, then that the only equilibrium is: both players mix half and half.

GUIDE
  Entries R1–R16: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

open Matrix

namespace M298

-- BEGIN SPEC
def A : Matrix (Fin 2) (Fin 2) ℝ := !![1, -1; -1, 1]

def payoff (x y : Fin 2 → ℝ) : ℝ := x ⬝ᵥ (A *ᵥ y)

def IsNash (x y : Fin 2 → ℝ) : Prop :=
  x ∈ stdSimplex ℝ (Fin 2) ∧ y ∈ stdSimplex ℝ (Fin 2) ∧
  (∀ x' ∈ stdSimplex ℝ (Fin 2), payoff x' y ≤ payoff x y) ∧
  (∀ y' ∈ stdSimplex ℝ (Fin 2), payoff x y ≤ payoff x y')
-- END SPEC

/- SKELETON · payoff_eq
  1. Replace `payoff` and `A` by their bodies:                              R1
  2. `⬝ᵥ` and `*ᵥ` → sums → terms:                                          R2, R3, R4 in one `simp only`
       ⊢ x 0 * (!![1, -1; -1, 1] 0 0 * y 0 + !![1, -1; -1, 1] 0 1 * y 1) +
           x 1 * (…) = (x 0 - x 1) * (y 0 - y 1)
  3. Evaluate the entries of `A`, then close the polynomial identity:       R5 → R6
-/
-- BEGIN SPEC
theorem payoff_eq (x y : Fin 2 → ℝ) : payoff x y = (x 0 - x 1) * (y 0 - y 1) :=
-- END SPEC
  by
    unfold payoff A
    simp only [dotProduct, mulVec, Fin.sum_univ_two]
    simp
    ring

/- SKELETON · nash_iff
  1. Two directions:                                                        R7
  (→)
  2. Take the hypothesis apart into the weights of `x` and `y` and the
     two best-response conditions `hr` (row), `hc` (column):                R8 with R9
     Write the two sums as two terms:                                       R4 with `at`
  3. Use `hr` at each of the two pure strategies, and `hc` as well.
     This gives four facts `r0 r1 c0 c1`:                                   R10 → R11
  4. Turn all four into inequalities between numbers:                       rw [payoff_eq, payoff_eq] at …, R12
       r0 : y 0 ≤ (x 0 - x 1) * (y 0 - y 1) + y 1        r1 : …
       c0 : (x 0 - x 1) * (y 0 - y 1) ≤ x 0 - x 1        c1 : …
  5. Prove one linear fact about the entries of `x`, and one about `y`:     R13
  6. Split the `∧`. Each vector equation → its entries → numbers:           R14, R5, R13
  (←)
  7. Substitute the two vectors:                                            R15
  8. Split `IsNash` into its four parts:                                    refine ⟨?_, ?_, ?_, ?_⟩
       the two memberships                                                  R9, R14 (`fin_cases`), R16
       the two best-response conditions: `intro`, both payoffs by
       `payoff_eq`, evaluate                                                rw [payoff_eq, payoff_eq], R5
-/
-- BEGIN SPEC
theorem nash_iff (x y : Fin 2 → ℝ) :
    IsNash x y ↔ x = ![1 / 2, 1 / 2] ∧ y = ![1 / 2, 1 / 2] :=
-- END SPEC
  by
    constructor
    · rintro ⟨⟨_, hx⟩, ⟨_, hy⟩, hr, hc⟩
      rw [Fin.sum_univ_two] at hx hy
      have r0 := hr (Pi.single 0 1) (single_mem_stdSimplex ℝ 0)
      have r1 := hr (Pi.single 1 1) (single_mem_stdSimplex ℝ 1)
      have c0 := hc (Pi.single 0 1) (single_mem_stdSimplex ℝ 0)
      have c1 := hc (Pi.single 1 1) (single_mem_stdSimplex ℝ 1)
      rw [payoff_eq, payoff_eq] at r0 r1 c0 c1
      simp at r0 r1 c0 c1
      -- WHY: r0, r1 give 0 ≤ v and c0, c1 give v ≤ 0 for the product v = payoff x y. `linarith` treats
      -- v as one unknown, so no nonlinear reasoning is needed.
      have ex : x 0 = x 1 := by linarith
      have ey : y 0 = y 1 := by linarith
      constructor
      · ext i
        fin_cases i <;> simp <;> linarith
      · ext i
        fin_cases i <;> simp <;> linarith
    · rintro ⟨rfl, rfl⟩
      have half : (![1 / 2, 1 / 2] : Fin 2 → ℝ) ∈ stdSimplex ℝ (Fin 2) := by
        constructor
        · intro i
          fin_cases i <;> norm_num
        · norm_num
      refine ⟨half, half, ?_, ?_⟩
      -- WHY: against half and half the payoff is 0 whatever the other player does, so no deviation gains.
      · intro x' _
        rw [payoff_eq, payoff_eq]
        simp
      · intro y' _
        rw [payoff_eq, payoff_eq]
        simp

end M298

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. By `payoff_eq` the payoff is a product of two differences. What is it when one player mixes half and
    half? And what can the other player do when one side is even slightly more likely (R10, R11)?
H2. Write `v` for `payoff x y`. The row player's two pure deviations give `y 0 - y 1 ≤ v` and
    `y 1 - y 0 ≤ v`, so `0 ≤ v`; the column player's give `v ≤ 0` in the same way. Together they force
    both differences to be 0. This is linear once `v` counts as one unknown, so R13 finds it.
H3. `have r0 := hr (Pi.single 0 1) (single_mem_stdSimplex ℝ 0)`, likewise `r1`, `c0`, `c1`; then
    `rw [payoff_eq, payoff_eq] at r0 r1 c0 c1`, `simp at r0 r1 c0 c1`,
    `have ex : x 0 = x 1 := by linarith`, `have ey : y 0 = y 1 := by linarith`.
    Entries: `ext i`, then `fin_cases i <;> simp <;> linarith`.
-/
