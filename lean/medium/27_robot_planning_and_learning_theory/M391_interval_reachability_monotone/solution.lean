/- M391 | Interval reachability over-approximates a monotone system | 15-20 min | induction, Function.iterate, Pi order, mulVec, Finset.sum_le_sum, reachability, mathlib
GOAL
  A robot has a state `x k : Fin n → ℝ` at step `k`. It moves by `x (k + 1) = f (x k) (w k)`, where `w k` is an
  unknown disturbance between `wl` and `wu`. Vectors are compared entry by entry. `f` is monotone: a larger state
  and a larger disturbance give a larger next state. `boxIter f a k c` runs `f` from `c` for `k` steps with the
  constant disturbance `a`. If `l ≤ x 0 ≤ u`, prove that every `x k` lies between the two corner runs,
  `boxIter f wl k l` and `boxIter f wu k u`. Then prove that the linear step `A *ᵥ x + B *ᵥ w` (`*ᵥ` is matrix
  times vector) is monotone when all entries of `A` and `B` are `≥ 0`.

GUIDE
  Entries R1–R14: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

open Matrix

namespace M391

-- BEGIN SPEC
/-- `f` is monotone in the state and in the disturbance (vectors are compared entry by entry). -/
def MonoStep {n m : ℕ} (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)) : Prop :=
  ∀ x x' w w', x ≤ x' → w ≤ w' → f x w ≤ f x' w'

/-- Run `f` for `k` steps from the corner `c`, with the same disturbance `w` at every step. -/
def boxIter {n m : ℕ} (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)) (w : Fin m → ℝ) (k : ℕ)
    (c : Fin n → ℝ) : Fin n → ℝ :=
  (fun c => f c w)^[k] c

/-- One step of the linear system with state matrix `A` and disturbance matrix `B`. -/
def linStep {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x : Fin n → ℝ) (w : Fin m → ℝ) : Fin n → ℝ :=
  A *ᵥ x + B *ᵥ w
-- END SPEC

/- SKELETON · reach_in_box
  1. Induction on the number of steps:                                      R1, R4
     Step 0: the goal is `h0`, because 0 steps of `boxIter` do nothing       R6
  2. Step k + 1: peel the LAST step off both corner runs:                    R5, R6
       hlo : boxIter f wl (k + 1) l = f (boxIter f wl k l) wl
       hhi : boxIter f wu (k + 1) u = f (boxIter f wu k u) wu
  3. Rewrite with both, and with the equation of the robot:                  R7
     Checkpoint:
       ⊢ f (boxIter f wl k l) wl ≤ f (x k) (w k) ∧ f (x k) (w k) ≤ f (boxIter f wu k u) wu
  4. Each half is monotonicity, used once:                                   R8, R9
       states: one half of `ih`; disturbances: one half of `hw k`
-/
-- BEGIN SPEC
theorem reach_in_box {n m : ℕ} (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)) (hf : MonoStep f)
    (l u : Fin n → ℝ) (wl wu : Fin m → ℝ) (x : ℕ → Fin n → ℝ) (w : ℕ → Fin m → ℝ)
    (h0 : l ≤ x 0 ∧ x 0 ≤ u) (hw : ∀ k, wl ≤ w k ∧ w k ≤ wu)
    (hx : ∀ k, x (k + 1) = f (x k) (w k)) :
    ∀ k, boxIter f wl k l ≤ x k ∧ x k ≤ boxIter f wu k u :=
-- END SPEC
  by
    intro k
    induction k with
    | zero => exact h0
    | succ k ih =>
      -- WHY: `iterate_succ_apply'` (with the prime) peels off the last step; without it, the first.
      have hlo : boxIter f wl (k + 1) l = f (boxIter f wl k l) wl :=
        Function.iterate_succ_apply' _ _ _
      have hhi : boxIter f wu (k + 1) u = f (boxIter f wu k u) wu :=
        Function.iterate_succ_apply' _ _ _
      rw [hlo, hhi, hx]
      exact ⟨hf _ _ _ _ ih.1 (hw k).1, hf _ _ _ _ ih.2 (hw k).2⟩

/- SKELETON · linStep_mono
  1. Open `MonoStep`, down to one entry `i` of the two vectors:              R1, R2
     Checkpoint:   ⊢ linStep A B x w i ≤ linStep A B x' w' i
  2. Write both sides as sums of products:                                   R10, R11
     Checkpoint (Lean picks the names of the summation indices):
       ⊢ ∑ x_1, A i x_1 * x x_1 + ∑ x, B i x * w x ≤ ∑ x, A i x * x' x + ∑ x, B i x * w' x
  3. Compare the `A` sums and the `B` sums separately:                       R12
  4. In each, compare the sums term by term:                                 R13
     Checkpoint, first sum:   ⊢ A i j * x j ≤ A i j * x' j
  5. The common factor is `≥ 0`, and the vectors are ordered at `j`:         R14 with R3
-/
-- BEGIN SPEC
theorem linStep_mono {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j) : MonoStep (linStep A B) :=
-- END SPEC
  by
    intro x x' w w' hxx hww i
    simp only [linStep, Pi.add_apply, mulVec, dotProduct]
    refine add_le_add ?_ ?_
    · refine Finset.sum_le_sum fun j _ => ?_
      exact mul_le_mul_of_nonneg_left (hxx j) (hA i j)
    · refine Finset.sum_le_sum fun j _ => ?_
      exact mul_le_mul_of_nonneg_left (hww j) (hB i j)

end M391

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The lower corner run and the robot take the same kind of step `f`. If the corner run is below the robot now,
    and its disturbance `wl` is below `w k`, monotonicity puts it below after the step. For the linear step,
    look at one entry: it is a sum of products, and only one factor of each product changes.
H2. `reach_in_box`: R4, then `hlo` and `hhi` by R6, `rw [hlo, hhi, hx]`, and a pair `⟨_, _⟩` of two uses of `hf`
    (R9). `linStep_mono`: R1 and R2 in one `intro`, R10 and R11 in one `simp only`, then R12, and
    R13 → R14 once for `A` and once for `B`.
H3. `hlo` and `hhi` have the proof `Function.iterate_succ_apply' _ _ _`. The lower half of step k + 1 is
    `hf _ _ _ _ ih.1 (hw k).1`.
    `linStep_mono`: the key line, for one term of the `A` sum, is
    `exact mul_le_mul_of_nonneg_left (hxx j) (hA i j)`, where `hxx : x ≤ x'`.
-/
