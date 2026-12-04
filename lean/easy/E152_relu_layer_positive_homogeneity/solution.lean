/- E152 | A bias-free ReLU layer is positively homogeneous | 2-3 min | Matrix.mulVec, *ᵥ, •, funext, unfold, max, ReLU, mathlib
GOAL
  `relu t = max t 0` is the ReLU activation on a real number `t`. A bias-free ReLU layer with weight
  matrix `W` (an `m × n` real matrix) maps an input vector `x : Fin n → ℝ` to the vector whose `i`-th
  coordinate is `relu ((W *ᵥ x) i)`, where `W *ᵥ x` is the matrix-vector product. Prove that the layer
  is positively homogeneous: scaling the input by a real `c ≥ 0` (`c • x`) scales the output by `c`.

GUIDE
  Entries R1–R7: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

open Matrix

namespace E152

-- BEGIN SPEC
def relu (t : ℝ) : ℝ := max t 0

def reluLayer {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) : Fin m → ℝ :=
  fun i => relu ((W *ᵥ x) i)
-- END SPEC

/- SKELETON · reluLayer_smul
  1. An equation between vectors → one coordinate `i`:                       R1
  2. Open both definitions:                                                  R2
  3. Move the scalar `c` out of the matrix-vector product:                   R3
  4. Take coordinate `i` of the two scaled vectors, then turn `•` into `*`:  R4 → R5
  5. Push `c` into the `max` on the right side (it needs `hc`),
     then simplify `c * 0` (`rw` closes the goal):                           R6 → R7
-/
-- BEGIN SPEC
theorem reluLayer_smul {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) (c : ℝ)
    (hc : 0 ≤ c) : reluLayer W (c • x) = c • reluLayer W x :=
-- END SPEC
  by
    funext i
    unfold reluLayer relu
    rw [Matrix.mulVec_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    -- WHY: `hc` is the lemma's hypothesis; without `c ≥ 0` the statement is false (c = -1, t = 1).
    rw [mul_max_of_nonneg _ _ hc, mul_zero]

end E152

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Both sides are vectors `Fin m → ℝ`: compare them one coordinate at a time (R1), and open
    `reluLayer` and `relu` (R2). `simp` cannot see inside `reluLayer` before that.
H2. Three facts finish it: `W *ᵥ (c • x) = c • (W *ᵥ x)` (R3), coordinates of a scaled vector are
    scaled coordinates (R4, R5), and `c * max a b = max (c * a) (c * b)` for `c ≥ 0` (R6).
H3. `funext i`, `unfold reluLayer relu`, then
    `rw [Matrix.mulVec_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]` and finish with
    `rw [mul_max_of_nonneg _ _ hc, mul_zero]`.
-/
