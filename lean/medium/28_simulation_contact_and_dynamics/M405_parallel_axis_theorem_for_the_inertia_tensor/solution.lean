/- M405 | The parallel axis theorem for the inertia tensor of point masses | 20 min | inertia tensor, Matrix.vecMulVec, matrix entries, Finset.sum, weighted average, mathlib
GOAL
  A rigid body is made of finitely many point masses: mass `m i` at position `r i` in 3-D space, total mass > 0.
  Its inertia tensor about a point `c` is the 3×3 matrix `inertia m r c = ∑ i, m i • (|u|² • 1 - u uᵀ)` with
  `u = r i - c`; `com m r` is the center of mass (the average position, weighted by mass). Prove the parallel
  axis theorem: for every point `a`, the tensor about `a` is the tensor about the center of mass plus the tensor
  about `a` of the total mass `∑ i, m i` placed at the center of mass. (A physics engine merges shapes this way.)

GUIDE
  Entries R1–R15: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M405

-- BEGIN SPEC
/-- The inertia tensor about the point `c`. `u ⬝ᵥ u` is `|u|²`; `Matrix.vecMulVec u u` is `u uᵀ`,
the matrix with entries `u p * u q`. -/
noncomputable def inertia {ι : Type} [Fintype ι] (m : ι → ℝ) (r : ι → Fin 3 → ℝ) (c : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  ∑ i, m i • (((r i - c) ⬝ᵥ (r i - c)) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
    - Matrix.vecMulVec (r i - c) (r i - c))

/-- The center of mass: the average of the positions, weighted by mass. -/
noncomputable def com {ι : Type} [Fintype ι] (m : ι → ℝ) (r : ι → Fin 3 → ℝ) : Fin 3 → ℝ :=
  (∑ i, m i)⁻¹ • ∑ i, m i • r i
-- END SPEC

/-- Lemma A: the weighted deviations from the center of mass add up to 0. -/
theorem dev_sum {ι : Type} [Fintype ι] (m : ι → ℝ) (r : ι → Fin 3 → ℝ) (hM : 0 < ∑ i, m i)
    (k : Fin 3) : ∑ i, m i * (r i k - com m r k) = 0 := by
  simp only [mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
  simp only [com, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  rw [mul_inv_cancel_left₀ hM.ne']
  ring

/-- Lemma B: one mass `μ` at `x`, seen from `a`, with `g` as an intermediate point. -/
theorem one_mass (μ δ : ℝ) (x g a : Fin 3 → ℝ) (p q : Fin 3) :
    μ * (((x - a) ⬝ᵥ (x - a)) * δ - (x p - a p) * (x q - a q))
      = μ * (((x - g) ⬝ᵥ (x - g)) * δ - (x p - g p) * (x q - g q))
        + μ * (((g - a) ⬝ᵥ (g - a)) * δ - (g p - a p) * (g q - a q))
        + (2 * δ * (g 0 - a 0) * (μ * (x 0 - g 0)) + 2 * δ * (g 1 - a 1) * (μ * (x 1 - g 1))
          + 2 * δ * (g 2 - a 2) * (μ * (x 2 - g 2))
          - (g q - a q) * (μ * (x p - g p)) - (g p - a p) * (μ * (x q - g q))) := by
  simp only [dotProduct, Fin.sum_univ_three, Pi.sub_apply]
  ring

/- SKELETON · parallel_axis
  State two lemmas of your own ABOVE this theorem, then combine them.
  1. Lemma A: about the center of mass, the weighted deviations add up to 0, in each coordinate `k`:
       `∑ i, m i * (r i k - com m r k) = 0`, given `0 < ∑ i, m i`
       multiply out, split the sum, pull the constant `com m r k` out:      R1 → R2 → R3
         ⊢ ∑ x, m x * r x k - (∑ i, m i) * com m r k = 0
       unfold `com` and read its coordinate `k`:                            R4, R5, R6
       cancel the total mass, then finish:                                  R7 → `ring`
  2. Lemma B: ONE mass, no sum. For numbers `μ δ`, points `x g a` and indices `p q`:
         μ * (((x - a) ⬝ᵥ (x - a)) * δ - (x p - a p) * (x q - a q))
           = (the same expression with `x - g`) + (the same expression with `g - a`) + leftover
       Find the leftover: write `x - a = (x - g) + (g - a)` and expand both products. In this exact shape
       (step 6 needs the brackets; `c0 c1 c2` come from the dot product, `cp cq` from the other product):
         c0 * (μ * (x 0 - g 0)) + c1 * (μ * (x 1 - g 1)) + c2 * (μ * (x 2 - g 2))
           - cp * (μ * (x p - g p)) - cq * (μ * (x q - g q))
       Replace the five factors by expressions in `δ`, `g`, `a`. None of them contains `x` or `μ`.
       proof: write the dot products as three terms, then `ring`            R8, R6
  3. The theorem. Matrix equation → one equation between entries `p q`:     R9
  4. Unfold `inertia` (not `com`) and evaluate the entry:                   R4, R10, R11, R12, R5, R6
         ⊢ ∑ x, m x * ((r x - a) ⬝ᵥ (r x - a) * 1 p q - (r x p - a p) * (r x q - a q)) =
             ∑ x, m x * ((r x - com m r) ⬝ᵥ (r x - com m r) * 1 p q
                           - (r x p - com m r p) * (r x q - com m r q)) +
               (∑ i, m i) * ((com m r - a) ⬝ᵥ (com m r - a) * 1 p q
                           - (com m r p - a p) * (com m r q - a q))
  5. Rewrite each term of the left sum with Lemma B. Choose its `δ` and `g`: R13
  6. Split the long sum, and pull every factor without `i` out of it:       R14
  7. Each leftover sum is now an instance of Lemma A. Replace it by 0:      R15 → `ring`
-/
-- BEGIN SPEC
theorem parallel_axis {ι : Type} [Fintype ι] (m : ι → ℝ) (r : ι → Fin 3 → ℝ)
    (hM : 0 < ∑ i, m i) (a : Fin 3 → ℝ) :
    inertia m r a = inertia m r (com m r) + (∑ i, m i) •
      (((com m r - a) ⬝ᵥ (com m r - a)) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
        - Matrix.vecMulVec (com m r - a) (com m r - a)) :=
-- END SPEC
  by
    ext p q
    simp only [inertia, Matrix.sum_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, Pi.sub_apply, smul_eq_mul]
    -- WHY: `simp only [one_mass]` makes no progress: `g` occurs only on the right side, so simp cannot guess it.
    -- With `g` given but the point `x` left free, it loops: the right side contains the pattern again.
    rw [Finset.sum_congr rfl fun i _ =>
      one_mass (m i) ((1 : Matrix (Fin 3) (Fin 3) ℝ) p q) (r i) (com m r) a p q]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    simp only [dev_sum m r hM]
    ring

end M405

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Moving the reference point from the center of mass to `a` changes each mass's term by a constant part
    and a part linear in its deviation `r i - com m r`. The linear parts cancel only after summing.
H2. Lemma B's leftover, for `u = x - g` and `d = g - a`, is `μ * (2 * δ * (d ⬝ᵥ u) - d q * u p - d p * u q)`.
    Written for R14:
      `2 * δ * (g 0 - a 0) * (μ * (x 0 - g 0)) + 2 * δ * (g 1 - a 1) * (μ * (x 1 - g 1))`
      `  + 2 * δ * (g 2 - a 2) * (μ * (x 2 - g 2))`
      `  - (g q - a q) * (μ * (x p - g p)) - (g p - a p) * (μ * (x q - g q))`.
    Use it with `g := com m r` and, for `δ`, the entry of the identity matrix, printed as `1 p q`. Type it as
    `((1 : Matrix (Fin 3) (Fin 3) ℝ) p q)`, or write `_` and let `rw` find it.
H3. Lemma A: `simp only [mul_sub]; rw [Finset.sum_sub_distrib, ← Finset.sum_mul]`, then
    `simp only [com, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]; rw [mul_inv_cancel_left₀ hM.ne']; ring`.
    Theorem, steps 5–7: `rw [Finset.sum_congr rfl fun i _ =>`
    `  lemmaB (m i) ((1 : Matrix (Fin 3) (Fin 3) ℝ) p q) (r i) (com m r) a p q]`, then
    `simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]`, then
    `simp only [lemmaA m r hM]; ring`.
-/
