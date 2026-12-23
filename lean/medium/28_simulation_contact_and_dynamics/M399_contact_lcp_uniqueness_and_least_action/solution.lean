/- M399 | Multi-contact LCP: uniqueness and the contact QP | 15-20 min | linear complementarity problem, KKT conditions, dotProduct, mulVec, by_contra, mathlib
GOAL
  A physics engine resolves `n` simultaneous contacts by choosing impulses `z` (one push per contact). `q` holds
  the separating velocities before the push, and the matrix `M` says how impulses change them, so the velocities
  after it are `M *ᵥ z + q`. `LCP M q z` (linear complementarity problem): no contact pulls (`0 ≤ z`), no contact
  keeps closing (`0 ≤ M *ᵥ z + q`), and a contact that separates gets no impulse (the dot product `⬝ᵥ` is 0).
  Prove: (a) if `0 < x ⬝ᵥ (M *ᵥ x)` for every `x ≠ 0`, two solutions are equal; (b) if `M` equals its transpose
  `Mᵀ` and `0 ≤ x ⬝ᵥ (M *ᵥ x)` for every `x`, a solution has the least `cost` among all `x ≥ 0`.

GUIDE
  Entries R1–R14: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

open Matrix

namespace M399

-- BEGIN SPEC
/-- The impulses `z` solve the contact problem with matrix `M` and pre-impulse velocities `q`. -/
def LCP {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (q z : Fin n → ℝ) : Prop :=
  0 ≤ z ∧ 0 ≤ M *ᵥ z + q ∧ z ⬝ᵥ (M *ᵥ z + q) = 0

/-- The quadratic cost of the impulses `x`. -/
noncomputable def cost {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (q x : Fin n → ℝ) : ℝ :=
  x ⬝ᵥ (M *ᵥ x) / 2 + q ⬝ᵥ x
-- END SPEC

/- SKELETON · lcp_unique
  1. Split both `LCP` hypotheses into their three facts:                    R1
  2. Suppose `z ≠ y`. Then `z - y` is not 0, so `hpos` applies to it:       R2 → R3 → R4
       hp : 0 < (z - y) ⬝ᵥ M *ᵥ (z - y)
  3. `z`, `y`, `M *ᵥ z + q` and `M *ᵥ y + q` are all ≥ 0, so the dot product
     of any two is ≥ 0. Two of these products are 0 by hypothesis. Pick two
     others that bound `hp` from above, and add them as facts:              R5
  4. Multiply out `hp`, both zero products and both new facts:              R6–R9, together as R10
       hp : 0 < z ⬝ᵥ M *ᵥ z - y ⬝ᵥ M *ᵥ z - (z ⬝ᵥ M *ᵥ y - y ⬝ᵥ M *ᵥ y)
  5. The five facts contradict each other:                                  R11
-/
-- BEGIN SPEC
theorem lcp_unique {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (q z y : Fin n → ℝ)
    (hpos : ∀ x ≠ 0, 0 < x ⬝ᵥ (M *ᵥ x)) (hz : LCP M q z) (hy : LCP M q y) : z = y :=
-- END SPEC
  by
    obtain ⟨hz0, hwz, hzc⟩ := hz
    obtain ⟨hy0, hwy, hyc⟩ := hy
    by_contra hne
    have hp := hpos (z - y) (sub_ne_zero.mpr hne)
    -- WHY: crossed pairs. `z` with its own velocities gives 0, which is already `hzc`.
    have h1 := dotProduct_nonneg_of_nonneg hz0 hwy
    have h2 := dotProduct_nonneg_of_nonneg hy0 hwz
    simp only [mulVec_sub, dotProduct_sub, sub_dotProduct, dotProduct_add] at hp h1 h2 hzc hyc
    linarith

/- SKELETON · lcp_minimizes_cost
  1. Introduce `x` and `0 ≤ x`; split the `LCP` hypothesis:                 `intro`, R1
  2. Apply `hpsd` to one well-chosen vector built from `x` and `z`:         R4
  3. Add one dot product that is ≥ 0 because `0 ≤ x`:                       R5
  4. Prove that the two cross terms are equal, as a fact of its own. This
     is the only place that needs `hsymm`:                                  R12 → R13 → `rw [hsymm]` → R14
       hs : z ⬝ᵥ M *ᵥ x = x ⬝ᵥ M *ᵥ z
  5. Unfold `cost` in the goal, and turn `q ⬝ᵥ _` around so that it matches
     the hypotheses:                                                        R10, R14
       z ⬝ᵥ M *ᵥ z / 2 + z ⬝ᵥ q ≤ x ⬝ᵥ M *ᵥ x / 2 + x ⬝ᵥ q
  6. Multiply out the facts of steps 2 and 3 and the zero product:          R6–R9, together as R10
  7. Combine them with `hs`:                                                R11
-/
-- BEGIN SPEC
theorem lcp_minimizes_cost {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (q z : Fin n → ℝ)
    (hsymm : Mᵀ = M) (hpsd : ∀ x, 0 ≤ x ⬝ᵥ (M *ᵥ x)) (hz : LCP M q z) :
    ∀ x, 0 ≤ x → cost M q z ≤ cost M q x :=
-- END SPEC
  by
    intro x hx
    obtain ⟨_, hwz, hzc⟩ := hz
    have hp := hpsd (x - z)
    have h1 := dotProduct_nonneg_of_nonneg hx hwz
    -- WHY: `linarith` sees two unrelated unknowns here until symmetry identifies them.
    have hs : z ⬝ᵥ (M *ᵥ x) = x ⬝ᵥ (M *ᵥ z) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hsymm, dotProduct_comm]
    simp only [cost]
    rw [dotProduct_comm q z, dotProduct_comm q x]
    simp only [mulVec_sub, dotProduct_sub, sub_dotProduct, dotProduct_add] at hp h1 hzc
    linarith

end M399

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Never look at single entries of the vectors. Collect a few dot products whose sign you know, multiply them
    out (R10), and let `linarith` (R11) treat each `u ⬝ᵥ M *ᵥ v` as one unknown number.
H2. (a) Pair each solution with the OTHER solution's velocities: `z` with `M *ᵥ y + q`, and `y` with
    `M *ᵥ z + q` (R5). (b) Use `hpsd (x - z)` (R4), and pair `x` with `M *ᵥ z + q` (R5).
H3. (a) `have hp := hpos (z - y) (sub_ne_zero.mpr hne)` and `have h1 := dotProduct_nonneg_of_nonneg hz0 hwy`,
    then `simp only [mulVec_sub, dotProduct_sub, sub_dotProduct, dotProduct_add] at hp h1 …` and `linarith`.
    (b) `hs`: `rw [dotProduct_mulVec, ← mulVec_transpose, hsymm, dotProduct_comm]`. In the goal:
    `simp only [cost]`, then `rw [dotProduct_comm q z, dotProduct_comm q x]`.
-/
