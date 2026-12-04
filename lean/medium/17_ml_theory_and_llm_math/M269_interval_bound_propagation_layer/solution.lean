/- M269 | Interval bound propagation through one ReLU layer is sound | 15-20 min | interval bound propagation, ReLU, Matrix.mulVec, *ᵥ, Matrix.map, abs, Finset.abs_sum_le_sum_abs, Finset.sum_le_sum, max_le_max, mathlib
GOAL
  Over ℝ (reals, never floats): weights `W : Matrix (Fin m) (Fin n) ℝ`, bias `b`, input box `l ≤ x ≤ u`,
  centre `mid = (l + u) / 2`, radius `rad = (u - l) / 2`, `relu t = max t 0`, `outMid = W *ᵥ mid + b`,
  `outRad = W.map abs *ᵥ rad` (entries `|W i j|`), and `ibpLayer` = the pair of vectors
  `(fun i => relu (outMid i - outRad i), fun i => relu (outMid i + outRad i))` (relu coordinatewise).
  Prove, for each output coordinate i: `(W *ᵥ x + b) i` lies in `outMid i ± outRad i`; so
  `relu ((W *ᵥ x + b) i)` lies between the two ibpLayer coordinates; and those are ordered when `l ≤ u`.

GUIDE
  Entries R1–R16: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

open Finset Matrix

namespace M269

-- BEGIN SPEC
def relu (t : ℝ) : ℝ := max t 0

noncomputable def mid {n : ℕ} (l u : Fin n → ℝ) : Fin n → ℝ := fun j => (l j + u j) / 2

noncomputable def rad {n : ℕ} (l u : Fin n → ℝ) : Fin n → ℝ := fun j => (u j - l j) / 2

noncomputable def outMid {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (l u : Fin n → ℝ) : Fin m → ℝ :=
  W *ᵥ mid l u + b

noncomputable def outRad {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (l u : Fin n → ℝ) : Fin m → ℝ :=
  W.map abs *ᵥ rad l u

noncomputable def ibpLayer {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (l u : Fin n → ℝ) : (Fin m → ℝ) × (Fin m → ℝ) :=
  (fun i => relu (outMid W b l u i - outRad W l u i),
    fun i => relu (outMid W b l u i + outRad W l u i))
-- END SPEC

/- SKELETON · affine_in_box
  Below, e is `∑ j, W i j * (x j - mid l u j)`: how far x moves output i from its centre.
  1. The error identity, first:
       key : (W *ᵥ x + b) i - outMid W b l u i = e
     open outMid; split both coordinates of a `+`                             R1, R2
     `*ᵥ` coordinates → sums; `*` over `-`; split the sums              R3 → R4 → R5
     `ring` closes what is left (the two `b i` cancel)
  2. The error is at most the radius:
       hle : |e| ≤ outRad W l u i
     a. |sum| ≤ sum of |terms|, written with its type:                            R6
          h1 : |e| ≤ ∑ j, |W i j * (x j - mid l u j)|
     b. the term bound:
          h2 : ∀ j, |W i j * (x j - mid l u j)| ≤ |W i j| * rad l u j
        `intro j`, then split |·| of the product                                  R7
        the factor fact  hj : |x j - mid l u j| ≤ rad l u j:
          take `hx j` apart, |·| ≤ → two bounds, open mid and rad,
          then `constructor <;> linarith` closes both                R8, R9, R1, R10
        multiply hj by |W i j| ≥ 0, then `exact` it                              R11
     c. add the term bounds over all j:   h3                                     R12
     d. open outRad; its coordinate → a sum of `|W i j| * rad l u j`;
        finish with `linarith` (from h1 and h3)                     R1, R3, R13, R10
  3. Turn hle into two bounds; `constructor <;> linarith` closes both goals
     with key (linarith uses both halves of an `∧` hypothesis)               R9, R10
-/
-- BEGIN SPEC
theorem affine_in_box {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (l u x : Fin n → ℝ)
    (hx : ∀ j, l j ≤ x j ∧ x j ≤ u j) (i : Fin m) :
    outMid W b l u i - outRad W l u i ≤ (W *ᵥ x + b) i ∧
      (W *ᵥ x + b) i ≤ outMid W b l u i + outRad W l u i :=
-- END SPEC
  by
    have key : (W *ᵥ x + b) i - outMid W b l u i = ∑ j, W i j * (x j - mid l u j) := by
      unfold outMid
      rw [Pi.add_apply, Pi.add_apply]
      simp only [Matrix.mulVec, dotProduct]
      simp only [mul_sub]
      simp only [sum_sub_distrib]
      ring
    have hle : |∑ j, W i j * (x j - mid l u j)| ≤ outRad W l u i := by
      have h1 : |∑ j, W i j * (x j - mid l u j)| ≤ ∑ j, |W i j * (x j - mid l u j)| :=
        abs_sum_le_sum_abs _ _
      have h2 : ∀ j, |W i j * (x j - mid l u j)| ≤ |W i j| * rad l u j := by
        intro j
        rw [abs_mul]
        have hj : |x j - mid l u j| ≤ rad l u j := by
          obtain ⟨hl, hu⟩ := hx j
          rw [abs_le]
          unfold mid rad
          constructor <;> linarith
        exact mul_le_mul_of_nonneg_left hj (abs_nonneg (W i j))
      have h3 := sum_le_sum (fun j (_ : j ∈ univ) => h2 j)
      unfold outRad
      -- WHY: `outRad` is a `*ᵥ` too; written as a sum, its terms are the right side of `h3`.
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
      linarith
    rw [abs_le] at hle
    constructor <;> linarith

/- SKELETON · ibpLayer_sound
  Use the theorem above.
  1. Take the two bounds of `affine_in_box W b l u x hx i` apart:                 R8
  2. Split the conjunction:                                              constructor
  3. Read through the definitions, each goal is `max a 0 ≤ max c 0` with a
     fact `a ≤ c`. `exact` unfolds `.1 i`, `.2 i` and `relu` by itself (W5),
     so no `unfold` is needed: `exact` the lemma in each goal                    R14
-/
-- BEGIN SPEC
theorem ibpLayer_sound {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (l u x : Fin n → ℝ) (hx : ∀ j, l j ≤ x j ∧ x j ≤ u j) (i : Fin m) :
    (ibpLayer W b l u).1 i ≤ relu ((W *ᵥ x + b) i) ∧
      relu ((W *ᵥ x + b) i) ≤ (ibpLayer W b l u).2 i :=
-- END SPEC
  by
    obtain ⟨h1, h2⟩ := affine_in_box W b l u x hx i
    -- WHY: no unfolding: `exact` reads `(ibpLayer W b l u).1 i` and `relu` as their bodies.
    constructor
    · exact max_le_max h1 le_rfl
    · exact max_le_max h2 le_rfl

/- SKELETON · ibpLayer_le
  Use the theorem above.
  1. The centre of the box is in the box. Prove it first:
       hm : ∀ j, l j ≤ mid l u j ∧ mid l u j ≤ u j
     `intro j`, open mid, then `constructor <;> linarith` with the
     hint `h j` closes both                                                  R1, R15
  2. Apply ibpLayer_sound at `x := mid l u` and take the result apart:            R8
  3. Chain the two bounds, then `exact` it                                       R16
-/
-- BEGIN SPEC
theorem ibpLayer_le {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (l u : Fin n → ℝ)
    (h : ∀ j, l j ≤ u j) (i : Fin m) : (ibpLayer W b l u).1 i ≤ (ibpLayer W b l u).2 i :=
-- END SPEC
  by
    have hm : ∀ j, l j ≤ mid l u j ∧ mid l u j ≤ u j := by
      intro j
      unfold mid
      constructor <;> linarith [h j]
    -- WHY: soundness at the centre of the box puts one relu value between the two bounds.
    obtain ⟨h1, h2⟩ := ibpLayer_sound W b l u (mid l u) hm i
    exact le_trans h1 h2

end M269

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Subtract the centre: `(W *ᵥ x + b) i - outMid W b l u i = ∑ j, W i j * (x j - mid l u j)`. Each
    `x j` is within `rad l u j` of `mid l u j`, so each term is at most `|W i j| * rad l u j` in
    absolute value, and those terms add up to exactly `outRad W l u i`. `relu` is monotone, so the
    bounds survive it. For `ibpLayer_le`, a box with `l ≤ u` contains its own centre.
H2. Identity: `unfold outMid`, `Pi.add_apply`, `simp only [Matrix.mulVec, dotProduct]`, `mul_sub`,
    `Finset.sum_sub_distrib`, `ring`. Bound: `Finset.abs_sum_le_sum_abs`, then termwise `abs_mul`,
    `abs_le` and `mul_le_mul_of_nonneg_left`, summed with `Finset.sum_le_sum`; `unfold outRad`,
    then `Matrix.map_apply` turns its entries into `|W i j|`. Through relu: `max_le_max h le_rfl`.
    Ordered: `ibpLayer_sound` at `mid l u`, then `le_trans`.
H3. `have h1 : |∑ j, W i j * (x j - mid l u j)| ≤ ∑ j, |W i j * (x j - mid l u j)| :=
    abs_sum_le_sum_abs _ _`; termwise: `intro j; rw [abs_mul]`, then
    `exact mul_le_mul_of_nonneg_left hj (abs_nonneg (W i j))` where `hj` comes from
    `obtain ⟨hl, hu⟩ := hx j; rw [abs_le]; unfold mid rad; constructor <;> linarith`; then
    `have h3 := sum_le_sum (fun j (_ : j ∈ univ) => h2 j)`, `unfold outRad`,
    `simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]`, `linarith`. Finally
    `rw [abs_le] at hle; constructor <;> linarith`.
    Sound: `obtain ⟨h1, h2⟩ := affine_in_box W b l u x hx i`, then `constructor` and
    `exact max_le_max h1 le_rfl` / `exact max_le_max h2 le_rfl`.
    Ordered: `obtain ⟨h1, h2⟩ := ibpLayer_sound W b l u (mid l u) hm i; exact le_trans h1 h2`.
-/
