/- H219 | Closed-form 2-D rigid registration (Kabsch in the plane) | 1-1.5 h | point-set registration, Kabsch, ICP, complex plane, unit complex rotation, centroid, completing the square, Finset sums, normSq, split_ifs, mathlib
GOAL
  Registration finds the rotation and translation that best move the scan points `p i` onto their partners
  `q i`, for `i : Fin N` (the partners are given). The plane is ℂ: a rotation is multiplication by `u : ℂ`
  with `‖u‖ = 1`, and a translation adds `t : ℂ`. The error is `err p q u t = ∑ i, ‖u * p i + t - q i‖²`.
  `mean x` is the centroid of the points `x i`, and `ctr x i = x i - mean x` is the centred point.
  `corr p q = ∑ i, ctr p i * conj (ctr q i)`, where `conj` is the complex conjugate (in Lean `starRingEnd ℂ`).
  The closed form is `uOpt = conj corr / ‖corr‖` (or 1 if `corr = 0`) and `tOpt = mean q - uOpt * mean p`.
  Prove that (1) the error at `(uOpt, tOpt)` is `∑ ‖ctr p i‖² + ∑ ‖ctr q i‖² - 2 ‖corr‖`; (2) `uOpt` is a rotation,
  and no rotation and translation give a smaller error. In particular (`u = 1`, `t = 0`) the alignment step of ICP
  (iterative closest point) never increases the error for fixed partners. Finding the partners, reflections,
  scaling, noise and floats are left out.

GUIDE
  Entries R1–R32: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace H219

-- BEGIN SPEC
/-- The centroid of the points `x i`. -/
noncomputable def mean {N : ℕ} (x : Fin N → ℂ) : ℂ := (∑ i, x i) / (N : ℂ)

/-- The point `x i` seen from the centroid. -/
noncomputable def ctr {N : ℕ} (x : Fin N → ℂ) (i : Fin N) : ℂ := x i - mean x

/-- Sum of squared distances between the moved points `u * p i + t` and their partners `q i`. -/
noncomputable def err {N : ℕ} (p q : Fin N → ℂ) (u t : ℂ) : ℝ := ∑ i, ‖u * p i + t - q i‖ ^ 2

/-- The correlation of the two centred point sets. -/
noncomputable def corr {N : ℕ} (p q : Fin N → ℂ) : ℂ := ∑ i, ctr p i * (starRingEnd ℂ) (ctr q i)

/-- The closed-form rotation. -/
noncomputable def uOpt {N : ℕ} (p q : Fin N → ℂ) : ℂ :=
  if corr p q = 0 then 1 else (starRingEnd ℂ) (corr p q) / (‖corr p q‖ : ℂ)

/-- The closed-form translation: it moves the rotated centroid of `p` onto the centroid of `q`. -/
noncomputable def tOpt {N : ℕ} (p q : Fin N → ℂ) : ℂ := mean q - uOpt p q * mean p
-- END SPEC

/- SKELETON · norm_uOpt   (milestone 1; both theorems use it)
  1. Unfold `uOpt` and split its `if`; `h` is the condition of the branch:      R1 → R2
  2. Branch `corr p q = 0`:  ⊢ ‖1‖ = 1                                          R7
  3. Branch `¬corr p q = 0`: norm of the quotient, then of its two parts:       R3 → R4 → R5
       ⊢ ‖corr p q‖ / ‖corr p q‖ = 1
     The denominator is not zero, because of `h`:                               R6
-/
-- MILESTONE (optional: change or delete)
-- the closed form is a rotation
theorem norm_uOpt {N : ℕ} (p q : Fin N → ℂ) : ‖uOpt p q‖ = 1 := by
  rw [uOpt]
  split_ifs with h
  · exact norm_one
  · rw [norm_div, Complex.norm_conj, Complex.norm_real, norm_norm]
    exact div_self (norm_ne_zero_iff.mpr h)

/- SKELETON · sum_ctr   (milestone 2; milestone 3 uses it)
  1. hN' : (N : ℂ) ≠ 0                                                          R8
  2. Unfold `ctr` under the sum, split the sum, count the constant part:        R9 → R10 → R11
       ⊢ ∑ x_1, x x_1 - ↑N * mean x = 0
  3. Unfold `mean`, cancel `N`, subtract:                                       R1 → R12 → R13
-/
-- MILESTONE (optional: change or delete)
-- the centred points sum to zero
theorem sum_ctr {N : ℕ} (hN : 0 < N) (x : Fin N → ℂ) : ∑ i, ctr x i = 0 := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp only [ctr]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mean, mul_div_cancel₀ _ hN', sub_self]

/- SKELETON · err_split   (milestone 3; uses milestone 2)
  1. h0 : ∑ i, (u * ctr p i - ctr q i) = 0
       split the sum, pull `u` out:                                             R10 → R14
       milestone 2 for `p` and for `q`:                                         rw [sum_ctr hN, sum_ctr hN]
       ⊢ u * 0 - 0 = 0                                                          `mul_zero` (R17) → R13
  2. Expand one term. It is a vector with sum 0 (step 1) plus a constant:
       hsq : ∀ i, ‖u * p i + t - q i‖ ^ 2 = ‖u * ctr p i - ctr q i‖ ^ 2
               + ‖u * mean p + t - mean q‖ ^ 2
               + 2 * ((u * ctr p i - ctr q i) * (starRingEnd ℂ) (u * mean p + t - mean q)).re
       proof: intro i, then
         h1 : u * p i + t - q i = (u * ctr p i - ctr q i) + (u * mean p + t - mean q)
         by unfolding `ctr` and `ring`; then rw [h1]                            R9, R28
         and the square of a sum                                                R18 (three times) → R19
  3. Unfold `err`, use `hsq` under the sum:                                     R9
  4. Three sums; the middle one is constant:                                    R10 (twice) → R11
  5. Pull everything constant out of the third, until `h0` applies (W1):        R14 → R16 → R15, rw [h0], R17
-/
-- MILESTONE (optional: change or delete)
-- error = error of the centred points + N times the squared offset of the two centroids
theorem err_split {N : ℕ} (hN : 0 < N) (p q : Fin N → ℂ) (u t : ℂ) :
    err p q u t = ∑ i, ‖u * ctr p i - ctr q i‖ ^ 2 + N * ‖u * mean p + t - mean q‖ ^ 2 := by
  have h0 : ∑ i, (u * ctr p i - ctr q i) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_ctr hN, sum_ctr hN, mul_zero, sub_self]
  have hsq : ∀ i, ‖u * p i + t - q i‖ ^ 2 = ‖u * ctr p i - ctr q i‖ ^ 2
      + ‖u * mean p + t - mean q‖ ^ 2
      + 2 * ((u * ctr p i - ctr q i) * (starRingEnd ℂ) (u * mean p + t - mean q)).re := by
    intro i
    have h1 : u * p i + t - q i = (u * ctr p i - ctr q i) + (u * mean p + t - mean q) := by
      simp only [ctr]
      ring
    rw [h1, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_add]
  -- WHY: `simp only`, because `rw` cannot rewrite under the bound `i` of the sum.
  simp only [err, hsq]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.mul_sum, ← Complex.re_sum, ← Finset.sum_mul, h0]
  rw [zero_mul, Complex.zero_re, mul_zero, add_zero]

/- SKELETON · sum_sq_rot   (milestone 4; independent of 1–3)
  1. Expand one term; the rotation `u` does not change `‖ctr p i‖` (W2):
       hsq : ∀ i, ‖u * ctr p i - ctr q i‖ ^ 2 = ‖ctr p i‖ ^ 2 + ‖ctr q i‖ ^ 2
               - 2 * (u * (ctr p i * (starRingEnd ℂ) (ctr q i))).re
       proof: intro i, then                                                     R18 → R20 → R18 (`←`, twice)
         ‖u * ctr p i‖ becomes ‖ctr p i‖, then regroup the cross term           R3, rw [hu, one_mul], R21
  2. Use `hsq` under the sum and split it:                                      R9 → R10 (`-`, then `+`)
  3. Pull `2`, the real part and `u` out of the last sum:                       R14 → R16 → R14
     What is left in the sum is the body of `corr`; fold it:                    R22
-/
-- MILESTONE (optional: change or delete)
-- for a rotation, only the last term depends on `u`
theorem sum_sq_rot {N : ℕ} (p q : Fin N → ℂ) (u : ℂ) (hu : ‖u‖ = 1) :
    ∑ i, ‖u * ctr p i - ctr q i‖ ^ 2
      = ∑ i, ‖ctr p i‖ ^ 2 + ∑ i, ‖ctr q i‖ ^ 2 - 2 * (u * corr p q).re := by
  have hsq : ∀ i, ‖u * ctr p i - ctr q i‖ ^ 2 = ‖ctr p i‖ ^ 2 + ‖ctr q i‖ ^ 2
      - 2 * (u * (ctr p i * (starRingEnd ℂ) (ctr q i))).re := by
    intro i
    rw [Complex.sq_norm, Complex.normSq_sub, ← Complex.sq_norm, ← Complex.sq_norm]
    rw [norm_mul, hu, one_mul, mul_assoc]
  simp only [hsq]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [← Finset.mul_sum, ← Complex.re_sum, ← Finset.mul_sum, ← corr]

/- SKELETON · uOpt_mul_corr   (milestone 5; independent of 1–4)
  1. Unfold `uOpt` and split its `if`:                                          R1 → R2
  2. Branch `corr p q = 0`: put 0 for `corr p q`, then simplify both sides:     rw [h]
       ⊢ (1 * 0).re = ‖0‖                                                       `mul_zero`, `Complex.zero_re` (R17) → R7
  3. Branch `¬corr p q = 0`:
       h' : (‖corr p q‖ : ℂ) ≠ 0                                                R23, R6
     One fraction with a square above the bar, then cancel (W3):                R24 → R25 → R26
       ⊢ (↑‖corr p q‖).re = ‖corr p q‖                                          R27
-/
-- MILESTONE (optional: change or delete)
-- the closed-form rotation turns `corr p q` onto the positive real axis
theorem uOpt_mul_corr {N : ℕ} (p q : Fin N → ℂ) : (uOpt p q * corr p q).re = ‖corr p q‖ := by
  rw [uOpt]
  split_ifs with h
  · rw [h, mul_zero, Complex.zero_re, norm_zero]
  · have h' : (‖corr p q‖ : ℂ) ≠ 0 := by
      rw [Complex.ofReal_ne_zero, norm_ne_zero_iff]
      exact h
    rw [div_mul_eq_mul_div, Complex.conj_mul', sq, mul_div_cancel_left₀ _ h', Complex.ofReal_re]

/- SKELETON · err_opt_eq
  Uses milestones 1, 3, 4 and 5.
  1. The closed-form translation removes the offset of the centroids:           R1, R28
       h0 : uOpt p q * mean p + tOpt p q - mean q = 0
  2. Milestone 3, then `h0`, then the norm of 0:                                rw [err_split hN, h0], R7
  3. Milestone 4 for `u = uOpt p q` (milestone 1 is its hypothesis), then 5:    rw [sum_sq_rot p q _ (norm_uOpt p q), …]
       ⊢ ∑ i, ‖ctr p i‖ ^ 2 + ∑ i, ‖ctr q i‖ ^ 2 - 2 * ‖corr p q‖ + ↑N * 0 ^ 2 =
           ∑ i, ‖ctr p i‖ ^ 2 + ∑ i, ‖ctr q i‖ ^ 2 - 2 * ‖corr p q‖
  4. Finish the numbers:                                                        R28
-/
-- BEGIN SPEC
theorem err_opt_eq {N : ℕ} (hN : 0 < N) (p q : Fin N → ℂ) :
    err p q (uOpt p q) (tOpt p q)
      = ∑ i, ‖ctr p i‖ ^ 2 + ∑ i, ‖ctr q i‖ ^ 2 - 2 * ‖corr p q‖ :=
-- END SPEC
  by
    have h0 : uOpt p q * mean p + tOpt p q - mean q = 0 := by
      rw [tOpt]
      ring
    rw [err_split hN, h0, norm_zero, sum_sq_rot p q _ (norm_uOpt p q), uOpt_mul_corr]
    ring

/- SKELETON · opt_optimal
  Uses the previous theorem and milestones 1, 3 and 4.
  1. Split the `∧`; the first half is milestone 1. Then intro u t hu.
  2. Left side: the previous theorem. Right side: milestone 3, then 4:          rw [err_opt_eq hN, …]
       ⊢ ∑ i, ‖ctr p i‖ ^ 2 + ∑ i, ‖ctr q i‖ ^ 2 - 2 * ‖corr p q‖ ≤
           ∑ i, ‖ctr p i‖ ^ 2 + ∑ i, ‖ctr q i‖ ^ 2 - 2 * (u * corr p q).re +
             ↑N * ‖u * mean p + t - mean q‖ ^ 2
  3. Compare what differs. No rotation of `corr p q` has a real part above its norm:
       h1 : (u * corr p q).re ≤ ‖corr p q‖                                      R29 → R30
       h2 : 0 ≤ (N : ℝ) * ‖u * mean p + t - mean q‖ ^ 2                         R31
  4. Combine:                                                                   R32
-/
-- BEGIN SPEC
theorem opt_optimal {N : ℕ} (hN : 0 < N) (p q : Fin N → ℂ) :
    ‖uOpt p q‖ = 1 ∧
      ∀ u t : ℂ, ‖u‖ = 1 → err p q (uOpt p q) (tOpt p q) ≤ err p q u t :=
-- END SPEC
  by
    refine ⟨norm_uOpt p q, ?_⟩
    intro u t hu
    rw [err_opt_eq hN, err_split hN, sum_sq_rot p q u hu]
    have h1 := Complex.re_le_norm (u * corr p q)
    rw [norm_mul, hu, one_mul] at h1
    have h2 : 0 ≤ (N : ℝ) * ‖u * mean p + t - mean q‖ ^ 2 := by positivity
    linarith

end H219

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Two choices have to be made, and they separate. After centring, `t` occurs only in the offset of the two
    centroids, and `tOpt` makes that offset 0. Then `u` occurs only in `-2 * (u * corr p q).re`: rotate
    `corr p q` until it points along the positive real axis.
H2. Milestone 1 (R1–R7): one goal per branch of the `if`. Milestone 2 (R8–R13): a sum minus `N` copies of its
    mean. Milestone 3: `‖z + w‖² = ‖z‖² + ‖w‖² + 2 re(z * conj w)` (R18, R19) with `z` centred and `w` constant, so
    the cross terms add up to 0 (W1). Milestone 4: the same for a difference (R20), and `‖u * z‖ = ‖z‖` (R3);
    nothing cancels, the cross terms add up to `corr`. Milestone 5 (R23–R27): `conj w * w = ‖w‖²`. The theorems:
    rewrite the error with milestones 3 and 4. Then 5 gives the value, and `re z ≤ ‖z‖` (R29) the comparison.
H3. Milestone 3 ends with `simp only [err, hsq]` and
      `rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,`
      `nsmul_eq_mul, ← Finset.mul_sum, ← Complex.re_sum, ← Finset.sum_mul, h0]`, then R17.
    Milestone 4, one term: `rw [Complex.sq_norm, Complex.normSq_sub, ← Complex.sq_norm, ← Complex.sq_norm]`,
      then `rw [norm_mul, hu, one_mul, mul_assoc]`.
    Milestone 5, second branch: `rw [div_mul_eq_mul_div, Complex.conj_mul', sq, mul_div_cancel_left₀ _ h']`.
    `err_opt_eq`: the key fact is `h0 : uOpt p q * mean p + tOpt p q - mean q = 0`. It removes the term of
      `err_split` that contains `t`; `uOpt_mul_corr` then gives the value of the last term of `sum_sq_rot`.
    `opt_optimal`: the key fact is `(u * corr p q).re ≤ ‖corr p q‖`, from `Complex.re_le_norm (u * corr p q)`
      (R29, R30). The other difference, the centroid term of `err_split`, is only ever added.
-/
