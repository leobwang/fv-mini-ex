/- M380 | One translation-only ICP step does not increase the error | 15-20 min | ICP, complex plane, Finset sums, norm, centroid, completing the square, mathlib
GOAL
  ICP (iterative closest point) aligns a scan with a map by repeating "match, then align". The scan is `N`
  points `p i : ℂ`, the map is `M` points `q j : ℂ` (the plane is ℂ). `c i` is the index of the map point
  matched to `p i`, and `t : ℂ` is the current translation. The error is `err p q c t = ∑ i, ‖p i + t - q (c i)‖²`.
  `IsNearest p q t c'` says that `c'` matches every moved point `p i + t` to a closest map point.
  `align p q c'` is the mean of the offsets `q (c' i) - p i`: the new translation.
  Prove that (1) matching to nearest points does not increase the error; (2) after `align` the leftover
  vectors sum to 0; (3) any other translation costs exactly `N ‖t - align‖²` more; (4) one whole ICP step
  does not increase the error. Rotation, noise and how nearest points are found are left out, and nothing
  is said about reaching the best alignment.

GUIDE
  Entries R1–R20: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M380

-- BEGIN SPEC
/-- Sum of squared distances between the moved scan points `p i + t` and their matches `q (c i)`. -/
noncomputable def err {N M : ℕ} (p : Fin N → ℂ) (q : Fin M → ℂ) (c : Fin N → Fin M) (t : ℂ) : ℝ :=
  ∑ i, ‖p i + t - q (c i)‖ ^ 2

/-- `c` matches every moved scan point to a closest map point. -/
def IsNearest {N M : ℕ} (p : Fin N → ℂ) (q : Fin M → ℂ) (t : ℂ) (c : Fin N → Fin M) : Prop :=
  ∀ i j, ‖p i + t - q (c i)‖ ≤ ‖p i + t - q j‖

/-- The alignment step for the matches `c`: the mean offset from scan to map. -/
noncomputable def align {N M : ℕ} (p : Fin N → ℂ) (q : Fin M → ℂ) (c : Fin N → Fin M) : ℂ :=
  (∑ i, (q (c i) - p i)) / (N : ℂ)
-- END SPEC

/- SKELETON · err_match_le
  1. Unfold `err`; both sides are sums over the scan points:                    R2
  2. Compare the sums point by point:                                          R3
       the goal for one point `i` is
         ‖p i + t - q (c' i)‖ ^ 2 ≤ ‖p i + t - q (c i)‖ ^ 2
  3. Remove the squares (a norm is never negative):                            R4
  4. `c' i` is a closest match, and `c i` is one of the competitors:           R5
-/
-- BEGIN SPEC
theorem err_match_le {N M : ℕ} (p : Fin N → ℂ) (q : Fin M → ℂ) (c c' : Fin N → Fin M) (t : ℂ)
    (h : IsNearest p q t c') : err p q c' t ≤ err p q c t :=
-- END SPEC
  by
    simp only [err]
    apply Finset.sum_le_sum
    intro i _
    apply pow_le_pow_left₀ (norm_nonneg _)
    exact h i (c i)

/- SKELETON · sum_residual_align
  1. The denominator is not zero, `hN' : (N : ℂ) ≠ 0`:                          R1, R6
  2. Regroup each term so that the constant `align p q c` stands alone:        R1
       hr : ∀ i, p i + align p q c - q (c i) = align p q c - (q (c i) - p i)
       proof: intro i, then `ring`
     and use `hr` inside the sum:                                              R7
  3. Split the sum; the constant part becomes `N` copies:                      R8 → R9
       now the goal is
         ↑N * align p q c - ∑ x, (q (c x) - p x) = 0
  4. Unfold `align`, cancel `N` with `hN'`, and subtract:                       rw [align], R10, R11
-/
-- BEGIN SPEC
theorem sum_residual_align {N M : ℕ} (hN : 0 < N) (p : Fin N → ℂ) (q : Fin M → ℂ)
    (c : Fin N → Fin M) : ∑ i, (p i + align p q c - q (c i)) = 0 :=
-- END SPEC
  by
    have hN' : (N : ℂ) ≠ 0 := by
      rw [Nat.cast_ne_zero]
      exact hN.ne'
    have hr : ∀ i, p i + align p q c - q (c i) = align p q c - (q (c i) - p i) := by
      intro i
      ring
    -- WHY: `simp only`, because `rw` cannot rewrite under the bound `i` of the sum.
    simp only [hr]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [align, mul_div_cancel₀ _ hN', sub_self]

/- SKELETON · err_eq_align_add
  1. Name the previous theorem for this `c`:                                   R1
       hs : ∑ i, (p i + align p q c - q (c i)) = 0
  2. Expand one square around `align p q c`:                                   R1
       hsq : ∀ i, ‖p i + t - q (c i)‖ ^ 2 = ‖p i + align p q c - q (c i)‖ ^ 2
               + ‖t - align p q c‖ ^ 2
               + 2 * ((p i + align p q c - q (c i)) * (starRingEnd ℂ) (t - align p q c)).re
       proof: intro i, then
         h1 : p i + t - q (c i) = (p i + align p q c - q (c i)) + (t - align p q c)
         by `ring`, then rw [h1], R12 (three squares), R13
  3. Unfold `err` and use `hsq` inside the sum:                                R2 with R7
  4. Split into three sums; the middle one is constant:                        R14, R14 → R9
  5. In the third sum, move `2`, then `re`, then the constant factor out:       R15 → R16 → R17
       now the left side is
         ∑ x, ‖p x + align p q c - q (c x)‖ ^ 2 + ↑N * ‖t - align p q c‖ ^ 2 +
           2 * ((∑ i, (p i + align p q c - q (c i))) * (starRingEnd ℂ) (t - align p q c)).re
  6. That inner sum is 0, so the cross term disappears:                        rw [hs], R18
-/
-- BEGIN SPEC
theorem err_eq_align_add {N M : ℕ} (hN : 0 < N) (p : Fin N → ℂ) (q : Fin M → ℂ)
    (c : Fin N → Fin M) (t : ℂ) :
    err p q c t = err p q c (align p q c) + (N : ℝ) * ‖t - align p q c‖ ^ 2 :=
-- END SPEC
  by
    have hs := sum_residual_align hN p q c
    have hsq : ∀ i, ‖p i + t - q (c i)‖ ^ 2 = ‖p i + align p q c - q (c i)‖ ^ 2
        + ‖t - align p q c‖ ^ 2
        + 2 * ((p i + align p q c - q (c i)) * (starRingEnd ℂ) (t - align p q c)).re := by
      intro i
      have h1 : p i + t - q (c i) = (p i + align p q c - q (c i)) + (t - align p q c) := by ring
      rw [h1, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_add]
    simp only [err, hsq]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.mul_sum, ← Complex.re_sum, ← Finset.sum_mul]
    rw [hs, zero_mul, Complex.zero_re, mul_zero, add_zero]

/- SKELETON · icp_step_le
  1. Match, with the translation `t` fixed: the first theorem.                  R1
       h1 : err p q c' t ≤ err p q c t
  2. Align, with the matches `c'` fixed: the third theorem, for `c'`.           R1
       h2 : err p q c' t = err p q c' (align p q c') + ↑N * ‖t - align p q c'‖ ^ 2
  3. The extra term is not negative:                                           R1, R19
       h3 : 0 ≤ (N : ℝ) * ‖t - align p q c'‖ ^ 2
  4. Combine the three facts:                                                  R20
-/
-- BEGIN SPEC
theorem icp_step_le {N M : ℕ} (hN : 0 < N) (p : Fin N → ℂ) (q : Fin M → ℂ)
    (c c' : Fin N → Fin M) (t : ℂ) (h : IsNearest p q t c') :
    err p q c' (align p q c') ≤ err p q c t :=
-- END SPEC
  by
    have h1 := err_match_le p q c c' t h
    have h2 := err_eq_align_add hN p q c' t
    have h3 : 0 ≤ (N : ℝ) * ‖t - align p q c'‖ ^ 2 := by positivity
    linarith

end M380

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. An ICP step is two moves, and each has its own reason. Matching improves every term of the sum, so compare
    term by term (R3). Aligning improves only the total: expand each square around the mean and look at
    what the cross terms add up to (R13, then `sum_residual_align`).
H2. `sum_residual_align`: write each term as `align p q c - (q (c i) - p i)`, so that the sum is
    `N * align - ∑ (…)` (R7–R9), and `N * (S / N) = S` (R10). `err_eq_align_add`: with
    `z = p i + align p q c - q (c i)` and `w = t - align p q c`, use `‖z + w‖² = ‖z‖² + ‖w‖² + 2 re(z * conj w)`.
    `w` does not depend on `i`, so it leaves the sum (R15–R17). Last theorem: chain the first and third.
H3. After `simp only [err, hsq]`:
    `rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,`
    `nsmul_eq_mul, ← Finset.mul_sum, ← Complex.re_sum, ← Finset.sum_mul, hs]`, then R18.
    Last theorem: `have h1 := err_match_le p q c c' t h`, `have h2 := err_eq_align_add hN p q c' t`,
    `have h3 : 0 ≤ (N : ℝ) * ‖t - align p q c'‖ ^ 2 := by positivity`, then `linarith`.
-/
