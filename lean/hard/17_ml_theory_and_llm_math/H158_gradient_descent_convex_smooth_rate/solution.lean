/- H158 | Gradient descent on a convex smooth loss: an O(1/k) rate | 1-1.5 h | gradient descent, convexity, L-smoothness, inner product space, real_inner_smul_right, norm_sub_sq_real, field_simp, linarith, induction, Finset.sum_range_succ, Antitone, Finset.card_nsmul_le_sum, le_div_iff₀, mathlib
GOAL
  On a real inner product space `E` (inner product `⟪u, v⟫_ℝ`, norm `‖u‖`), a loss `f : E → ℝ` with gradient
  oracle `g : E → E` and `0 < L` is convex (`f x + ⟪g x, y - x⟫_ℝ ≤ f y`) and L-smooth (`f y ≤ f x +
  ⟪g x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2`). `gd g L x0 k` is `x0` after `k` steps `x ↦ x - (1 / L) • g x`.
  Prove `f (gd g L x0 k) - f xstar ≤ L * ‖x0 - xstar‖ ^ 2 / (2 * k)` for every `xstar` and `k > 0` (over ℝ).

GUIDE
  Entries R1–R26: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

open Finset
open scoped InnerProductSpace

namespace H158

-- BEGIN SPEC
noncomputable def gd {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g : E → E) (L : ℝ) (x0 : E) : ℕ → E
  | 0 => x0
  | k + 1 => gd g L x0 k - (1 / L) • g (gd g L x0 k)
-- END SPEC

/- SKELETON · sufficient_decrease  (MILESTONE: prove it FIRST; used by one_step and values_antitone)
  Below, y is the step `x - (1 / L) • g x`.
  1. Smoothness at the pair (x, y):                                          R1
       h : f y ≤ f x + ⟪g x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2
  2. In h: `y - x` → `-((1 / L) • g x)`, then pull `-` and `1 / L` out of the
     inner product and the norm (`rw [...] at h`, one list)                  R2 → R3 → R4 → R5 → R6 → R7
  3. In h: `‖1 / L‖` → `1 / L` (the side goal `0 < 1 / L` by R10)            R8 → R9, R10
     h is now  f y ≤ f x + -(1 / L * ‖g x‖ ^ 2) + L / 2 * (1 / L * ‖g x‖) ^ 2
  4. The scalar identity, proved with `field_simp` then `ring`:              R11
       e : L / 2 * (1 / L * ‖g x‖) ^ 2 = 1 / L * ‖g x‖ ^ 2 - ‖g x‖ ^ 2 / (2 * L)
  5. h and e add up to the goal: finish with `linarith`                      R12
-/
-- MILESTONE (optional: change or delete)
theorem sufficient_decrease {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (g : E → E) (L : ℝ) (x : E) (hL : 0 < L)
    (hsmooth : ∀ x y, f y ≤ f x + ⟪g x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2) :
    f (x - (1 / L) • g x) ≤ f x - ‖g x‖ ^ 2 / (2 * L) := by
  have h := hsmooth x (x - (1 / L) • g x)
  rw [sub_sub_cancel_left, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    norm_neg, norm_smul] at h
  rw [Real.norm_eq_abs, abs_of_pos (by positivity)] at h
  have e : L / 2 * (1 / L * ‖g x‖) ^ 2 = 1 / L * ‖g x‖ ^ 2 - ‖g x‖ ^ 2 / (2 * L) := by
    field_simp
    ring
  linarith

/- SKELETON · one_step  (MILESTONE: uses sufficient_decrease; used by telescope)
  Below, y is `x - (1 / L) • g x` and D is `x - xstar`.
  1. The milestone above at x:                                               R1
       h1 : f y ≤ f x - ‖g x‖ ^ 2 / (2 * L)
  2. Convexity at the pair (x, xstar):                                       R1
       h2 : f x + ⟪g x, xstar - x⟫_ℝ ≤ f xstar
  3. In h2: `xstar - x` → `-D`, pull out `-`, swap the inner product         R13 → R3 → R14
       h2 : f x + -⟪D, g x⟫_ℝ ≤ f xstar
  4. In the goal: `y - xstar` → `D - (1 / L) • g x`, expand its square
     (name D, or R16 expands the wrong square), pull `1 / L` out of the
     inner product and the norm                                              R15 → R16 → R4 → R7 → R8 → R9
  5. The scalar identity for the right side, by `field_simp` then `ring`:    R11
       e : L / 2 * (‖D‖ ^ 2 - (‖D‖ ^ 2 - 2 * (1 / L * ⟪D, g x⟫_ℝ) + (1 / L * ‖g x‖) ^ 2))
             = ⟪D, g x⟫_ℝ - ‖g x‖ ^ 2 / (2 * L)
  6. h1, h2 and e add up to the goal: finish with `linarith`                 R12
-/
-- MILESTONE (optional: change or delete)
theorem one_step {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (g : E → E) (L : ℝ) (x xstar : E) (hL : 0 < L)
    (hconv : ∀ x y, f x + ⟪g x, y - x⟫_ℝ ≤ f y)
    (hsmooth : ∀ x y, f y ≤ f x + ⟪g x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2) :
    f (x - (1 / L) • g x) - f xstar ≤
      L / 2 * (‖x - xstar‖ ^ 2 - ‖x - (1 / L) • g x - xstar‖ ^ 2) := by
  have h1 := sufficient_decrease f g L x hL hsmooth
  have h2 := hconv x xstar
  rw [← neg_sub, inner_neg_right, real_inner_comm] at h2
  -- WHY: name `x - xstar`; a bare `norm_sub_sq_real` expands the first square, `‖x - xstar‖ ^ 2`.
  rw [sub_right_comm, norm_sub_sq_real (x - xstar), real_inner_smul_right, norm_smul,
    Real.norm_eq_abs, abs_of_pos (by positivity)]
  have e : L / 2 * (‖x - xstar‖ ^ 2 - (‖x - xstar‖ ^ 2 - 2 * (1 / L * ⟪x - xstar, g x⟫_ℝ) +
      (1 / L * ‖g x‖) ^ 2)) = ⟪x - xstar, g x⟫_ℝ - ‖g x‖ ^ 2 / (2 * L) := by
    field_simp
    ring
  linarith

/- SKELETON · telescope  (MILESTONE: uses one_step; used by gd_rate_one_over_k)
  1. Induction on k:                                                         R17
  2. k = 0: the empty sum is 0 and `gd g L x0 0` is `x0`; `simp [gd]` closes it  R18
  3. k + 1: split off the last term of the sum                               R19
  4. one_step at `gd g L x0 k`, stated with `gd g L x0 (k + 1)` in place of
     the step it unfolds to (Lean accepts it as is):                         R20
       h : f (gd g L x0 (k + 1)) - f xstar ≤
             L / 2 * (‖gd g L x0 k - xstar‖ ^ 2 - ‖gd g L x0 (k + 1) - xstar‖ ^ 2)
  5. ih and h add up to the goal: finish with `linarith`                     R12
-/
-- MILESTONE (optional: change or delete)
theorem telescope {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (g : E → E) (L : ℝ) (x0 xstar : E) (k : ℕ) (hL : 0 < L)
    (hconv : ∀ x y, f x + ⟪g x, y - x⟫_ℝ ≤ f y)
    (hsmooth : ∀ x y, f y ≤ f x + ⟪g x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2) :
    ∑ i ∈ range k, (f (gd g L x0 (i + 1)) - f xstar) ≤
      L / 2 * (‖x0 - xstar‖ ^ 2 - ‖gd g L x0 k - xstar‖ ^ 2) := by
  induction k with
  | zero => simp [gd]
  | succ k ih =>
    rw [sum_range_succ]
    -- WHY: `gd g L x0 (k + 1)` unfolds to the step, so one_step's type matches this one.
    have h : f (gd g L x0 (k + 1)) - f xstar ≤
        L / 2 * (‖gd g L x0 k - xstar‖ ^ 2 - ‖gd g L x0 (k + 1) - xstar‖ ^ 2) :=
      one_step f g L (gd g L x0 k) xstar hL hconv hsmooth
    linarith

/- SKELETON · values_antitone  (MILESTONE: uses sufficient_decrease; used by last_le_average)
  1. Antitone on ℕ → one step at a time, then `intro i`                      R21
       ⊢ f (gd g L x0 (i + 1)) ≤ f (gd g L x0 i)
  2. sufficient_decrease at `gd g L x0 i`, stated with `gd g L x0 (i + 1)`   R20
  3. The decrease is ≥ 0, by positivity:                                     R10
       h0 : 0 ≤ ‖g (gd g L x0 i)‖ ^ 2 / (2 * L)
  4. Finish with `linarith`                                                  R12
-/
-- MILESTONE (optional: change or delete)
theorem values_antitone {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (g : E → E) (L : ℝ) (x0 : E) (hL : 0 < L)
    (hsmooth : ∀ x y, f y ≤ f x + ⟪g x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2) :
    Antitone (fun i => f (gd g L x0 i)) := by
  apply antitone_nat_of_succ_le
  intro i
  have h : f (gd g L x0 (i + 1)) ≤ f (gd g L x0 i) - ‖g (gd g L x0 i)‖ ^ 2 / (2 * L) :=
    sufficient_decrease f g L (gd g L x0 i) hL hsmooth
  have h0 : 0 ≤ ‖g (gd g L x0 i)‖ ^ 2 / (2 * L) := by positivity
  linarith

/- SKELETON · last_le_average  (MILESTONE: uses values_antitone; used by gd_rate_one_over_k)
  1. The milestone above:                                                    R1
       hanti : Antitone fun i => f (gd g L x0 i)
  2. Every term of the sum is at least the last value. Prove it first:
       hterm : ∀ i ∈ range k, f (gd g L x0 k) - f xstar ≤ f (gd g L x0 (i + 1)) - f xstar
     intro i hi, turn hi into `i < k`, apply hanti to it (stating the type
       `f (gd g L x0 k) ≤ f (gd g L x0 (i + 1))` is optional, for readability), finish with
     `linarith`                                                              R22 → R23, R12
  3. k copies of the smallest term are at most the sum                       R24
  4. In that fact: `#(range k) • c` → `↑k * c`, then `exact` it              R25
-/
-- MILESTONE (optional: change or delete)
theorem last_le_average {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (g : E → E) (L : ℝ) (x0 xstar : E) (k : ℕ) (hL : 0 < L)
    (hsmooth : ∀ x y, f y ≤ f x + ⟪g x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2) :
    (k : ℝ) * (f (gd g L x0 k) - f xstar) ≤ ∑ i ∈ range k, (f (gd g L x0 (i + 1)) - f xstar) := by
  have hanti := values_antitone f g L x0 hL hsmooth
  have hterm : ∀ i ∈ range k, f (gd g L x0 k) - f xstar ≤ f (gd g L x0 (i + 1)) - f xstar := by
    intro i hi
    rw [mem_range] at hi
    have h : f (gd g L x0 k) ≤ f (gd g L x0 (i + 1)) := hanti hi
    linarith
  have h := card_nsmul_le_sum (range k) (fun i => f (gd g L x0 (i + 1)) - f xstar) _ hterm
  rw [card_range, nsmul_eq_mul] at h
  exact h

/- SKELETON · gd_rate_one_over_k
  Use the milestones telescope and last_le_average.
  1. Both milestones at this x0, xstar, k:                                   R1
       h1 : ∑ … ≤ L / 2 * (‖x0 - xstar‖ ^ 2 - ‖gd g L x0 k - xstar‖ ^ 2)
       h2 : ↑k * (f (gd g L x0 k) - f xstar) ≤ ∑ …
  2. The term dropped from h1 is ≥ 0. Write it as a product with L, the
     way h1 expands, so `linarith` can match it:                             R10
       h3 : 0 ≤ L * ‖gd g L x0 k - xstar‖ ^ 2
  3. Clear the denominator `2 * ↑k` (it is > 0 by R10, which uses hk)        R26, R10
  4. Finish with `linarith`                                                  R12
-/
-- BEGIN SPEC
theorem gd_rate_one_over_k {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (g : E → E) (L : ℝ) (x0 xstar : E) (k : ℕ) (hL : 0 < L)
    (hconv : ∀ x y, f x + ⟪g x, y - x⟫_ℝ ≤ f y)
    (hsmooth : ∀ x y, f y ≤ f x + ⟪g x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2) (hk : 0 < k) :
    f (gd g L x0 k) - f xstar ≤ L * ‖x0 - xstar‖ ^ 2 / (2 * k) :=
-- END SPEC
  by
    have h1 := telescope f g L x0 xstar k hL hconv hsmooth
    have h2 := last_le_average f g L x0 xstar k hL hsmooth
    -- WHY: `L * ‖…‖ ^ 2`, not `‖…‖ ^ 2`: linarith treats the product as one unknown.
    have h3 : 0 ≤ L * ‖gd g L x0 k - xstar‖ ^ 2 := by positivity
    rw [le_div_iff₀ (by positivity)]
    linarith

end H158

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The classical proof in four lines. A step `y = x - (1/L) g` lowers f by at least `‖g‖² / (2L)`
    (smoothness at y). Adding convexity at xstar turns that into `f y - f* ≤ L/2 (‖x - x*‖² - ‖y - x*‖²)`.
    Summing over the first k steps telescopes to `≤ L/2 ‖x0 - x*‖²`. The values decrease, so the last
    one is at most the average: `k (f (gd k) - f*) ≤` the sum.
H2. Inner-product algebra is `rw` with `sub_sub_cancel_left`, `inner_neg_right`, `real_inner_smul_right`,
    `real_inner_self_eq_norm_sq`, `norm_neg`, `norm_smul`, `Real.norm_eq_abs`, `abs_of_pos`; expand
    `‖D - c • v‖ ^ 2` with `norm_sub_sq_real D` after `sub_right_comm`. The leftover scalar identity is
    `field_simp; ring`, and `linarith` combines it with the inequalities. Telescope by `induction k`
    with `Finset.sum_range_succ`; monotonicity from `antitone_nat_of_succ_le`; the average bound from
    `Finset.card_nsmul_le_sum`; the final division with `le_div_iff₀`.
H3. sufficient_decrease: `have h := hsmooth x (x - (1 / L) • g x)`, then
    `rw [sub_sub_cancel_left, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)] at h`.
    one_step: `rw [← neg_sub, inner_neg_right, real_inner_comm] at h2` and
    `rw [sub_right_comm, norm_sub_sq_real (x - xstar), real_inner_smul_right, norm_smul,
    Real.norm_eq_abs, abs_of_pos (by positivity)]`. telescope, case succ: `rw [sum_range_succ]` and
    `have h : f (gd g L x0 (k + 1)) - f xstar ≤ … := one_step f g L (gd g L x0 k) xstar hL hconv hsmooth`.
    last_le_average: `have h := card_nsmul_le_sum (range k) (fun i => f (gd g L x0 (i + 1)) - f xstar)
    _ hterm`, then `rw [card_range, nsmul_eq_mul] at h`. Main: `rw [le_div_iff₀ (by positivity)]`.
-/
