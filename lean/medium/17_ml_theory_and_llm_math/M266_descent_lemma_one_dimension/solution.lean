/- M266 | The descent lemma from a Lipschitz derivative | 20 min | descent lemma, L-smoothness, gradient step, HasDerivAt, monotoneOn_of_hasDerivWithinAt_nonneg, interior_Ici, abs_of_pos, field_simp, mathlib
GOAL
  `f f' : ℝ → ℝ` with `f' u` the derivative of `f` at `u` (`HasDerivAt f (f' u) u`), and `f'`
  L-Lipschitz: `|f' u - f' v| ≤ L * |u - v|` (all over ℝ). Prove the descent lemma
  `f y ≤ f x + f' x * (y - x) + L / 2 * (y - x) ^ 2`, and, for `0 < L`, that the gradient step
  `x - f' x / L` lowers `f` by at least `f' x ^ 2 / (2 * L)`.

GUIDE
  Entries R1–R20: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

open Set

namespace M266

/- SKELETON · descent_lemma
  Below, g is `fun t => f x + f' x * (t - x) + L / 2 * (t - x) ^ 2 - f t`: the quadratic bound
  minus f. It is 0 at t = x, and the goal says g y ≥ 0. Write g out in full where it appears.
  1. The derivative of g, BEFORE splitting, since both cases use it:
       hg : ∀ t, HasDerivAt g (f' x + L * (t - x) - f' t) t
       proof: intro t; `t - x` first, then the three pieces and `- f t`:      R1 → R2, R3, R4 → R5
       the function then matches; fix the derivative value, close by `ring`:     R6
  2. Split on the order of x and y:                                               R18
  3. Case x ≤ y: g is monotone on `Ici x` = [x, ∞).
       hpos : ∀ t ∈ interior (Ici x), 0 ≤ f' x + L * (t - x) - f' t
       proof: R7, intro t ht, `have h4 := hLip t x`, then                        R8 → R9, R10
              finish with `linarith`                                             R11
       g is monotone on `Ici x`:                                                  R12, R13 → R14
       compare g x with g y, then finish with `linarith`                          R16, R17
  4. Case y ≤ x: the mirror image on `Iic x` = (-∞, x]: the sign fact is
     `≤ 0` on `interior (Iic x)`, from `hLip x t` and `0 < x - t`:               R7 → R11
       g is antitone on `Iic x`; compare, finish with `linarith`:                R15, R16, R17
-/
-- BEGIN SPEC
theorem descent_lemma (f f' : ℝ → ℝ) (L x y : ℝ) (hf : ∀ u, HasDerivAt f (f' u) u)
    (hLip : ∀ u v, |f' u - f' v| ≤ L * |u - v|) :
    f y ≤ f x + f' x * (y - x) + L / 2 * (y - x) ^ 2 :=
-- END SPEC
  by
    have hg : ∀ t, HasDerivAt (fun t => f x + f' x * (t - x) + L / 2 * (t - x) ^ 2 - f t)
        (f' x + L * (t - x) - f' t) t := by
      intro t
      have h1 := (hasDerivAt_id' t).sub_const x
      have h2 := ((h1.const_mul (f' x)).const_add (f x)).add ((h1.pow 2).const_mul (L / 2))
      -- WHY: `.pow` leaves the raw derivative `↑2 * (t - x) ^ (2 - 1) * 1`; fix the value only.
      exact (h2.sub (hf t)).congr_deriv (by ring)
    rcases le_total x y with hxy | hyx
    · have hpos : ∀ t ∈ interior (Ici x), 0 ≤ f' x + L * (t - x) - f' t := by
        rw [interior_Ici]
        intro t ht
        have h4 := hLip t x
        -- WHY: name the fact, or `abs_of_pos` rewrites the first `|…|` it meets, `|f' t - f' x|`.
        have hd : 0 < t - x := sub_pos.mpr ht
        rw [abs_of_pos hd] at h4
        have h5 := le_abs_self (f' t - f' x)
        linarith
      have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici x)
        (HasDerivAt.continuousOn fun t _ => hg t) (fun t _ => (hg t).hasDerivWithinAt) hpos
      have h6 := hmono self_mem_Ici hxy hxy
      linarith
    · have hneg : ∀ t ∈ interior (Iic x), f' x + L * (t - x) - f' t ≤ 0 := by
        rw [interior_Iic]
        intro t ht
        have h4 := hLip x t
        have hd : 0 < x - t := sub_pos.mpr ht
        rw [abs_of_pos hd] at h4
        have h5 := le_abs_self (f' x - f' t)
        linarith
      have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic x)
        (HasDerivAt.continuousOn fun t _ => hg t) (fun t _ => (hg t).hasDerivWithinAt) hneg
      have h6 := hanti hyx self_mem_Iic hyx
      linarith

/- SKELETON · gradient_step_decrease
  Use the theorem above.
  1. Take descent_lemma at the point `x - f' x / L`:                              R19
  2. Its right side equals the claimed bound. Prove it as a fact:
       e : f x + f' x * (x - f' x / L - x) + L / 2 * (x - f' x / L - x) ^ 2
             = f x - f' x ^ 2 / (2 * L)
       proof: clear the `/ L` (it uses hL), then close by `ring`:                 R20, ring
  3. Finish with `linarith`:                                                      R11
-/
-- BEGIN SPEC
theorem gradient_step_decrease (f f' : ℝ → ℝ) (L x : ℝ) (hL : 0 < L)
    (hf : ∀ u, HasDerivAt f (f' u) u) (hLip : ∀ u v, |f' u - f' v| ≤ L * |u - v|) :
    f (x - f' x / L) ≤ f x - f' x ^ 2 / (2 * L) :=
-- END SPEC
  by
    have h := descent_lemma f f' L x (x - f' x / L) hf hLip
    have e : f x + f' x * (x - f' x / L - x) + L / 2 * (x - f' x / L - x) ^ 2
        = f x - f' x ^ 2 / (2 * L) := by
      field_simp
      ring
    linarith

end M266

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Compare f with its quadratic bound: `g t = f x + f' x * (t - x) + L / 2 * (t - x) ^ 2 - f t` has
    `g x = 0` and `g' t = f' x + L * (t - x) - f' t`. The Lipschitz bound makes `g' ≥ 0` right of x and
    `g' ≤ 0` left of x, so g is smallest at x and `g y ≥ 0`. The gradient step is the descent lemma at
    `y = x - f' x / L`, plus algebra.
H2. Derivative: `(hasDerivAt_id' t).sub_const x`, then `.const_mul`, `.const_add`, `.pow 2`, `.add`,
    `.sub (hf t)`, and `.congr_deriv` with `ring`. Monotonicity: `monotoneOn_of_hasDerivWithinAt_nonneg`
    on `Ici x` (x ≤ y) and `antitoneOn_of_hasDerivWithinAt_nonpos` on `Iic x` (y ≤ x), after
    `rcases le_total x y`. The sign on `interior (Ici x) = Ioi x`: `hLip t x`, `abs_of_pos`,
    `le_abs_self`, `linarith`. Gradient step: `descent_lemma f f' L x (x - f' x / L) hf hLip`,
    then `field_simp; ring` on the right side.
H3. `have h1 := (hasDerivAt_id' t).sub_const x`,
    `have h2 := ((h1.const_mul (f' x)).const_add (f x)).add ((h1.pow 2).const_mul (L / 2))`,
    `exact (h2.sub (hf t)).congr_deriv (by ring)`.
    Case x ≤ y: `have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici x)
      (HasDerivAt.continuousOn fun t _ => hg t) (fun t _ => (hg t).hasDerivWithinAt) hpos`,
    `have h6 := hmono self_mem_Ici hxy hxy`, `linarith`. Case y ≤ x: `hanti hyx self_mem_Iic hyx`.
    Gradient step: `have h := descent_lemma f f' L x (x - f' x / L) hf hLip`, the fact `e` by
    `field_simp` then `ring`, then `linarith`.
-/
