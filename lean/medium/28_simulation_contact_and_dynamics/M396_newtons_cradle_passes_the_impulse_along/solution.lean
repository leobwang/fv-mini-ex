/- M396 | Newton's cradle: equal-mass elastic collisions pass the impulse along | 10-15 min | impulse collision, Function.update, Pi.single, induction, ext, by_cases, field_simp, mathlib
GOAL
  Balls 0, 1, 2, … of equal mass `m > 0` stand in a row; `u i` is the velocity of ball `i`. `collide` gives the
  velocities after an impact (restitution `e`; `e = 1` is a perfect bounce), `hit m i` lets balls `i` and `i + 1`
  collide, and `sweep m n` runs `hit` on the pairs (0, 1), (1, 2), …, (n - 1, n) in that order. Prove: two equal
  balls swap velocities; if only ball 0 moves, with velocity `v`, then after `sweep m n` only ball `n` moves, with `v`.
BANNED: grind, try?

GUIDE
  Entries R1–R13: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M396

-- BEGIN SPEC
noncomputable def collide (m1 m2 e v1 v2 : ℝ) : ℝ × ℝ :=
  let j := (1 + e) * (m1 * m2 / (m1 + m2)) * (v1 - v2)
  (v1 - j / m1, v2 + j / m2)

/-- The velocities after balls `i` and `i + 1` collide elastically. The other balls keep theirs. -/
noncomputable def hit (m : ℝ) (i : ℕ) (u : ℕ → ℝ) : ℕ → ℝ :=
  let p := collide m m 1 (u i) (u (i + 1))
  Function.update (Function.update u i p.1) (i + 1) p.2

/-- The velocities after the first `n` collisions: pairs (0, 1), (1, 2), …, (n - 1, n), in this order. -/
noncomputable def sweep (m : ℝ) : ℕ → (ℕ → ℝ) → (ℕ → ℝ)
  | 0, u => u
  | k + 1, u => hit m k (sweep m k u)
-- END SPEC

/- SKELETON · collide_equal_masses_swap
  1. Unfold `collide`, so that both velocities are formulas:                R1
  2. An equation between pairs → two equations between numbers:             R2, then `constructor`
  3. In each goal, cancel the denominators `m` and `m + m`:                 R3
       ⊢ a - (a - b) = b          (first goal)
       ⊢ b + (a - b) = a          (second goal)
  4. Close each one:                                                        `ring`
-/
-- BEGIN SPEC
theorem collide_equal_masses_swap (m : ℝ) (hm : 0 < m) (a b : ℝ) :
    collide m m 1 a b = (b, a) :=
-- END SPEC
  by
    simp only [collide]
    rw [Prod.mk.injEq]
    constructor
    · field_simp
      ring
    · field_simp
      ring

/- SKELETON · sweep_passes_velocity
  1. Induct on the number of collisions `n`:                                R4
  2. No collision yet: both sides are the same function by definition:      `rfl`
  3. One more collision. Unfold `sweep` once, then use the hypothesis:      R5, `rw [ih]`
       ⊢ hit m k (Pi.single k v) = Pi.single (k + 1) v
  4. Unfold `hit` and replace the collision by your first theorem:          R6
     The two velocities are now read off `Pi.single k v`; evaluate them:    R7, R8 (with R9)
       ⊢ Function.update (Function.update (Pi.single k v) k 0) (k + 1) v = Pi.single (k + 1) v
  5. Two functions are equal when they agree on every ball:                 R10
  6. Which ball is it? Choose the cases yourself: look at which indices
     the two updates write.                                                 R11
     In each case evaluate both sides:                                      R12, R13 with R7, R8
-/
-- BEGIN SPEC
theorem sweep_passes_velocity (m : ℝ) (hm : 0 < m) (n : ℕ) (v : ℝ) :
    sweep m n (Pi.single 0 v) = Pi.single n v :=
-- END SPEC
  by
    induction n with
    | zero => rfl
    | succ k ih =>
      rw [sweep, ih]
      -- WHY: the swap theorem removes `collide`, so no division reaches the index bookkeeping below.
      simp only [hit, collide_equal_masses_swap m hm]
      rw [Pi.single_eq_same, Pi.single_eq_of_ne (by omega : k + 1 ≠ k)]
      ext i
      by_cases h1 : i = k + 1
      · rw [h1, Function.update_self, Pi.single_eq_same]
      · rw [Function.update_of_ne h1, Pi.single_eq_of_ne h1]
        by_cases h2 : i = k
        · rw [h2, Function.update_self]
        · rw [Function.update_of_ne h2, Pi.single_eq_of_ne h2]

end M396

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The first theorem is all the physics. After it, never unfold `collide` again: in the second theorem each
    collision only swaps two entries, and what is left is bookkeeping about which ball has which velocity.
H2. First theorem: R1, R2, then R3 and `ring` in both goals. Second theorem: induction on `n` (R4). In the
    successor case get rid of `sweep`, `hit` and `collide` (R5, `rw [ih]`, R6), then use R10 and split into
    three cases (R11): the ball is `k + 1`, the ball is `k`, or it is neither.
H3. `simp only [hit, collide_equal_masses_swap m hm]`, then
    `rw [Pi.single_eq_same, Pi.single_eq_of_ne (by omega : k + 1 ≠ k)]`, then `ext i` and
    `by_cases h1 : i = k + 1`. If `h1` holds: `rw [h1, Function.update_self, Pi.single_eq_same]`. If not:
    `rw [Function.update_of_ne h1, Pi.single_eq_of_ne h1]`, then the same split on `i = k`.
-/
