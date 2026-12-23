/- E192 | The tangential part of a contact velocity | 2 min | EuclideanSpace, inner product, norm, rw, ring, mathlib
GOAL
  Two bodies touch at a point. `n` is the contact normal: the unit vector (`‖n‖ = 1`) perpendicular to the
  surface, in the plane `V2`. `v` is the relative velocity at the contact. The number `⟪n, v⟫_ℝ`, the inner
  (dot) product of `n` and `v`, is the speed along the normal, and `tangential n v` is `v` with that normal
  part removed. Prove that nothing along `n` is left: what remains is pure sliding, the velocity that
  friction acts on.

GUIDE
  Entries R1–R6: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

open scoped InnerProductSpace

namespace E192

-- BEGIN SPEC
abbrev V2 : Type := EuclideanSpace ℝ (Fin 2)

noncomputable def tangential (n v : V2) : V2 := v - ⟪n, v⟫_ℝ • n
-- END SPEC

/- SKELETON · inner_tangential_eq_zero
  1. Replace `tangential n v` by its definition:                           R1
  2. Expand the inner product, first over `-`, then over `•`:              R2 → R3
       ⟪n, v⟫_ℝ - ⟪n, v⟫_ℝ * ⟪n, n⟫_ℝ = 0
  3. Turn `⟪n, n⟫_ℝ` into a norm and use that `n` is a unit vector:        R4, R5
       ⟪n, v⟫_ℝ - ⟪n, v⟫_ℝ * 1 ^ 2 = 0
  4. Finish the algebra, with `⟪n, v⟫_ℝ` as an unknown number:             R6
-/
-- BEGIN SPEC
theorem inner_tangential_eq_zero (n v : V2) (hn : ‖n‖ = 1) : ⟪n, tangential n v⟫_ℝ = 0 :=
-- END SPEC
  by
    rw [tangential, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hn]
    ring

end E192

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Unfold `tangential` (R1). The goal is then an inner product whose right side is a difference.
H2. The inner product is linear on the right: use R2 for `-` and R3 for `•`. That leaves `⟪n, n⟫_ℝ`, the
    square of the norm (R4), and `hn` gives the norm.
H3. The rewrites, in order: `tangential`, `inner_sub_right`, `inner_smul_right`,
    `real_inner_self_eq_norm_sq`, `hn`. Then one `ring`.
-/
