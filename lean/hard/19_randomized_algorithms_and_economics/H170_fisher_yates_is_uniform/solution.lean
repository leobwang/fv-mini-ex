/- H170 | Fisher–Yates produces a uniform permutation | 45-75 min | PMF, PMF.bind, PMF.map, uniformOfFintype, Equiv.Perm, decomposeFin, Fin.cases, Fintype.sum_eq_single, Fintype.sum_prod_type_right, ENNReal.mul_inv, induction, randomized algorithm, mathlib
GOAL
  The correct shuffle of n cards, as a recursion. `fy (n + 1)`: shuffle the cards at positions 1, …, n
  (a permutation `σ` drawn from `fy n`; `lift σ` applies it to those positions and fixes position 0),
  then draw `p` uniformly from all of {0, …, n} and swap positions 0 and `p`. The result
  `Equiv.swap 0 p * lift σ` sends the card at `i` to its new position (`*` is composition, rightmost
  factor first). `fy n` is the output distribution, a `PMF`: a probability in `ℝ≥0∞` (the reals ≥ 0,
  with ∞) for each permutation. Prove that it is the uniform distribution on all n! permutations.
  `Equiv.Perm.decomposeFin.symm (p, σ)` is Mathlib's permutation of {0, …, n} that sends 0 to `p` and
  `j + 1` to `swap 0 p (σ j + 1)`; `lift σ` is the case `p = 0`.

GUIDE
  Entries R1–R33: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace H170

-- BEGIN SPEC
def lift {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) :=
  Equiv.Perm.decomposeFin.symm (0, σ)

noncomputable def fy : (n : ℕ) → PMF (Equiv.Perm (Fin n))
  | 0 => PMF.pure 1
  | n + 1 => (fy n).bind fun σ =>
      (PMF.uniformOfFintype (Fin (n + 1))).map fun p => Equiv.swap 0 p * lift σ
-- END SPEC

/- SKELETON · swap_lift_eq   (milestone 1; fy_succ rewrites with it)
  1. Equal permutations ↔ equal at every position i:                                  R1
  2. A product applied to i → one factor after the other; unfold `lift`:              R2 → R3
  3. Split on i = 0 or i = j + 1:                                                     R4
       i = 0:      evaluate `decomposeFin.symm` at 0 on both sides, then the swap     R5, R5 → R7
       i = j + 1:  evaluate it at `j.succ` on both sides                              R6, R6
                   ⊢ (Equiv.swap 0 p) ((Equiv.swap 0 0) (σ j).succ) = (Equiv.swap 0 p) (σ j).succ
                   the inner swap does nothing:                                       R8
-/
-- MILESTONE (optional: change or delete)
-- one round of the shuffle is Mathlib's bijection (p, σ) ↦ permutation of n + 1 positions
theorem swap_lift_eq {n : ℕ} (p : Fin (n + 1)) (σ : Equiv.Perm (Fin n)) :
    Equiv.swap 0 p * lift σ = Equiv.Perm.decomposeFin.symm (p, σ) := by
  refine Equiv.ext fun i => ?_
  rw [Equiv.Perm.mul_apply, lift]
  cases i using Fin.cases with | zero => ?_ | succ j => ?_
  · rw [Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_zero]
    rw [Equiv.swap_apply_left]
  · rw [Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.Perm.decomposeFin_symm_apply_succ]
    rw [Equiv.swap_self, Equiv.refl_apply]

/- SKELETON · map_equiv_uniform   (milestone 2; independent of 1; fy_uniform uses it)
  1. Compare the two probabilities of one value b:                                    R9
  2. Left side → a finite sum over α, uniform probabilities → `1 / size`:             R10 → R11 → R12
       ⊢ (∑ x, if b = e x then (↑(Fintype.card α))⁻¹ else 0) = (↑(Fintype.card β))⁻¹
  3. Exactly one x contributes, the preimage of b under e. Keep only that term:       R13
  4. First goal (the term that stays): the `if` is true, and α, β have the same size: R16 → R14 → R17
  5. Second goal (every other term is 0): `intro` the element and its `≠`, the `if`
     is false; from `hb : b = e a` contradict the `≠`:                                R14 → R15 → R16
-/
-- MILESTONE (optional: change or delete)
-- a bijection sends the uniform distribution to the uniform distribution
theorem map_equiv_uniform {α β : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    (e : α ≃ β) : (PMF.uniformOfFintype α).map e = PMF.uniformOfFintype β := by
  ext b
  rw [PMF.map_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply]
  rw [Fintype.sum_eq_single (e.symm b)]
  · rw [e.apply_symm_apply, if_pos rfl, Fintype.card_congr e]
  · intro a ha
    rw [if_neg]
    intro hb
    apply ha
    rw [hb, e.symm_apply_apply]

/- SKELETON · bind_uniform_pair   (milestone 3; independent of 1 and 2; fy_succ uses it)
  1. Compare the two probabilities of one value c:                                    R9
  2. Both sides → finite sums (two `∑'`, so R11 twice); the sum over pairs → two
     nested sums, the `A` sum outside:                                                R18, R10 → R11, R11 → R19
  3. Compare the outer sums term by term, at a:                                       R20
  4. The inner probability → a sum over B; move the factor inside; compare term by
     term again, at b:                                                                R10 → R11 → R21 → R20
  5. Uniform probabilities → `1 / size`:                                              R12
       ⊢ ((↑(Fintype.card A))⁻¹ * if c = f (b, a) then (↑(Fintype.card B))⁻¹ else 0) =
           if c = f (b, a) then (↑(Fintype.card (B × A)))⁻¹ else 0
  6. Factor into the `if`; size of the product type; inverse of a product; the
     factors now differ only in their order:                                          R22 → R23 → R24 → R25
-/
-- MILESTONE (optional: change or delete)
-- drawing a, then b independently, is drawing the pair (b, a) uniformly
theorem bind_uniform_pair {A B C : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    (f : B × A → C) :
    ((PMF.uniformOfFintype A).bind fun a => (PMF.uniformOfFintype B).map fun b => f (b, a)) =
      (PMF.uniformOfFintype (B × A)).map f := by
  ext c
  rw [PMF.bind_apply, PMF.map_apply, tsum_fintype, tsum_fintype, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [PMF.map_apply, tsum_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [PMF.uniformOfFintype_apply]
  rw [mul_ite, mul_zero, Fintype.card_prod, Nat.cast_mul]
  -- WHY: in `ℝ≥0∞`, `(x * y)⁻¹ = x⁻¹ * y⁻¹` fails for `0 * ∞`; sizes of finite types are never `∞`.
  rw [ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _))]
  rw [mul_comm]

/- SKELETON · fy_succ   (milestone 4; uses milestones 1 and 3; fy_uniform uses it)
  1. Unfold one round of `fy`, then use `ih`:                                         R26, rw [ih]
  2. Rewrite the output with milestone 1; it sits under `fun σ`, `fun p`:             R27
       ⊢ ((PMF.uniformOfFintype (Equiv.Perm (Fin n))).bind fun σ =>
             PMF.map (fun p => Equiv.Perm.decomposeFin.symm (p, σ)) (PMF.uniformOfFintype (Fin (n + 1)))) = (…)
  3. This is milestone 3 for a particular f; let Lean find f:                         R28
-/
-- MILESTONE (optional: change or delete)
-- the induction step: a uniform σ and a uniform p give a uniform pair, sent through the bijection
theorem fy_succ {n : ℕ} (ih : fy n = PMF.uniformOfFintype (Equiv.Perm (Fin n))) :
    fy (n + 1) = (PMF.uniformOfFintype (Fin (n + 1) × Equiv.Perm (Fin n))).map
      Equiv.Perm.decomposeFin.symm := by
  rw [fy, ih]
  -- WHY: `rw` cannot rewrite under `fun σ => … fun p => …`; `simp only` can.
  simp only [swap_lift_eq]
  exact bind_uniform_pair _

/- SKELETON · fy_uniform
  Milestones 2 and 4 are used here (4 needs 1 and 3).
  1. Induct on n:                                                                     R29
  2. zero: compare the probabilities of one permutation; there is only one, `1`:      R9, R30
       left side → 1:                                                                 R26 → R31 → R14
       right side → 1 / (number of permutations), then compute:                       R12 → R33
       Optional, since `simp` in R33 also knows it: that number is 0!                 R32
  3. succ: milestone 4 turns the goal into "a bijection applied to a uniform draw is
     uniform", which is milestone 2:                                                  rw [fy_succ ih], milestone 2
-/
-- BEGIN SPEC
theorem fy_uniform (n : ℕ) : fy n = PMF.uniformOfFintype (Equiv.Perm (Fin n)) :=
-- END SPEC
  by
    induction n with | zero => ?_ | succ n ih => ?_
    · ext σ
      rw [Subsingleton.elim σ 1, fy, PMF.pure_apply, if_pos rfl]
      rw [PMF.uniformOfFintype_apply, Fintype.card_perm, Fintype.card_fin]
      simp
    · rw [fy_succ ih]
      exact map_equiv_uniform _

end H170

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Count outcomes. One round turns a pair (p, σ) into a permutation of n + 1 positions, and each
    permutation comes from exactly one pair: there are (n + 1) · n! = (n + 1)! of both. So a uniform pair
    gives a uniform permutation. (The buggy shuffle fails because 3³ draws cannot be spread evenly over 3!
    permutations.)
H2. Milestone 1 (R1–R8) says that one round is the bijection `decomposeFin.symm`; prove it position by
    position with `Fin.cases`. Milestone 2 (R9–R17): at b, the sum over α has one nonzero term, at
    `e.symm b`. Milestone 3 (R9–R12, R18–R25): both sides are double sums; compare them term by term, where it
    is `1/|A| * 1/|B| = 1/(|B| * |A|)`. Milestone 4 (R26–R28) combines 1 and 3 under the hypothesis `ih`.
    Main theorem (R29–R33): induction on n; the step is milestone 4, then milestone 2.
H3. Milestone 1: `refine Equiv.ext fun i => ?_`, `rw [Equiv.Perm.mul_apply, lift]`, then
    `cases i using Fin.cases with | zero => ?_ | succ j => ?_`. Milestone 2: after R12,
    `rw [Fintype.sum_eq_single (e.symm b)]`. Milestone 3: after R9, `rw [PMF.bind_apply, PMF.map_apply,
    tsum_fintype, tsum_fintype, Fintype.sum_prod_type_right]`, then `refine Finset.sum_congr rfl fun a _ => ?_`.
    Milestone 4: `rw [fy, ih]`, `simp only [swap_lift_eq]`, `exact bind_uniform_pair _`.
    Main, zero case: `ext σ`, `rw [Subsingleton.elim σ 1, fy, PMF.pure_apply, if_pos rfl]`.
-/
