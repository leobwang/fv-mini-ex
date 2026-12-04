/- H159 | The perceptron makes at most R²/γ² mistakes | 45-75 min | perceptron, online learning, rule induction, inner product space, Cauchy–Schwarz, norm_add_sq_real, real_inner_smul_right, mathlib
GOAL
  `E` is a real inner product space (`⟪x, y⟫_ℝ`, `‖x‖`). Each `p ∈ D : Set (E × ℝ)` has `‖p.1‖ ≤ R`, label
  `p.2 = 1 ∨ p.2 = -1`, and margin `γ ≤ p.2 * ⟪wstar, p.1⟫_ℝ` (`‖wstar‖ = 1`, `γ > 0`). `Run D w k`: from `w = 0`,
  each mistake (`p.2 * ⟪w, p.1⟫_ℝ ≤ 0`) adds `p.2 • p.1`. Prove `k * γ ^ 2 ≤ R ^ 2` (all over ℝ).

GUIDE
  Entries R1–R22: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

open scoped InnerProductSpace

namespace H159

-- BEGIN SPEC
inductive Run {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (D : Set (E × ℝ)) :
    E → ℕ → Prop
  | start : Run D 0 0
  | mistake {w : E} {k : ℕ} {p : E × ℝ} :
      Run D w k → p ∈ D → p.2 * ⟪w, p.1⟫_ℝ ≤ 0 → Run D (w + p.2 • p.1) (k + 1)
-- END SPEC

-- MILESTONE (optional: change or delete)
/- SKELETON · alignment_grows
  1. Induction on the run, naming the parts of a mistake step:              R1
       | start => …    | @mistake w k p hrun hp hmis ih => …
  2. start: `simp` closes `↑0 * γ ≤ ⟪wstar, 0⟫_ℝ`:                            R2
  3. mistake: split the new inner product and pull the label out:          R3, R4
       the goal becomes  ↑(k + 1) * γ ≤ ⟪wstar, w⟫_ℝ + p.2 * ⟪wstar, p.1⟫_ℝ
  4. The margin at this example:                                           R5
       hg : γ ≤ p.2 * ⟪wstar, p.1⟫_ℝ
  5. `↑(k + 1)` → `↑k + 1`, then finish with `linarith` (uses ih, hg):       R6, R7
-/
theorem alignment_grows {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {D : Set (E × ℝ)} {γ : ℝ} {wstar : E} {w : E} {k : ℕ}
    (hsep : ∀ p ∈ D, γ ≤ p.2 * ⟪wstar, p.1⟫_ℝ) (h : Run D w k) : (k : ℝ) * γ ≤ ⟪wstar, w⟫_ℝ := by
  induction h with
  | start => simp
  | @mistake w k p hrun hp hmis ih =>
    rw [inner_add_right, real_inner_smul_right]
    have hg := hsep p hp
    push_cast
    linarith

-- MILESTONE (optional: change or delete)
/- SKELETON · norm_grows
  1. Induction on the run, as in alignment_grows:                          R1
  2. start: `simp` closes `‖0‖ ^ 2 ≤ ↑0 * R ^ 2`:                              R2
  3. mistake: two facts first.
       hy : ‖p.2‖ = 1            split the label disjunction, `simp [h]` each:  R5, R8 → R9
       hx : ‖p.1‖ ^ 2 ≤ R ^ 2    square the radius bound:                       R5, R10
  4. Expand the square, pull the label out, then `rw [hy, one_mul]`:         R11, R4, R12
       the goal becomes  ‖w‖ ^ 2 + 2 * (p.2 * ⟪w, p.1⟫_ℝ) + ‖p.1‖ ^ 2 ≤ ↑(k + 1) * R ^ 2
  5. `push_cast`, then finish with `linarith` (uses ih, hmis, hx):           R6, R7
-/
theorem norm_grows {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {D : Set (E × ℝ)} {R : ℝ} {w : E} {k : ℕ}
    (hlab : ∀ p ∈ D, p.2 = 1 ∨ p.2 = -1) (hR : ∀ p ∈ D, ‖p.1‖ ≤ R) (h : Run D w k) :
    ‖w‖ ^ 2 ≤ k * R ^ 2 := by
  induction h with
  | start => simp
  | @mistake w k p hrun hp hmis ih =>
    -- WHY: the label enters squared, as `‖p.2‖ * ‖p.1‖`; `‖p.2‖ = 1` removes it.
    have hy : ‖p.2‖ = 1 := by
      rcases hlab p hp with h | h
      · simp [h]
      · simp [h]
    have hx : ‖p.1‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hR p hp) 2
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, hy, one_mul]
    push_cast
    -- WHY: `hmis` says the cross term `p.2 * ⟪w, p.1⟫_ℝ` is ≤ 0: this is where "mistake" is used.
    linarith

-- MILESTONE (optional: change or delete)
/- SKELETON · cauchy_schwarz_unit
  1. Cauchy–Schwarz for wstar and w:                                       R13
       hcs : ⟪wstar, w⟫_ℝ ≤ ‖wstar‖ * ‖w‖
  2. Replace ‖wstar‖ by 1 in hcs and drop the `1 *`, then `exact hcs`:        R14
-/
theorem cauchy_schwarz_unit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {wstar : E} (w : E) (hw : ‖wstar‖ = 1) : ⟪wstar, w⟫_ℝ ≤ ‖w‖ := by
  have hcs := real_inner_le_norm wstar w
  rw [hw, one_mul] at hcs
  exact hcs

-- MILESTONE (optional: change or delete)
/- SKELETON · divide_by_k
  1. Split on `k = 0` or `k > 0`:                                            R15
  2. k = 0: substitute; `simp` leaves `0 ≤ R ^ 2`; `positivity` closes it:     R16, R17, R18
  3. k > 0: the same fact in ℝ, then multiply both sides by ↑k:             R19, R20
       hk' : (0 : ℝ) < ↑k
       the goal becomes  ↑k * (↑k * γ ^ 2) ≤ ↑k * R ^ 2
     finish with `linarith` (it multiplies out `(↑k * γ) ^ 2` in h):          R7
  Shortcut: `nlinarith` closes this milestone in one step (R21, W4).
-/
theorem divide_by_k {k : ℕ} {γ R : ℝ} (h : ((k : ℝ) * γ) ^ 2 ≤ k * R ^ 2) :
    (k : ℝ) * γ ^ 2 ≤ R ^ 2 := by
  -- WHY: dividing by `k` needs `k > 0`; with no mistakes the claim is `0 ≤ R ^ 2`.
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    simp
    positivity
  · have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    apply le_of_mul_le_mul_left _ hk'
    linarith

/- SKELETON · perceptron_mistake_bound
  Prove the four milestones first; this proof only chains them.
  1. The three bounds on the final weights, one `have` per milestone:      R5
       h1 : ↑k * γ ≤ ⟪wstar, w⟫_ℝ       alignment_grows
       h2 : ‖w‖ ^ 2 ≤ ↑k * R ^ 2        norm_grows
       h3 : ⟪wstar, w⟫_ℝ ≤ ‖w‖          cauchy_schwarz_unit
  2. Chain h1 and h3, then square both sides (`0 ≤ ↑k * γ` by positivity):   R22, R10, R18
       h4 : (↑k * γ) ^ 2 ≤ ‖w‖ ^ 2
  3. Chain h4 and h2, hand the result to divide_by_k and `exact` it:        R22
-/
-- BEGIN SPEC
theorem perceptron_mistake_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (D : Set (E × ℝ)) (R γ : ℝ) (wstar : E) {w : E} {k : ℕ}
    (hlab : ∀ p ∈ D, p.2 = 1 ∨ p.2 = -1) (hR : ∀ p ∈ D, ‖p.1‖ ≤ R)
    (hw : ‖wstar‖ = 1) (hγ : 0 < γ) (hsep : ∀ p ∈ D, γ ≤ p.2 * ⟪wstar, p.1⟫_ℝ)
    (h : Run D w k) : (k : ℝ) * γ ^ 2 ≤ R ^ 2 :=
-- END SPEC
  by
    have h1 := alignment_grows hsep h
    have h2 := norm_grows hlab hR h
    have h3 := cauchy_schwarz_unit w hw
    -- WHY: squaring keeps `≤` only for a nonnegative left side, so `0 ≤ ↑k * γ` is needed (uses hγ).
    have h4 : ((k : ℝ) * γ) ^ 2 ≤ ‖w‖ ^ 2 := pow_le_pow_left₀ (by positivity) (h1.trans h3) 2
    exact divide_by_k (h4.trans h2)

end H159

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Induction on the main statement fails: its hypothesis `↑k * γ ^ 2 ≤ R ^ 2` says nothing about `w`.
    Track two numbers instead. Each mistake raises `⟪wstar, w⟫_ℝ` by at least `γ` (the margin), and
    raises `‖w‖ ^ 2` by at most `R ^ 2`: the cross term `2 * p.2 * ⟪w, p.1⟫_ℝ` is `≤ 0` because it was a
    mistake, and `p.2 ^ 2 = 1`. Cauchy–Schwarz joins them: `k * γ ≤ ⟪wstar, w⟫_ℝ ≤ ‖w‖`, and `‖w‖ ^ 2 ≤ k * R ^ 2`.
H2. Both growth facts: `induction h with | start => simp | @mistake w k p hrun hp hmis ih => …`. Expand with
    `inner_add_right`, `real_inner_smul_right` (alignment) or `norm_add_sq_real`, `real_inner_smul_right`,
    `norm_smul` (norm); the label norm `‖p.2‖ = 1` by `rcases` on the label; close with `push_cast` and
    `linarith`. Then square `k * γ ≤ ‖w‖` with `pow_le_pow_left₀`, and divide `(k * γ) ^ 2 ≤ k * R ^ 2` by
    `k` with `le_of_mul_le_mul_left`, after handling `k = 0` apart.
H3. Alignment step: `rw [inner_add_right, real_inner_smul_right]; have hg := hsep p hp; push_cast; linarith`.
    Norm step: `have hy : ‖p.2‖ = 1 := by rcases hlab p hp with h | h <;> simp [h]`,
    `have hx := pow_le_pow_left₀ (norm_nonneg _) (hR p hp) 2`,
    `rw [norm_add_sq_real, real_inner_smul_right, norm_smul, hy, one_mul]; push_cast; linarith`.
    Division, case `k > 0`: `apply le_of_mul_le_mul_left _ hk'; linarith`.
    Main: `have h4 : ((k : ℝ) * γ) ^ 2 ≤ ‖w‖ ^ 2 := pow_le_pow_left₀ (by positivity) (h1.trans h3) 2`,
    then `exact divide_by_k (h4.trans h2)`.
-/
