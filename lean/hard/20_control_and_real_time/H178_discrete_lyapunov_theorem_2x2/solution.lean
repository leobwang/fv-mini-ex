/- H178 | Discrete Lyapunov theorem for 2x2 systems | 1-1.5 h | Lyapunov function, asymptotic stability, quadratic form, Sylvester criterion, Matrix.mulVec, dotProduct, transpose, nlinarith, induction, Tendsto, squeeze_zero, tendsto_pi_nhds, mathlib
GOAL
  A linear system (the plant) moves its state `x : Fin 2 → ℝ` to `A *ᵥ x` in every time step, and `traj A x0 k`
  is the state after `k` steps from `x0`. For a symmetric 2x2 matrix `M` (`Mᵀ = M`, where `Mᵀ` is the
  transpose), `0 < M 0 0` and `0 < M.det` say that `M` is positive definite: `x ⬝ᵥ (M *ᵥ x) > 0` for every
  `x ≠ 0` (Sylvester's criterion). Given such a `P` for which `Q = P - Aᵀ * P * A` also has `0 < Q 0 0` and
  `0 < Q.det`, prove that the system is stable: from every start `x0`, the state tends to 0.

GUIDE
  Entries R1–R40: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

open Matrix Filter Topology

namespace H178

-- BEGIN SPEC
/-- the state after `k` steps of `x ↦ A *ᵥ x`, started at `x0` -/
def traj {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x0 : Fin n → ℝ) : ℕ → Fin n → ℝ
  | 0 => x0
  | k + 1 => A *ᵥ traj A x0 k
-- END SPEC

/-- the weighted energy `xᵀ M x`; a helper for the milestones, not part of the spec -/
def V (M : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ) : ℝ := x ⬝ᵥ (M *ᵥ x)

/- SKELETON · V_bounds   (milestone 1; milestone 3 and the theorem use it)
  1. hb : M 1 0 = M 0 1      from the symmetry `hs`:                         R1
     Open the determinant in `hd` and use `hb` there:                       R2, rw [hb] at hd
       hd : 0 < M 0 0 * M 1 1 - M 0 1 * M 0 1
  2. hd1 : 0 < M 1 1         by contradiction:                              R3 → R4 (W4)
  3. Two facts that turn vectors into the numbers `x 0`, `x 1`:             R5 (add V, hb), `ring` (W1)
       hV : ∀ x, V M x = M 0 0 * x 0 ^ 2 + 2 * M 0 1 * x 0 * x 1 + M 1 1 * x 1 ^ 2
       hn : ∀ x : Fin 2 → ℝ, x ⬝ᵥ x = x 0 ^ 2 + x 1 ^ 2
  4. Choose `c` and `C`. The eigenvalues of `M` are positive; their sum is the
     trace and their product is the determinant. Write a number that is surely
     above both, and one that is surely below both. Both are positive:       R6, R7
  5. intro x; rw [hV, hn]; split the `∧`.
     Lower bound: clear the fraction, then two squares:                     R8 → R9 → R4 (W2)
     Upper bound: one square and one product. To find them on paper,
     multiply by `M 0 0` (in Lean this is optional):                        R10 → R4 (W3)
-/
-- MILESTONE (optional: change or delete)
-- the energy of a positive definite M lies between two positive multiples of the squared length
theorem V_bounds (M : Matrix (Fin 2) (Fin 2) ℝ) (hs : Mᵀ = M) (ha : 0 < M 0 0) (hd : 0 < M.det) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x, c * (x ⬝ᵥ x) ≤ V M x ∧ V M x ≤ C * (x ⬝ᵥ x) := by
  have hb : M 1 0 = M 0 1 := congrFun (congrFun hs 0) 1
  rw [Matrix.det_fin_two, hb] at hd
  have hd1 : 0 < M 1 1 := by
    by_contra hneg
    nlinarith
  have hV : ∀ x, V M x = M 0 0 * x 0 ^ 2 + 2 * M 0 1 * x 0 * x 1 + M 1 1 * x 1 ^ 2 := by
    intro x
    simp only [V, dotProduct, Matrix.mulVec, Fin.sum_univ_two, hb]
    ring
  have hn : ∀ x : Fin 2 → ℝ, x ⬝ᵥ x = x 0 ^ 2 + x 1 ^ 2 := by
    intro x
    simp only [dotProduct, Fin.sum_univ_two]
    ring
  have ht : 0 < M 0 0 + M 1 1 := add_pos ha hd1
  refine ⟨(M 0 0 * M 1 1 - M 0 1 * M 0 1) / (M 0 0 + M 1 1), M 0 0 + M 1 1, div_pos hd ht, ht, ?_⟩
  intro x
  rw [hV, hn]
  constructor
  · rw [div_mul_eq_mul_div, div_le_iff₀ ht]
    -- WHY: trace * V M x - det * (x ⬝ᵥ x) is the squared length of `M *ᵥ x`
    nlinarith [sq_nonneg (M 0 0 * x 0 + M 0 1 * x 1), sq_nonneg (M 0 1 * x 0 + M 1 1 * x 1)]
  · -- WHY: optional step; it shows which square to look for, but `nlinarith` also closes the goal without it
    refine le_of_mul_le_mul_left ?_ ha
    nlinarith [sq_nonneg (M 0 0 * x 1 - M 0 1 * x 0), mul_nonneg hd.le (sq_nonneg (x 0))]

/- SKELETON · V_step   (milestone 2; independent of 1; milestone 3 uses it)
  1. Unfold `V` everywhere (it stands under different arguments):           simp only [V]
  2. On the right: distribute over the difference `P - …`, then cancel:     R11 → R12 → R13
       ⊢ A *ᵥ x ⬝ᵥ P *ᵥ A *ᵥ x = x ⬝ᵥ (Aᵀ * P * A) *ᵥ x
  3. Apply the three matrices one at a time:                                R14 (twice)
       ⊢ A *ᵥ x ⬝ᵥ P *ᵥ A *ᵥ x = x ⬝ᵥ Aᵀ *ᵥ P *ᵥ A *ᵥ x
  4. Move `Aᵀ` to the left side of the dot product, where it becomes `A`:   R15 (name `x`) → R16
-/
-- MILESTONE (optional: change or delete)
-- one step lowers the energy by exactly xᵀ Q x, with Q = P - Aᵀ P A
theorem V_step (A P : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ) :
    V P (A *ᵥ x) = V P x - V (P - Aᵀ * P * A) x := by
  simp only [V]
  rw [Matrix.sub_mulVec, dotProduct_sub, sub_sub_cancel]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [Matrix.dotProduct_mulVec x, Matrix.vecMul_transpose]

/- SKELETON · contraction   (milestone 3; uses milestones 1 and 2)
  1. hQ : (P - Aᵀ * P * A)ᵀ = P - Aᵀ * P * A      (nobody gave you this):   R17 → R18 (twice) → R19, rw [hP], R20
  2. Milestone 1 for `P`: keep the upper bound, constant `C`.
     Milestone 1 for `Q = P - Aᵀ * P * A`: keep the lower bound, `c`:       R21
  3. On paper: a step loses at least `c * (x ⬝ᵥ x)`, and `x ⬝ᵥ x` is at least
     `V P x / C`. Which fraction of `V P x` is lost at least? Choose `ρ` so that
     `0 ≤ ρ` and `ρ < 1` are both easy (you may lose a smaller fraction):   R6, R7, R23 (W5)
  4. The bound: intro x; put the bounds for this `x` and `0 ≤ x ⬝ᵥ x` in the
     context (R22), then rw [V_step]. If `ρ` is a fraction, clear it:       R8 → R24
     Multiply the bounds by positive constants, then `linarith`:            R25, R26
-/
-- MILESTONE (optional: change or delete)
-- one step shrinks the energy by a fixed factor below 1
theorem contraction (A P : Matrix (Fin 2) (Fin 2) ℝ) (hP : Pᵀ = P) (hP0 : 0 < P 0 0)
    (hPd : 0 < P.det) (hQ0 : 0 < (P - Aᵀ * P * A) 0 0) (hQd : 0 < (P - Aᵀ * P * A).det) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ x, V P (A *ᵥ x) ≤ ρ * V P x := by
  have hQ : (P - Aᵀ * P * A)ᵀ = P - Aᵀ * P * A := by
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hP, Matrix.mul_assoc]
  obtain ⟨_, C, _, hC, hPb⟩ := V_bounds P hP hP0 hPd
  obtain ⟨c, _, hc, _, hQb⟩ := V_bounds _ hQ hQ0 hQd
  have hs : 0 < C + c := add_pos hC hc
  -- WHY: `1 - c / C` also works, but then `0 ≤ ρ` needs an extra argument (`c ≤ C`)
  refine ⟨C / (C + c), (div_pos hC hs).le, ?_, ?_⟩
  · rw [div_lt_one hs]
    linarith
  · intro x
    have h1 := (hPb x).2
    have h2 := (hQb x).1
    have hn : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
    rw [V_step, div_mul_eq_mul_div, le_div_iff₀ hs]
    have e1 := mul_le_mul_of_nonneg_left h1 hc.le
    have e2 := mul_le_mul_of_nonneg_left h2 hs.le
    have e3 := mul_nonneg (mul_nonneg hc.le hc.le) hn
    linarith

/- SKELETON · V_decay   (milestone 4; independent of 1–3)
  1. Induction on `k`; case zero is `simp [traj]`:                          R27
  2. Case `k + 1`: open one step of the run, split off one factor `ρ`:      R28 → R29
       ⊢ V P (A *ᵥ traj A x0 k) ≤ ρ * (ρ ^ k * V P x0)
  3. Chain `h` for the state `traj A x0 k` with `ρ` times `ih`:             R30 → R25 (W6)
-/
-- MILESTONE (optional: change or delete)
-- after k steps the energy is at most ρ ^ k times the initial energy
theorem V_decay (A P : Matrix (Fin 2) (Fin 2) ℝ) (ρ : ℝ) (h0 : 0 ≤ ρ)
    (h : ∀ x, V P (A *ᵥ x) ≤ ρ * V P x) (x0 : Fin 2 → ℝ) (k : ℕ) :
    V P (traj A x0 k) ≤ ρ ^ k * V P x0 := by
  induction k with
  | zero => simp [traj]
  | succ k ih =>
    rw [traj, pow_succ', mul_assoc]
    exact le_trans (h _) (mul_le_mul_of_nonneg_left ih h0)

/- SKELETON · tendsto_zero_of_dot   (milestone 5; independent of 1–4)
  1. One coordinate at a time:                                              R31, intro i
  2. hs : the square root of the squared length tends to 0:                 R32
  3. Squeeze the coordinate below that square root:                         R33, intro k
     Optional, to see an absolute value (R35 also accepts the norm):        R34
       ⊢ |y k i| ≤ √(y k ⬝ᵥ y k)
  4. Remove the square root; write the dot product in coordinates:          R35 → R5
       ⊢ y k i ^ 2 ≤ y k 0 * y k 0 + y k 1 * y k 1
  5. Both values of `i`; `nlinarith` adds `0 ≤ y k 0 * y k 0` itself:       R36, R4
-/
-- MILESTONE (optional: change or delete)
-- if the squared length tends to 0, then so does the vector
theorem tendsto_zero_of_dot (y : ℕ → Fin 2 → ℝ)
    (h : Tendsto (fun k => y k ⬝ᵥ y k) atTop (𝓝 0)) : Tendsto y atTop (𝓝 0) := by
  rw [tendsto_pi_nhds]
  intro i
  have hs := h.sqrt
  rw [Real.sqrt_zero] at hs
  refine squeeze_zero_norm ?_ hs
  intro k
  rw [Real.norm_eq_abs]
  apply Real.abs_le_sqrt
  simp only [dotProduct, Fin.sum_univ_two]
  revert i
  rw [Fin.forall_fin_two]
  constructor <;> nlinarith

/- SKELETON · lyapunov_stable
  Milestones 1, 3, 4 and 5 are used here (3 needs 2).
  1. Take `ρ` from milestone 3 and the lower constant `c` from milestone 1
     for `P`:                                                               R21
  2. It is enough that the squared length tends to 0:                       apply tendsto_zero_of_dot
       ⊢ Tendsto (fun k => traj A x0 k ⬝ᵥ traj A x0 k) atTop (𝓝 0)
  3. On paper: milestones 1 and 4 bound the squared length by `ρ ^ k` times a
     constant. Which one? Prove that this bound tends to 0:                 R37 → R38 (W7)
  4. Squeeze: the squared length is `≥ 0` (R22) and below the bound:        R39
  5. For the bound: move the constant out of the way until both sides match
     what the milestones give, then chain the two:                          R40 → R24, rw [mul_comm], R30
-/
-- BEGIN SPEC
theorem lyapunov_stable (A P : Matrix (Fin 2) (Fin 2) ℝ)
    (hP : Pᵀ = P) (hP0 : 0 < P 0 0) (hPd : 0 < P.det)
    (hQ0 : 0 < (P - Aᵀ * P * A) 0 0) (hQd : 0 < (P - Aᵀ * P * A).det) (x0 : Fin 2 → ℝ) :
    Tendsto (traj A x0) atTop (𝓝 0) :=
-- END SPEC
  by
    obtain ⟨ρ, h0, h1, hstep⟩ := contraction A P hP hP0 hPd hQ0 hQd
    obtain ⟨c, _, hc, _, hb⟩ := V_bounds P hP hP0 hPd
    apply tendsto_zero_of_dot
    have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).mul_const (V P x0 / c)
    rw [zero_mul] at hpow
    refine squeeze_zero ?_ ?_ hpow
    · intro k
      exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
    · intro k
      rw [← mul_div_assoc, le_div_iff₀ hc, mul_comm]
      exact le_trans (hb _).1 (V_decay A P ρ h0 hstep x0 k)

end H178

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. `V P x = x ⬝ᵥ (P *ᵥ x)` measures the size of the state. Show that every step multiplies it by at most a fixed
    `ρ < 1`. Then it goes to 0 like `ρ ^ k`, and it takes the squared length and the coordinates with it.
H2. Milestone 1 (R1–R10): build both constants from the trace and the determinant. For the lower bound, look
    at the squared length of `M *ᵥ x` (W2); for the upper one, complete the square (W3). Milestone 2
    (R11–R16): no coordinates, only matrix algebra. Milestone 3 (R17–R26): a step loses at least `c * (x ⬝ᵥ
    x)`, and `V P x ≤ C * (x ⬝ᵥ x)`; combine `c` and `C` into one fraction. Milestone 4 (R27–R30): induction
    on `k`. Milestone 5 (R31–R36): `|y k i|` is at most the square root of the squared length. The theorem
    (R37–R40): divide the bound of milestone 4 by the lower constant, then squeeze.
H3. Milestone 1: `C = M 0 0 + M 1 1` and `c = (M 0 0 * M 1 1 - M 0 1 * M 0 1) / (M 0 0 + M 1 1)`.
      lower bound: `nlinarith [sq_nonneg (M 0 0 * x 0 + M 0 1 * x 1), sq_nonneg (M 0 1 * x 0 + M 1 1 * x 1)]`;
      upper bound: `nlinarith [sq_nonneg (M 0 0 * x 1 - M 0 1 * x 0), mul_nonneg hd.le (sq_nonneg (x 0))]`.
    Milestone 2: `rw [Matrix.sub_mulVec, dotProduct_sub, sub_sub_cancel]` starts it.
    Milestone 3: `ρ = C / (C + c)`. For the bound, multiply `V P x ≤ C * (x ⬝ᵥ x)` by `c` and
      `c * (x ⬝ᵥ x) ≤ V (P - Aᵀ * P * A) x` by `C + c`, and add `0 ≤ c * c * (x ⬝ᵥ x)`.
    Milestone 5: `refine squeeze_zero_norm ?_ hs`, with `hs` from `h.sqrt`.
    The theorem: `have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).mul_const (V P x0 / c)`, then
      `refine squeeze_zero ?_ ?_ hpow`.
-/
