/- H222 | The recursive Bayes filter computes the exact trajectory posterior | 1-1.5 h | Bayes filter, hidden Markov model, forward algorithm, induction, Fin.snoc, Fin.snocEquiv, Finset.sum, sum_comm, sum_filter, mathlib
GOAL
  A robot is in one of `n` grid cells. `π0 i` is the prior weight of cell `i`, `T i j` the weight of a move from
  cell `i` to cell `j`, and `L k i` the likelihood in cell `i` of the sensor reading taken at time `k`. A
  trajectory `x` gives the cell `x k` at each of the times `0, …, t`. `joint π0 T L t x` is its weight together
  with all readings: prior × likelihood at time 0, then one factor `T * L` per move.
  There are `n ^ (t + 1)` trajectories, so nobody sums over them. A filter keeps one number per cell instead:
  `alpha t j` is the unnormalized recursion, and `bel t j` is the one robots run, normalized after every reading.
  `alpha_eq_sum_joint`: `alpha t j` is the total weight of all trajectories that end in `j`.
  `bel_eq_posterior`: `bel t j` is exactly Bayes' rule over whole trajectories (`posterior`: the weight of those
  that end in `j`, divided by the weight of all), if weights are `≥ 0` and the readings have positive total weight.
  Numbers are exact reals, not floats. Where `T` and `L` come from is left out.

GUIDE
  Entries R1–R32: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace H222

/- MODEL: `n` cells, discrete time, one reading per time step.
  · The cell at time `k + 1` depends only on the cell at time `k`; each reading depends only on the current cell.
    That is why `joint` is one product.
  · `x : Fin (t + 1) → Fin n` has `t + 1` entries. Move number `k : Fin t` goes from entry `k.castSucc` (the same
    number `k`) to entry `k.succ` (number `k + 1`). `Fin.last t` is the last entry, number `t`.
  · `L` is indexed by a natural number, so `(k : ℕ) + 1` does not wrap around.
  · The rows of `T` need not sum to 1, and `π0` need not either: the theorems hold for any weights `≥ 0`.
-/

-- BEGIN SPEC
/-- Weight of the trajectory `x 0, …, x t` together with the readings at times `0, …, t`. -/
def joint {n : ℕ} (π0 : Fin n → ℝ) (T : Fin n → Fin n → ℝ) (L : ℕ → Fin n → ℝ) (t : ℕ)
    (x : Fin (t + 1) → Fin n) : ℝ :=
  π0 (x 0) * L 0 (x 0) * ∏ k : Fin t, T (x k.castSucc) (x k.succ) * L ((k : ℕ) + 1) (x k.succ)

/-- The unnormalized filter: predict with `T`, then multiply by the likelihood. -/
def alpha {n : ℕ} (π0 : Fin n → ℝ) (T : Fin n → Fin n → ℝ) (L : ℕ → Fin n → ℝ) :
    ℕ → Fin n → ℝ
  | 0 => fun j => π0 j * L 0 j
  | t + 1 => fun j => L (t + 1) j * ∑ i, alpha π0 T L t i * T i j

/-- The filter as it is run: the same step, divided by its total after every reading. -/
noncomputable def bel {n : ℕ} (π0 : Fin n → ℝ) (T : Fin n → Fin n → ℝ) (L : ℕ → Fin n → ℝ) :
    ℕ → Fin n → ℝ
  | 0 => fun j => π0 j * L 0 j / ∑ k, π0 k * L 0 k
  | t + 1 => fun j =>
      (L (t + 1) j * ∑ i, bel π0 T L t i * T i j) /
        ∑ k, L (t + 1) k * ∑ i, bel π0 T L t i * T i k

/-- Bayes' rule over whole trajectories: P(the robot is in `j` at time `t` | all readings). -/
noncomputable def posterior {n : ℕ} (π0 : Fin n → ℝ) (T : Fin n → Fin n → ℝ)
    (L : ℕ → Fin n → ℝ) (t : ℕ) (j : Fin n) : ℝ :=
  (∑ x : Fin (t + 1) → Fin n with x (Fin.last t) = j, joint π0 T L t x) /
    ∑ x : Fin (t + 1) → Fin n, joint π0 T L t x
-- END SPEC

/- SKELETON · sum_joint_zero   (milestone 1: the base case of `alpha_eq_sum_joint`)
  At time 0 a trajectory is a function on `Fin 1`: one cell.
  1. Turn the condition `x (Fin.last 0) = j` into an `if`                                      R1
  2. Sum over cells instead of functions on `Fin 1`                                            R2 with R3
  3. `simp` with `joint` evaluates the one-cell trajectory, the empty product and the `if`     R6, R3
-/
-- MILESTONE (optional: change or delete)
theorem sum_joint_zero {n : ℕ} (π0 : Fin n → ℝ) (T : Fin n → Fin n → ℝ) (L : ℕ → Fin n → ℝ)
    (j : Fin n) :
    ∑ x : Fin 1 → Fin n with x (Fin.last 0) = j, joint π0 T L 0 x = π0 j * L 0 j := by
  rw [Finset.sum_filter]
  rw [← (Equiv.funUnique (Fin 1) (Fin n)).symm.sum_comp]
  simp [joint]

/- SKELETON · joint_snoc   (milestone 2: used in the step of `alpha_eq_sum_joint`)
  `Fin.snoc x j` is the trajectory `x` with one more cell `j` at the end. One more move, one more factor.
  1. The longer trajectory starts where `x` starts:
       h0 : (Fin.snoc x j : Fin (t + 2) → Fin n) 0 = x 0       (type the `: Fin (t + 2) → Fin n`)
       proof: write the index `0` as a `castSucc`, then evaluate                               R4 → R5
  2. Unfold `joint`, use `h0`                                                                  R6, rw
  3. Split the last factor off the product                                                     R7
  4. Bring every index into the form `(…).castSucc` or `Fin.last _`, then evaluate `snoc`      R8 → R5, R6
       checkpoint, inside the new product: T (x x_1.castSucc) (x x_1.succ) * L (↑x_1.castSucc + 1) (x x_1.succ)
       checkpoint, the split-off factor:   T (x (Fin.last t)) j * L (↑(Fin.last t) + 1) j
  5. Read the two casts to ℕ; then both sides are the same product, grouped differently        R9 → R10
-/
-- MILESTONE (optional: change or delete)
theorem joint_snoc {n : ℕ} (π0 : Fin n → ℝ) (T : Fin n → Fin n → ℝ) (L : ℕ → Fin n → ℝ) (t : ℕ)
    (x : Fin (t + 1) → Fin n) (j : Fin n) :
    joint π0 T L (t + 1) (Fin.snoc x j) =
      joint π0 T L t x * (T (x (Fin.last t)) j * L (t + 1) j) := by
  have h0 : (Fin.snoc x j : Fin (t + 2) → Fin n) 0 = x 0 := by
    rw [← Fin.castSucc_zero, Fin.snoc_castSucc]
  simp only [joint]
  rw [h0, Fin.prod_univ_castSucc]
  -- WHY: the lemmas about `snoc` know only the indices `k.castSucc` and `Fin.last _`.
  simp only [Fin.succ_castSucc, Fin.succ_last]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  simp only [Fin.val_castSucc, Fin.val_last]
  ring

/- SKELETON · sum_snoc   (milestone 3: used in the step of `alpha_eq_sum_joint`)
  Every trajectory with `t + 2` cells is `Fin.snoc x j` for exactly one pair (last cell `j`, prefix `x`).
  1. Sum over the pairs, with the equivalence `Fin.snocEquiv fun _ => Fin n`                   R2 with R11
  2. A sum over pairs is a double sum                                                          R12
       checkpoint: ⊢ ∑ x, ∑ y, f ((Fin.snocEquiv fun x => Fin n) (x, y)) = ∑ j, ∑ x, f (Fin.snoc x j)
  3. The equivalence is `Fin.snoc` by definition                                               R11
-/
-- MILESTONE (optional: change or delete)
theorem sum_snoc {n t : ℕ} (f : (Fin (t + 2) → Fin n) → ℝ) :
    ∑ y, f y = ∑ j, ∑ x : Fin (t + 1) → Fin n, f (Fin.snoc x j) := by
  rw [← (Fin.snocEquiv fun _ => Fin n).sum_comp]
  rw [Fintype.sum_prod_type]
  rfl

/- SKELETON · alpha_eq_sum_joint
  Replace the `sorry` by `by` and indented tactics.
  1. Induction on `t`, for every cell `j`: the step uses `ih` at ALL previous cells            R13
  2. zero: milestone 1; what is left holds by the definition of `alpha`                        rw, `rfl`
  3. succ, right side:
       condition → `if`; then split each trajectory into prefix and last cell                  R1, milestone 3
       the condition now reads: last entry of `Fin.snoc _ _` = j                               R5
       sum over the last cell first (inside); only `j` survives                                R14 → R15
         checkpoint: ⊢ alpha π0 T L (t + 1) j = ∑ x, joint π0 T L (t + 1) (Fin.snoc x j)
  4. succ, both sides: unfold `alpha`, use `ih` under the `∑`, use milestone 2                 R6, R16
         checkpoint: ⊢ L (t + 1) j * ∑ x, (∑ x with x (Fin.last t) = x, joint π0 T L t x) * T x j =
                         ∑ x, joint π0 T L t x * (T (x (Fin.last t)) j * L (t + 1) j)
         (the `x` after `=` is the cell of the OUTER sum; Lean prints both with the same name)
  5. succ, left side: the double sum runs over (cell, prefix that ends there). That is one sum over prefixes:
       condition → `if`, and move the factor `T` inside                                        R1, R17
       sum over the cell first; one cell survives, the last one of the prefix                  R14 → R15
         checkpoint: ⊢ L (t + 1) j * ∑ x, joint π0 T L t x * T (x (Fin.last t)) j =
                         ∑ x, joint π0 T L t x * (T (x (Fin.last t)) j * L (t + 1) j)
  6. Move the factor `L` in, compare term by term                                              R18 → R19 → R10
       (R18 is needed; without R19, `ring` still gets there but complains: see Traps)
-/
-- BEGIN SPEC
theorem alpha_eq_sum_joint {n : ℕ} (π0 : Fin n → ℝ) (T : Fin n → Fin n → ℝ) (L : ℕ → Fin n → ℝ)
    (t : ℕ) (j : Fin n) :
    alpha π0 T L t j = ∑ x : Fin (t + 1) → Fin n with x (Fin.last t) = j, joint π0 T L t x :=
-- END SPEC
  by
  induction t generalizing j with
  | zero =>
    rw [sum_joint_zero]
    rfl
  | succ t ih =>
    rw [Finset.sum_filter, sum_snoc]
    simp only [Fin.snoc_last]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp only [alpha, ih, joint_snoc]
    simp only [Finset.sum_filter, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    ring

/- SKELETON · total_pos_of_succ   (milestone 4: used by `bel_eq_alpha_div`)
  If the total at time `t` were 0, no weight would be left for time `t + 1`.
  1. No entry is negative:   h0 : ∀ t i, 0 ≤ alpha π0 T L t i
       proof: `intro t`, induction on `t` (R13, nothing to generalize). In both cases the entry is, by
       definition, a product of numbers `≥ 0`; in the step one factor is a sum                 R20, R21
  2. Suppose the total at `t` is not positive                                                  R22
  3. Then it is 0:   hz : ∑ k, alpha π0 T L t k = 0                                            R23 with R21
  4. so every entry is 0                                                                       R24
       checkpoint: hz : ∀ i ∈ Finset.univ, alpha π0 T L t i = 0 ⊢ False
  5. so the total at `t + 1` is 0: `simp` with `alpha` and `hz` in `h`                         R25
-/
-- MILESTONE (optional: change or delete)
theorem total_pos_of_succ {n : ℕ} (π0 : Fin n → ℝ) (T : Fin n → Fin n → ℝ) (L : ℕ → Fin n → ℝ)
    (hπ : ∀ i, 0 ≤ π0 i) (hT : ∀ i j, 0 ≤ T i j) (hL : ∀ k i, 0 ≤ L k i) (t : ℕ)
    (h : 0 < ∑ k, alpha π0 T L (t + 1) k) : 0 < ∑ k, alpha π0 T L t k := by
  have h0 : ∀ t i, 0 ≤ alpha π0 T L t i := by
    intro t
    induction t with
    | zero => exact fun i => mul_nonneg (hπ i) (hL 0 i)
    | succ t ih =>
      exact fun i => mul_nonneg (hL (t + 1) i)
        (Finset.sum_nonneg fun k _ => mul_nonneg (ih k) (hT k i))
  by_contra hn
  have hz : ∑ k, alpha π0 T L t k = 0 :=
    le_antisymm (not_lt.1 hn) (Finset.sum_nonneg fun k _ => h0 t k)
  rw [Finset.sum_eq_zero_iff_of_nonneg fun k _ => h0 t k] at hz
  simp [alpha, hz] at h

/- SKELETON · bel_eq_alpha_div   (milestone 5: used by `bel_eq_posterior`)
  Normalizing after every step gives the same as normalizing once at the end. Write S for ∑ i, alpha π0 T L t i.
  1. Induction on `t`, for every cell `j`                                                      R13
  2. zero: true by definition                                                                  `rfl`
  3. succ: milestone 4 gives   hS : 0 < ∑ k, alpha π0 T L t k,   so `ih hS` can be used
  4. One step of `bel`, before its division, is the step of `alpha` divided by S:
       hp : ∀ k, L (t + 1) k * ∑ i, bel π0 T L t i * T i k =
              alpha π0 T L (t + 1) k / ∑ i, alpha π0 T L t i
       proof: take `k`; use `ih hS` and unfold `alpha`                                         R16, R6
              move the `/ S` to the end of each term, then out of the sum                      R26 → R27
              the two sides differ only in where the `/ S` stands                              R28
  5. Unfold `bel` and use `hp` in the numerator and under the `∑`                              R6, R16
  6. Take `/ S` out of the total, then cancel it                                               R27 → R29
       checkpoint before the cancelling, with S written out by Lean:
       ⊢ (alpha π0 T L (t + 1) j / S) / ((∑ i, alpha π0 T L (t + 1) i) / S) =
           alpha π0 T L (t + 1) j / ∑ k, alpha π0 T L (t + 1) k
-/
-- MILESTONE (optional: change or delete)
theorem bel_eq_alpha_div {n : ℕ} (π0 : Fin n → ℝ) (T : Fin n → Fin n → ℝ) (L : ℕ → Fin n → ℝ)
    (hπ : ∀ i, 0 ≤ π0 i) (hT : ∀ i j, 0 ≤ T i j) (hL : ∀ k i, 0 ≤ L k i) (t : ℕ)
    (h : 0 < ∑ k, alpha π0 T L t k) (j : Fin n) :
    bel π0 T L t j = alpha π0 T L t j / ∑ k, alpha π0 T L t k := by
  induction t generalizing j with
  | zero => rfl
  | succ t ih =>
    have hS := total_pos_of_succ π0 T L hπ hT hL t h
    have hp : ∀ k, L (t + 1) k * ∑ i, bel π0 T L t i * T i k =
        alpha π0 T L (t + 1) k / ∑ i, alpha π0 T L t i := by
      intro k
      simp only [ih hS, alpha]
      simp only [div_mul_eq_mul_div]
      rw [← Finset.sum_div, mul_div_assoc]
    simp only [bel, hp]
    rw [← Finset.sum_div, div_div_div_cancel_right₀ hS.ne']

/- SKELETON · bel_eq_posterior
  Replace the `sorry` by `by` and indented tactics.
  1. The total of the filter is the total weight of all trajectories:
       hS : ∑ k, alpha π0 T L t k = ∑ x, joint π0 T L t x
       proof: use `alpha_eq_sum_joint` under the `∑`                                           R16
              grouping trajectories by their last cell loses none                              R30
  2. So the total of the filter is positive: rewrite `hZ` with `hS`, right to left             R31
  3. Milestone 5, then the first theorem for the numerator and `hS` for the denominator        R32, rw
       checkpoint, before `hS`:
       ⊢ (∑ x with x (Fin.last t) = j, joint π0 T L t x) / ∑ k, alpha π0 T L t k = posterior π0 T L t j
  4. That is the definition of `posterior`                                                     `rfl`
-/
-- BEGIN SPEC
theorem bel_eq_posterior {n : ℕ} (π0 : Fin n → ℝ) (T : Fin n → Fin n → ℝ) (L : ℕ → Fin n → ℝ)
    (hπ : ∀ i, 0 ≤ π0 i) (hT : ∀ i j, 0 ≤ T i j) (hL : ∀ k i, 0 ≤ L k i) (t : ℕ)
    (hZ : 0 < ∑ x, joint π0 T L t x) (j : Fin n) :
    bel π0 T L t j = posterior π0 T L t j :=
-- END SPEC
  by
  have hS : ∑ k, alpha π0 T L t k = ∑ x, joint π0 T L t x := by
    simp only [alpha_eq_sum_joint]
    rw [Finset.sum_fiberwise]
  rw [← hS] at hZ
  rw [bel_eq_alpha_div π0 T L hπ hT hL t hZ j]
  rw [alpha_eq_sum_joint π0 T L t j]
  rw [hS]
  rfl

end H222

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. A trajectory of length `t + 2` is a prefix `x` and one more cell `j`, and its weight is the weight of `x` times
    one factor. So the sum over long trajectories that end in `j` groups by the last cell of the prefix, and that
    is what one step of `alpha` computes. For `bel`: a constant factor in all weights cancels when you normalize.
H2. `alpha_eq_sum_joint`: induction on `t` generalizing `j` (R13). In the step, R1 and milestone 3 give a double
    sum with an `if`; swap it (R14) and R15 removes the inner sum. After `ih` do the same on the left side: R1, R17,
    R14, R15. `bel_eq_posterior`: prove `bel = alpha / total` first (milestone 5). Its step needs the previous total
    to be nonzero (R29), and milestone 4 gets that from the later total. Sum the first theorem over `j` with R30.
H3. Step of `alpha_eq_sum_joint`:
      `rw [Finset.sum_filter, sum_snoc]; simp only [Fin.snoc_last]; rw [Finset.sum_comm]`, then
      `simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]`, then `simp only [alpha, ih, joint_snoc]`, then
      `simp only [Finset.sum_filter, Finset.sum_mul, ite_mul, zero_mul]`, and `sum_comm` with `sum_ite_eq` again.
    `joint_snoc`: `rw [h0, Fin.prod_univ_castSucc]; simp only [Fin.succ_castSucc, Fin.succ_last]`, then
      `simp only [Fin.snoc_castSucc, Fin.snoc_last]`.
    `total_pos_of_succ`: `rw [Finset.sum_eq_zero_iff_of_nonneg fun k _ => h0 t k] at hz; simp [alpha, hz] at h`.
    `bel_eq_alpha_div`: in `hp`, `simp only [ih hS, alpha]; simp only [div_mul_eq_mul_div]`; at the end
      `rw [← Finset.sum_div, div_div_div_cancel_right₀ hS.ne']`.
-/
