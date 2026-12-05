/- M354 | Optimal execution under linear impact: TWAP minimises cost | 10-15 min | Finset.sum, Finset.sum_range_succ, induction on ℕ, Cauchy-Schwarz, ℕ→ℝ casts, field_simp, div_le_iff₀, mathlib
GOAL
  A trader buys `X` shares in `N` slices: `v t` shares at step `t` (`t = 0, …, N-1`). Slice `t` pays
  `p0 + g * (shares bought before t) + e * v t` per share, where `p0` is the arrival price, `g` the
  permanent impact (every share bought earlier raises the price by `g`) and `e` the temporary impact
  (the slice's own size raises its price by `e` per share). `cost` is the total cash paid. Prove the
  closed form `cost = p0 * S + g * (S ^ 2 - Q) / 2 + e * Q`, with `S = ∑ v t` and `Q = ∑ v t ^ 2`, and
  that when `g / 2 ≤ e` the TWAP schedule (`X / N` shares in every slice) costs no more than any
  schedule that buys `X` in total, for every slice count `N` (at `N = 0` both costs are `0`).

GUIDE
  Entries R1–R16: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

open Finset

namespace M354

/- MODEL: one parent order, executed slice by slice (risk-neutral Almgren-Chriss).
  · Prices, impacts and share counts are real numbers (`ℝ`): this is a continuous execution model,
    not a tick-level book. No floats.
  · Sign convention: `v t > 0` means the trader BUYS `v t` shares in slice `t` and pays
    `v t * price`; `cost` is the cash paid (cash changes by `-cost`). A negative `v t` is a sale;
    both theorems hold for every schedule `v`.
  · Time is the slice index `t ∈ range N = {0, …, N-1}`, executed in order. The shares bought before
    slice `t` are `∑ s ∈ range t, v s`.
  · Impact is linear. The permanent part `g * (bought so far)` stays in the price for all later
    slices; the temporary part `e * v t` affects only slice `t`'s own price.
  · There is no adversary: the trader chooses the schedule, and every slice fills completely at its
    impact price. Nothing is marked to market; schedules are compared by `cost`.
  · `g / 2 ≤ e` is the stated sign constraint on the frictions. Optimality is `cost (twap X N) ≤
    cost v` for every `v` with the same total: a lower cost, not a profit. `N = 0` is allowed:
    there are no slices, both costs are `0`, and `twap X 0` is `X / 0 = 0` in Lean's `ℝ`.
-/

-- BEGIN SPEC
/-- Cash paid for the schedule `v` over `N` slices, at arrival price `p0`, permanent impact `g` and
  temporary impact `e`. -/
noncomputable def cost (p0 g e : ℝ) (v : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ t ∈ range N, v t * (p0 + g * (∑ s ∈ range t, v s) + e * v t)

/-- The TWAP schedule: `X` shares split equally over `N` slices. -/
noncomputable def twap (X : ℝ) (N : ℕ) : ℕ → ℝ := fun _ => X / N
-- END SPEC

/- SKELETON · cost_eq   (replace `sorry` with `by`, then these steps)
  1. Induction on the number of slices `N`:                                            R1
  2. zero: every sum is over `range 0`; `simp` with `cost` closes it:                  R2
  3. succ n ih:
     a. unfold `cost` and peel the last slice off every sum over `range (n + 1)`, in
        `ih` and in the goal at once:                                                  R3, R4
        Checkpoint: the goal then reads `∑ t ∈ range n, … + v n * (p0 + g * ∑ s ∈ range n, v s
        + e * v n) = …` with no `range (n + 1)` left; the inner `∑ s ∈ range t` is untouched.
     b. replace the `range n` cost sum by its closed form:                             rw [ih]
     c. what is left is a polynomial identity in the atoms `∑ s ∈ range n, v s`,
        `∑ t ∈ range n, v t ^ 2` and `v n`:                                            ring
-/
-- BEGIN SPEC
theorem cost_eq (p0 g e : ℝ) (v : ℕ → ℝ) (N : ℕ) :
    cost p0 g e v N = p0 * (∑ t ∈ range N, v t)
      + g * ((∑ t ∈ range N, v t) ^ 2 - ∑ t ∈ range N, v t ^ 2) / 2
      + e * ∑ t ∈ range N, v t ^ 2 :=
-- END SPEC
  by
    induction N with
    | zero => simp [cost]
    | succ n ih =>
      -- WHY: `Finset.sum_range_succ` peels the last slice off every `range (n + 1)` sum, but leaves
      -- the inner `∑ s ∈ range t` alone (`t` is not a successor), so the left side keeps the
      -- `range n` cost sum that `ih` talks about.
      simp only [cost, Finset.sum_range_succ] at ih ⊢
      rw [ih]
      ring

/- SKELETON · twap_optimal   (replace `sorry` with `by`, then these steps)
  1. Split on the slice count: `N = 0` or `hN : N > 0`:                                R5
     N = 0: every sum is over `range 0`; `simp` with `cost` closes it:                 R2
     The rest is the case `hN : N > 0`.
  2. The slice count as a positive real:
       hN' : (0 : ℝ) < N                                                               R6
  3. The TWAP schedule's two sums: unfold `twap` and sum a constant in one `simp only`
     (`twap` goes in its list next to R7–R9), then clear `/ ↑N`:
       h1 : ∑ t ∈ range N, twap X N t = X                                              R7, R8, R9 → R10
       h2 : ∑ t ∈ range N, twap X N t ^ 2 = X ^ 2 / N                                  R7, R8, R9 → R10
  4. Cauchy-Schwarz for `v` on `range N`, then put `N` and `X` into it:                R11 → R12
       hcs : X ^ 2 ≤ ↑N * ∑ i ∈ range N, v i ^ 2
  5. Divide by `N`:
       hq : X ^ 2 / N ≤ ∑ t ∈ range N, v t ^ 2                                         R13, linarith
  6. Multiply `hq` by the effective temporary impact `e - g / 2`, which is `≥ 0`:
       hm : (e - g / 2) * (X ^ 2 / ↑N) ≤ (e - g / 2) * ∑ t ∈ range N, v t ^ 2         R14
  7. Both costs in closed form, then the TWAP sums and the total:                     R15, then rw [h1, h2, hv]
     Checkpoint: the goal is then `p0 * X + g * (X ^ 2 - X ^ 2 / ↑N) / 2 + e * (X ^ 2 / ↑N) ≤
     p0 * X + g * (X ^ 2 - ∑ t ∈ range N, v t ^ 2) / 2 + e * ∑ t ∈ range N, v t ^ 2`, with no
     `cost` and no `twap` left.
  8. The goal is `hm` rearranged:                                                      R16
-/
-- BEGIN SPEC
theorem twap_optimal (p0 g e X : ℝ) (N : ℕ) (v : ℕ → ℝ) (hge : g / 2 ≤ e)
    (hv : ∑ t ∈ range N, v t = X) :
    cost p0 g e (twap X N) N ≤ cost p0 g e v N :=
-- END SPEC
  by
    -- WHY: at `N = 0` there are no slices and both costs are empty sums. Splitting first gives
    -- `hN : N > 0`, which `field_simp` and `div_le_iff₀` need for the division by `↑N`.
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp [cost]
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have h1 : ∑ t ∈ range N, twap X N t = X := by
      simp only [twap, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp
    have h2 : ∑ t ∈ range N, twap X N t ^ 2 = X ^ 2 / N := by
      simp only [twap, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp
    -- WHY: Cauchy-Schwarz is the whole optimality argument: `(∑ v) ^ 2 ≤ N * ∑ v ^ 2`, with equality
    -- for equal slices. The named arguments pick the set and the function.
    have hcs := sq_sum_le_card_mul_sum_sq (s := range N) (f := v)
    rw [Finset.card_range, hv] at hcs
    have hq : X ^ 2 / N ≤ ∑ t ∈ range N, v t ^ 2 := by
      rw [div_le_iff₀ hN']
      linarith
    -- WHY: the type ascription fixes the factor `a` of `a * b ≤ a * c`; `hq` alone only fixes `b, c`.
    have hm := mul_le_mul_of_nonneg_left hq (by linarith : (0 : ℝ) ≤ e - g / 2)
    rw [cost_eq, cost_eq, h1, h2, hv]
    linarith

end M354

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. (1): one more slice adds `v n * (p0 + g * (bought so far) + e * v n)` to the cost, and the same
    amount to the closed form once `(S + v n) ^ 2` is expanded. (2): by (1), a schedule's cost depends
    on `v` only through `S = X` and `Q = ∑ v t ^ 2`, with coefficient `e - g / 2 ≥ 0` on `Q`. TWAP has
    `Q = X ^ 2 / N`, and Cauchy-Schwarz says `X ^ 2 ≤ N * Q` for every schedule. `N = 0` is a
    separate case with nothing to buy.
H2. (1): `induction N`, then `simp only [cost, Finset.sum_range_succ] at ih ⊢` (R3, R4), `rw [ih]`,
    `ring`. (2): `rcases Nat.eq_zero_or_pos N with rfl | hN` (R5), `simp [cost]` for `N = 0`;
    then `Finset.sum_const`, `Finset.card_range`, `nsmul_eq_mul` and `field_simp` for the TWAP
    sums (R7–R10); `sq_sum_le_card_mul_sum_sq` (R11); `div_le_iff₀` (R13);
    `mul_le_mul_of_nonneg_left` (R14); `rw [cost_eq, cost_eq]` (R15); `linarith` (R16).
H3. (2): `rcases Nat.eq_zero_or_pos N with rfl | hN`, `· simp [cost]`,
    `have hN' : (0 : ℝ) < N := by exact_mod_cast hN`,
    `have h1 : ∑ t ∈ range N, twap X N t = X := by
      simp only [twap, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp`,
    `have hcs := sq_sum_le_card_mul_sum_sq (s := range N) (f := v)`,
    `rw [Finset.card_range, hv] at hcs`,
    `have hq : X ^ 2 / N ≤ ∑ t ∈ range N, v t ^ 2 := by rw [div_le_iff₀ hN']; linarith`,
    `have hm := mul_le_mul_of_nonneg_left hq (by linarith : (0 : ℝ) ≤ e - g / 2)`,
    then `rw [cost_eq, cost_eq, h1, h2, hv]` and `linarith`.
-/
