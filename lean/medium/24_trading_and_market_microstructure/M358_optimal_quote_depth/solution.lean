/- M358 | Optimal quote depth under exponential fill intensity | 15-20 min | Real.exp, Real.add_one_le_exp, Real.add_one_lt_exp, exp_add, multiplying inequalities, le_div_iff₀, strict inequalities, ≠ hypotheses, mathlib
GOAL
  A market maker (MM) quotes at depth `δ` from the mid (its ask is at `mid + δ`). Market orders hit
  the quote at rate `A * exp (-(k * δ))`: `A ≥ 0` is the rate at depth `0` and `k > 0` how fast it
  decays with depth. Each fill earns `δ` against the mid, so the expected revenue rate is
  `rev A k δ = A * exp (-(k * δ)) * δ`. Prove that the depth `δ* = 1 / k` maximises it, with value
  `A * exp (-1) / k`, and that when `A > 0` every other depth earns strictly less.

GUIDE
  Entries R1–R21: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M358

/- MODEL: one quote, its fill rate and its expected revenue rate (risk-neutral core of
  Avellaneda-Stoikov).
  · Prices, depths and rates are real numbers (`ℝ`): this is a continuous model, not a tick grid.
    No floats. `δ` is in price units, `A` in fills per unit time, `k` per price unit.
  · Sign convention: the MM SELLS one unit at the ask `mid + δ` per fill (cash `+(mid + δ)`,
    inventory `-1`), which marked at the mid earns `δ`. The bid at `mid - δ` is the mirror image
    and has the same formula.
  · The depth may be any real number. `δ ≤ 0` (a quote at or through the mid) earns `≤ 0`, and
    both theorems still hold for it.
  · Fills: market orders hit a quote at depth `δ` as a Poisson stream with intensity
    `A * exp (-(k * δ))`. The expected revenue rate (intensity times `δ`) is frozen as `rev`; the
    probability theory behind it is not part of the problem.
  · Risk-neutral: no inventory penalty, no adverse selection, the mid does not move. Time does
    not appear; `rev` is a rate.
  · Optimality is `∀ δ, rev A k δ ≤ rev A k (1 / k)`: a bound on the expected rate, not a profit
    claim. Stated sign constraints: `0 ≤ A` (`0 < A` for strictness) and `0 < k`.
  · Why `ℝ` and not integer ticks: this is a finance-theory problem, not a trading-system one. The
    topic's tick rule covers books and ledgers; a closed-form rate model like this one is exempt,
    and it is used only through the frozen formula `rev`. Nothing here says quoting makes money:
    `rev ≤ 0` whenever `δ ≤ 0` or `A = 0`.
-/

-- BEGIN SPEC
/-- Expected spread revenue per unit time of a quote at depth `δ`: fill intensity
  `A * exp (-(k * δ))` times the `δ` earned per fill. -/
noncomputable def rev (A k δ : ℝ) : ℝ := A * Real.exp (-(k * δ)) * δ
-- END SPEC

/- SKELETON · depth_optimal   (replace `sorry` with `by`, then these steps)
  1. The value at `1 / k`, as a `have`:
       hv : rev A k (1 / k) = A * Real.exp (-1) / k
     proof: unfold `rev`, cancel `k * (1 / k)` with `k ≠ 0`, then `ring`               R1, R2 → R4, ring
  2. The first conjunct is `hv`; the second gets a fresh `δ`:                          R5
  3. Replace `rev A k (1 / k)` by its value, then unfold `rev`:                        rw [hv], R1
     Checkpoint: the goal is then `A * Real.exp (-(k * δ)) * δ ≤ A * Real.exp (-1) / k`,
     with no `rev` left.
  4. The tangent-line bound `x + 1 ≤ exp x` at `x = k * δ - 1`:                        R6, linarith
       h1 : k * δ ≤ Real.exp (k * δ - 1)
  5. The two exponentials multiply to `exp (-1)`:                                      R8 → R9
       h2 : Real.exp (k * δ - 1) * Real.exp (-(k * δ)) = Real.exp (-1)
  6. Multiply `h1` on the right by `Real.exp (-(k * δ))`, which is `≥ 0`:              rw [← h2], R11, R10, R3
       h3 : k * δ * Real.exp (-(k * δ)) ≤ Real.exp (-1)
  7. Multiply `h3` on the left by `A ≥ 0`:                                             R13
  8. Clear `/ k` from the goal; it is then the last fact rearranged:                   R15, R17
     Checkpoint: after R15 the goal is `A * Real.exp (-(k * δ)) * δ * k ≤ A * Real.exp (-1)`.
-/
-- BEGIN SPEC
theorem depth_optimal (A k : ℝ) (hA : 0 ≤ A) (hk : 0 < k) :
    rev A k (1 / k) = A * Real.exp (-1) / k ∧ ∀ δ : ℝ, rev A k δ ≤ rev A k (1 / k) :=
-- END SPEC
  by
    have hv : rev A k (1 / k) = A * Real.exp (-1) / k := by
      unfold rev
      rw [mul_one_div_cancel hk.ne']
      ring
    refine ⟨hv, fun δ => ?_⟩
    rw [hv]
    unfold rev
    -- WHY: `x + 1 ≤ exp x` at `x = k * δ - 1` is the whole optimality argument; the shift by `-1`
    -- makes the bound touch at `k * δ = 1`, i.e. at `δ = 1 / k`.
    have h1 : k * δ ≤ Real.exp (k * δ - 1) := by
      have h := Real.add_one_le_exp (k * δ - 1)
      linarith
    have h2 : Real.exp (k * δ - 1) * Real.exp (-(k * δ)) = Real.exp (-1) := by
      rw [← Real.exp_add]
      ring_nf
    have h3 : k * δ * Real.exp (-(k * δ)) ≤ Real.exp (-1) := by
      rw [← h2]
      exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    have h4 := mul_le_mul_of_nonneg_left h3 hA
    -- WHY: clear `/ k` from the goal rather than dividing `h4`: `linarith` matches `A * c / k`
    -- and `A * (c / k)` as different atoms, but products in any order are fine.
    rw [le_div_iff₀ hk]
    linarith

/- SKELETON · depth_unique   (replace `sorry` with `by`, then these steps)
  1. Replace `rev A k (1 / k)` by its value, using the first conjunct of
     `depth_optimal` (it needs `0 ≤ A`: R3), then unfold `rev`:                        R21, R1
  2. The point of the hypothesis `δ ≠ 1 / k`:
       hne : k * δ - 1 ≠ 0
     proof: assume `k * δ - 1 = 0`, turn the goal `False` into `δ = 1 / k`,
     clear the division, finish:                                                       R18 → R19 → R20, linarith
     Checkpoint: after R20 the goal is `δ * k = 1`.
  3. As steps 4–8 of `depth_optimal`, with every `≤` strict:
       h1 : k * δ < Real.exp (k * δ - 1)                                               R7, linarith
       h2 : Real.exp (k * δ - 1) * Real.exp (-(k * δ)) = Real.exp (-1)                 R8 → R9
       h3 : k * δ * Real.exp (-(k * δ)) < Real.exp (-1)                                rw [← h2], R12, R10
     then multiply by `A > 0`, clear `/ k`, finish:                                    R14, R16, R17
-/
-- BEGIN SPEC
theorem depth_unique (A k δ : ℝ) (hA : 0 < A) (hk : 0 < k) (hδ : δ ≠ 1 / k) :
    rev A k δ < rev A k (1 / k) :=
-- END SPEC
  by
    rw [(depth_optimal A k hA.le hk).1]
    unfold rev
    -- WHY: `Real.add_one_lt_exp` is strict only away from `0`; `δ ≠ 1 / k` is that condition.
    have hne : k * δ - 1 ≠ 0 := by
      intro h
      apply hδ
      rw [eq_div_iff hk.ne']
      linarith
    have h1 : k * δ < Real.exp (k * δ - 1) := by
      have h := Real.add_one_lt_exp hne
      linarith
    have h2 : Real.exp (k * δ - 1) * Real.exp (-(k * δ)) = Real.exp (-1) := by
      rw [← Real.exp_add]
      ring_nf
    have h3 : k * δ * Real.exp (-(k * δ)) < Real.exp (-1) := by
      rw [← h2]
      exact mul_lt_mul_of_pos_right h1 (Real.exp_pos _)
    have h4 := mul_lt_mul_of_pos_left h3 hA
    rw [lt_div_iff₀ hk]
    linarith

end M358

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The whole proof is the tangent-line bound `x + 1 ≤ exp x` (strict when `x ≠ 0`) at
    `x = k * δ - 1`: it gives `k * δ ≤ exp (k * δ - 1) = exp (-1) * exp (k * δ)`, so
    `k * δ * exp (-(k * δ)) ≤ exp (-1)`. Multiply by `A`, divide by `k`. `δ ≠ 1 / k` is exactly
    `k * δ - 1 ≠ 0`, the hypothesis the strict version needs.
H2. `Real.add_one_le_exp` (R6) / `Real.add_one_lt_exp` (R7); `rw [← Real.exp_add]` then `ring_nf`
    (R8, R9); `mul_le_mul_of_nonneg_right` / `mul_lt_mul_of_pos_right` with `Real.exp_pos` (R10–R12);
    `mul_le_mul_of_nonneg_left` / `mul_lt_mul_of_pos_left` (R13, R14); `le_div_iff₀` / `lt_div_iff₀`
    (R15, R16); `linarith` (R17). The value: `mul_one_div_cancel hk.ne'` (R2, R4).
H3. `have h1 : k * δ ≤ Real.exp (k * δ - 1) := by have h := Real.add_one_le_exp (k * δ - 1); linarith`,
    `have h3 : k * δ * Real.exp (-(k * δ)) ≤ Real.exp (-1) := by
      rw [← h2]; exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le`,
    `have h4 := mul_le_mul_of_nonneg_left h3 hA`, `rw [le_div_iff₀ hk]`, `linarith`.
    Strict: `rw [(depth_optimal A k hA.le hk).1]`, and
    `have hne : k * δ - 1 ≠ 0 := by intro h; apply hδ; rw [eq_div_iff hk.ne']; linarith`.
-/
