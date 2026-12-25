/- H165 | Early exercise never improves an American call | 30-60 min | binomial tree, American option, European option, backward induction, induction generalizing, recursive defs, max, le_div_iff₀, field_simp, linear_combination, milestones, mathlib
GOAL
  In an `m`-period binomial tree the stock price `s` moves each period to `u * s` (up) or `d * s`
  (down), and money grows by `1 + r` per period, with `d < 1 + r < u`, `0 ≤ r` and a strike
  `K ≥ 0`. A call pays `callPayoff K s = max (s - K) 0`. With `q = (1 + r - d) / (u - d)`,
  `euro r u d K m s` is the European call's value with `m` periods to go (weight the next up and
  down values by `q` and `1 - q`, divide by `1 + r`), and `amer r u d K m s` is the American
  call's (the same, but at every node the holder may exercise for `callPayoff K s` instead).
  Prove `amer r u d K m s = euro r u d K m s` for every `m` and every real `s`: the right to exercise early
  adds no value. Exercising early can still be as good as waiting, for example when `r = 0`.

GUIDE
  Entries R1–R23: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace H165

/- MODEL: a multi-period binomial tree (the binomial rules of topic 18).
  · Time is a natural number `m` = periods remaining. A node is the current stock price `s : ℝ`
    (any real number; no positivity is assumed). In one period the stock goes from `s` to `u * s`
    (up) or `d * s` (down); `u` and `d` are the gross up and down factors.
  · Money grows by `1 + r` per period (`r` is the riskless per-period rate; money compounds once
    per period, so over `m` periods it grows by `(1 + r) ^ m`). A payment one period away is worth
    today that payment divided by `1 + r`.
  · `q r u d = (1 + r - d) / (u - d)` is the risk-neutral up probability (E155). When
    `d < 1 + r < u` it lies strictly between 0 and 1.
  · A call with strike `K` pays `callPayoff K s = max (s - K) 0` when it is exercised at a node
    with stock price `s`. A European call can be exercised only at the end (`m = 0`). An American
    call can be exercised at any node.
  · Values are computed backward (backward induction): with no period left the call pays its
    payoff; with `m + 1` periods left its value is the `q`-weighted average of the two next values,
    divided by `1 + r`. The American value also compares that continuation value with exercising
    now and takes the larger.
  · All quantities are real numbers, never floats. The stock pays no dividends.
-/

-- BEGIN SPEC
/-- The payoff of a call with strike `K` when the stock ends at price `S`. -/
def callPayoff (K S : ℝ) : ℝ := max (S - K) 0

/-- The risk-neutral up probability of one binomial step. -/
noncomputable def q (r u d : ℝ) : ℝ := (1 + r - d) / (u - d)

/-- The European call's value with `m` periods to go when the stock is at `s`. -/
noncomputable def euro (r u d K : ℝ) : ℕ → ℝ → ℝ
  | 0, s => callPayoff K s
  | m + 1, s =>
      (q r u d * euro r u d K m (u * s) + (1 - q r u d) * euro r u d K m (d * s)) / (1 + r)

/-- The American call's value with `m` periods to go when the stock is at `s`: at every node the
holder takes the larger of exercising now and holding on. -/
noncomputable def amer (r u d K : ℝ) : ℕ → ℝ → ℝ
  | 0, s => callPayoff K s
  | m + 1, s =>
      max (callPayoff K s)
        ((q r u d * amer r u d K m (u * s) + (1 - q r u d) * amer r u d K m (d * s)) / (1 + r))
-- END SPEC

/- SKELETON · q_mem   (replace `sorry` with `by`, then these steps)
  (milestone 1; used by milestones 3 and 4)
  1. The denominator is positive:   hud : 0 < u - d                                        R4
  2. Unfold `q`:                                                                           R1
     Checkpoint: the goal is then `0 < (1 + r - d) / (u - d) ∧ (1 + r - d) / (u - d) < 1`.
  3. Split the `∧`:                                                               constructor
  4. First goal: a quotient of two positive numbers:                                  R2, R4
  5. Second goal: move the denominator across, then finish:                            R3, R4
     Checkpoint: after R3 the goal is `1 + r - d < u - d`.
-/
-- MILESTONE (optional: change or delete)
theorem q_mem {r u d : ℝ} (hd : d < 1 + r) (hu : 1 + r < u) : 0 < q r u d ∧ q r u d < 1 := by
  have hud : 0 < u - d := by linarith
  unfold q
  constructor
  · apply div_pos
    · linarith
    · exact hud
  · rw [div_lt_one hud]
    linarith

/- SKELETON · q_martingale   (replace `sorry` with `by`, then these steps)
  (milestone 2; used by milestone 4. Under `q` the stock grows on average like money.)
  1. The denominator is nonzero:   hud : u - d ≠ 0                                         R5
  2. Unfold `q`:                                                                           R1
  3. Clear the denominator, then `ring`:                                              R6, ring
     Checkpoint: after R6 the goal is
       `(1 + r - d) * u + d * (u - d - (1 + r - d)) = (1 + r) * (u - d)`.
     Without `hud` in the context, R6 cannot clear `u - d` and `ring` fails.
-/
-- MILESTONE (optional: change or delete)
theorem q_martingale {r u d : ℝ} (hdu : d < u) : q r u d * u + (1 - q r u d) * d = 1 + r := by
  -- WHY: `field_simp` clears `u - d` only when this fact is in the context.
  have hud : u - d ≠ 0 := sub_ne_zero.2 hdu.ne'
  unfold q
  field_simp
  ring

/- SKELETON · euro_nonneg   (replace `sorry` with `by`, then these steps)
  (milestone 3; used by milestone 5)
  1. The two weights, from milestone 1:   hq0 : 0 < q r u d,   hq1 : q r u d < 1            R7
  2. Induct on `m`, for every `s`:                                                         R8
  3. Case `0`: `euro r u d K 0 s` is `callPayoff K s`, which is `max (s - K) 0`:           R10
  4. Case `m + 1`: one step of the recursion:                                              R9
     Checkpoint: the goal is then
       `0 ≤ (q r u d * euro r u d K m (u * s) + (1 - q r u d) * euro r u d K m (d * s)) / (1 + r)`.
  5. Drop the positive denominator, then split the sum:                               R11, R12
     Checkpoint: after R11 the goal is
       `0 ≤ q r u d * euro r u d K m (u * s) + (1 - q r u d) * euro r u d K m (d * s)`.
  6. Each product: a nonnegative weight times `ih` at the new price:                  R13, R14
     The weights are strict (`hq0 : 0 < q r u d`), but R13 needs `0 ≤`: pass `hq0.le` and
     `sub_nonneg.2 hq1.le` (R14).
-/
-- MILESTONE (optional: change or delete)
theorem euro_nonneg {r u d K : ℝ} (hd : d < 1 + r) (hu : 1 + r < u) (hr1 : 0 < 1 + r)
    (m : ℕ) (s : ℝ) : 0 ≤ euro r u d K m s := by
  obtain ⟨hq0, hq1⟩ := q_mem hd hu
  induction m generalizing s with
  | zero => exact le_max_right _ _
  | succ m ih =>
    rw [euro]
    apply div_nonneg _ hr1.le
    apply add_nonneg
    · exact mul_nonneg hq0.le (ih _)
    · exact mul_nonneg (sub_nonneg.2 hq1.le) (ih _)

/- SKELETON · euro_lower   (replace `sorry` with `by`, then these steps)
  (milestone 4, the heart of the proof; used by milestone 5. The call is worth at least the
  stock minus the strike discounted over the `m` remaining periods.)
  1. The weights from milestone 1, and milestone 2 (it needs `d < u`, from `hd` and `hu`):    R7
       hq0 : 0 < q r u d,   hq1 : q r u d < 1,   hmart : q r u d * u + (1 - q r u d) * d = 1 + r
     Milestone 2's `{r}` is in none of its explicit arguments, so write `hmart` with its type:
       `have hmart : q r u d * u + (1 - q r u d) * d = 1 + r := q_martingale (by linarith)`
     (or name it, R19: `q_martingale (r := r) (by linarith : d < u)`; the `: d < u` is needed
     there too, since `u` and `d` are implicit). A bare `have hmart := q_martingale …` fails with
     "don't know how to synthesize implicit argument" (it names `r`).
  2. Induct on `m`, for every `s`:                                                         R8
  3. Case `0`: Checkpoint: the goal is `s - K / (1 + r) ^ 0 ≤ euro r u d K 0 s`.
     Simplify the power and the division, then finish as in milestone 3:              R15, R10
  4. Case `m + 1`: one step of the recursion, then move `1 + r` to the left:            R9, R16
     Checkpoint: the goal is then
       `(s - K / (1 + r) ^ (m + 1)) * (1 + r) ≤ q r u d * euro r u d K m (u * s) + (1 - q r u d) * euro r u d K m (d * s)`.
  5. `ih` at the up price and at the down price, each times its weight:               R17, R14
       h1 : q r u d * (u * s - K / (1 + r) ^ m) ≤ q r u d * euro r u d K m (u * s)
       h2 : (1 - q r u d) * (d * s - K / (1 + r) ^ m) ≤ (1 - q r u d) * euro r u d K m (d * s)
  6. Two equations that `linarith` cannot find by itself:
       hk   : K / (1 + r) ^ (m + 1) * (1 + r) = K / (1 + r) ^ m                       R6, ring
         Checkpoint: after R6 the goal is `K * (1 + r) * (1 + r) ^ m = K * (1 + r) ^ (m + 1)`.
       hlin : q r u d * (u * s - K / (1 + r) ^ m) + (1 - q r u d) * (d * s - K / (1 + r) ^ m)
                = (1 + r) * s - K / (1 + r) ^ m                                  R18 with hmart
  7. Finish:                                                                               R4
     Without `hlin`, R4 fails: it would have to multiply `hmart` by `s`.
-/
-- MILESTONE (optional: change or delete)
theorem euro_lower {r u d K : ℝ} (hd : d < 1 + r) (hu : 1 + r < u) (hr1 : 0 < 1 + r)
    (m : ℕ) (s : ℝ) : s - K / (1 + r) ^ m ≤ euro r u d K m s := by
  obtain ⟨hq0, hq1⟩ := q_mem hd hu
  -- WHY: `q_martingale`'s `{r}` is in no explicit argument; the stated type fixes it.
  have hmart : q r u d * u + (1 - q r u d) * d = 1 + r := q_martingale (by linarith)
  -- WHY: `generalizing s`, because the step uses `ih` at `u * s` and at `d * s`.
  induction m generalizing s with
  | zero =>
    rw [pow_zero, div_one]
    exact le_max_left _ _
  | succ m ih =>
    rw [euro, le_div_iff₀ hr1]
    have h1 := mul_le_mul_of_nonneg_left (ih (u * s)) hq0.le
    have h2 := mul_le_mul_of_nonneg_left (ih (d * s)) (sub_nonneg.2 hq1.le)
    have hk : K / (1 + r) ^ (m + 1) * (1 + r) = K / (1 + r) ^ m := by
      field_simp
      ring
    -- WHY: `linarith` cannot multiply `hmart` by `s`; this equation does it.
    have hlin : q r u d * (u * s - K / (1 + r) ^ m) + (1 - q r u d) * (d * s - K / (1 + r) ^ m)
        = (1 + r) * s - K / (1 + r) ^ m := by
      linear_combination s * hmart
    linarith

/- SKELETON · payoff_le_euro   (replace `sorry` with `by`, then these steps)
  (milestone 5; used by american_eq_european. Exercising now never beats the European value.)
  1. hr1 : 0 < 1 + r                                                                       R4
  2. Milestones 4 and 3 at this `m` and `s`. Their explicit arguments do not mention `K`, so
     name it:                                                                             R19
       h1 : s - K / (1 + r) ^ m ≤ euro r u d K m s,   h2 : 0 ≤ euro r u d K m s
  3. The discounted strike is at most the strike. This is where `0 ≤ r` and `0 ≤ K` are used:
       h3 : K / (1 + r) ^ m ≤ K                                                       R21, R20
  4. Unfold `callPayoff`, then split the `max`:                                       R1, R22
     Checkpoint: after R1 the goal is `max (s - K) 0 ≤ euro r u d K m s`.
  5. First goal from `h1` and `h3`; second goal is `h2`:                              R4, exact
-/
-- MILESTONE (optional: change or delete)
theorem payoff_le_euro {r u d K : ℝ} (hd : d < 1 + r) (hu : 1 + r < u) (hr : 0 ≤ r)
    (hK : 0 ≤ K) (m : ℕ) (s : ℝ) : callPayoff K s ≤ euro r u d K m s := by
  have hr1 : 0 < 1 + r := by linarith
  have h1 := euro_lower (K := K) hd hu hr1 m s
  have h2 := euro_nonneg (K := K) hd hu hr1 m s
  -- WHY: the only use of `0 ≤ r` and `0 ≤ K`; with `r < 0` early exercise can pay.
  have h3 : K / (1 + r) ^ m ≤ K := div_le_self hK (one_le_pow₀ (by linarith))
  unfold callPayoff
  apply max_le
  · linarith
  · exact h2

/- SKELETON · american_eq_european   (replace `sorry` with `by`, then these steps)
  The spec line above `-- END SPEC` already ends in `:=`, so write only `by` below it (no second
  `:=`). Prove the milestones first; this proof uses milestone 5 only.
  1. Induct on `m`, for every `s` (the hypothesis is used at `u * s` and at `d * s`):      R8
  2. Case `0`: both sides are `callPayoff K s` by definition:                            rfl
  3. Case `m + 1`: one step of `amer`, then `ih` twice (once per price):                    R9
     Checkpoint: after `rw [amer]` the goal is
       `max (callPayoff K s) ((q r u d * amer r u d K m (u * s) + (1 - q r u d) * amer r u d K m (d * s)) / (1 + r)) = euro r u d K (m + 1) s`.
     Checkpoint: without `generalizing s`, `ih` is `amer r u d K m s = euro r u d K m s` and
       `rw [ih]` fails: the goal has no `amer r u d K m s`.
  4. h := milestone 5 at `m + 1` and `s`; then one step of `euro` in `h` and in the goal:   R9
     Checkpoint: the goal is then
       `max (callPayoff K s) ((q r u d * euro r u d K m (u * s) + (1 - q r u d) * euro r u d K m (d * s)) / (1 + r)) = (q r u d * euro r u d K m (u * s) + (1 - q r u d) * euro r u d K m (d * s)) / (1 + r)`.
  5. The `max` is its right side:                                                         R23
-/
-- BEGIN SPEC
theorem american_eq_european (r u d K : ℝ) (hd : d < 1 + r) (hu : 1 + r < u) (hr : 0 ≤ r)
    (hK : 0 ≤ K) (m : ℕ) (s : ℝ) : amer r u d K m s = euro r u d K m s :=
-- END SPEC
  by
    induction m generalizing s with
    | zero => rfl
    | succ m ih =>
      rw [amer, ih, ih]
      have h := payoff_le_euro hd hu hr hK (m + 1) s
      rw [euro] at h ⊢
      exact max_eq_right h

end H165

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The American value equals the European one if exercising never beats holding:
    `callPayoff K s ≤ euro r u d K (m + 1) s`. That needs `0 ≤ euro` and `s - K ≤ euro`. The second
    follows from the stronger `s - K / (1 + r) ^ m ≤ euro` (stock minus discounted strike), which
    is an induction on `m` for every `s`, and from `K / (1 + r) ^ m ≤ K` when `r ≥ 0`, `K ≥ 0`.
H2. Every induction is `induction m generalizing s with` (R8); each step starts with `rw [euro]`
    or `rw [amer]` (R9). Milestone 4's step: `le_div_iff₀` (R16), then `ih (u * s)` and
    `ih (d * s)` times their weights with `mul_le_mul_of_nonneg_left` (R17), and the identity
    `hlin` by `linear_combination s * hmart` (R18). Milestone 5: `div_le_self` with `one_le_pow₀`
    (R21, R20), then `max_le` (R22). The main step ends with `max_eq_right` (R23).
H3. Milestone 4, case `m + 1`: `rw [euro, le_div_iff₀ hr1]`;
    `have h1 := mul_le_mul_of_nonneg_left (ih (u * s)) hq0.le`, and `h2` the same with `d * s`
    and `(sub_nonneg.2 hq1.le)`; `hk` by `field_simp` then `ring`; `hlin` by
    `linear_combination s * hmart`; then `linarith`. Main theorem, case `m + 1`:
    `rw [amer, ih, ih]`, `have h := payoff_le_euro hd hu hr hK (m + 1) s`, `rw [euro] at h ⊢`,
    `exact max_eq_right h`.
-/
