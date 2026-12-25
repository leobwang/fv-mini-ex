/- H164 | The Cox-Ross-Rubinstein formula | 1-1.5 h | binomial model, CRR, backward induction, risk-neutral pricing, induction generalizing, Finset.sum_range_succ, Pascal's rule, Nat.choose, ℕ subtraction, Finset.sum_congr, mathlib
GOAL
  In the m-period binomial tree (MODEL below), `euroV r u d g m s` is the value, found by backward
  induction, of a European claim paying `g S` at expiry, when the stock is at `s` and `m` periods
  remain; `q r u d = (1 + r - d) / (u - d)` is the risk-neutral up probability (between 0
  and 1 only if `d ≤ 1 + r ≤ u`; otherwise just a weight) and `m.choose j` is "m choose j".
  Prove the Cox-Ross-Rubinstein closed form, for every real `r`, `u`, `d`:
    euroV r u d g m s = (∑ j ≤ m, (m choose j) q^j (1 - q)^(m - j) g(u^j d^(m - j) s)) / (1 + r)^m.

GUIDE
  Entries R1–R28: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace H164

/- MODEL: the recombining m-period binomial tree (topic 18).
  · Time runs in periods. `m : ℕ` is the number of periods left until the claim expires.
  · The stock's price `s` is any real number (no positivity is assumed). Over one period it is
    multiplied by the up factor `u` or by the down factor `d`. The tree recombines: up then down
    and down then up both lead to `u * d * s`, so after `m` periods with `j` ups the price is
    `u ^ j * d ^ (m - j) * s`.
  · The bond pays the gross return `1 + r` per period (`r` is the per-period interest rate,
    compounded once per period). Discounting divides by `1 + r` once per period, so `m` periods
    divide by `(1 + r) ^ m`.
  · `q r u d = (1 + r - d) / (u - d)` is the risk-neutral up probability (E155). A claim pays
    `g S` at expiry when the stock is at `S` (a call is `g S = max (S - K) 0`).
  · Its value one period earlier is the one-step risk-neutral price (M282): `q` times the value
    after an up move, plus `1 - q` times the value after a down move, divided by `1 + r`.
    `euroV` applies this step `m` times, from expiry back to today.
  · The formula is algebra: it holds for every real `r`, `u`, `d`, so the theorem has no
    hypotheses. The usual `-1 < r` and `d < 1 + r < u` make `q` a probability (and the price
    arbitrage-free), but the proof never needs them.
  · `-` on `ℕ` stops at 0 (`2 - 5 = 0`). In the formula, `m - j` with `j ≤ m` is the number of
    down moves. All values are real numbers, never floats.
-/

-- BEGIN SPEC
/-- The risk-neutral up probability of one binomial step. -/
noncomputable def q (r u d : ℝ) : ℝ := (1 + r - d) / (u - d)

/-- The value of a European claim with payoff `g` at expiry, when the stock is at `s` and `m`
periods remain: at expiry it is `g s`; one period earlier it is the risk-neutral average of the
values after an up move and after a down move, discounted by `1 + r`. -/
noncomputable def euroV (r u d : ℝ) (g : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, s => g s
  | m + 1, s =>
      (q r u d * euroV r u d g m (u * s) + (1 - q r u d) * euroV r u d g m (d * s)) / (1 + r)
-- END SPEC

/- SKELETON · node_shift   (replace `sorry` with `by`, then these steps)
  (milestone 1: the tree recombines; used by `crr_formula`, step 4)
  1. Split the `∧`:                                                                constructor
  2. Up move: the exponent `m + 1 - (j + 1)` is `m - j`:                          R1
     Checkpoint: the goal is then `u ^ j * d ^ (m - j) * (u * s) = u ^ (j + 1) * d ^ (m - j) * s`.
     finish:                                                                       R3
  3. Down move: `m + 1 - j` is `m - j + 1`, because `j ≤ m`:                       R2 (with hj)
     Checkpoint: the goal is then `u ^ j * d ^ (m - j) * (d * s) = u ^ j * d ^ (m - j + 1) * s`.
     finish:                                                                       R3
-/
-- MILESTONE (optional: change or delete)
theorem node_shift (u d s : ℝ) (m j : ℕ) (hj : j ≤ m) :
    u ^ j * d ^ (m - j) * (u * s) = u ^ (j + 1) * d ^ (m + 1 - (j + 1)) * s ∧
      u ^ j * d ^ (m - j) * (d * s) = u ^ j * d ^ (m + 1 - j) * s := by
  constructor
  · rw [Nat.add_sub_add_right]
    ring
  · -- WHY: `m + 1 - j = m - j + 1` needs `j ≤ m`: at `j = m + 1` the left is 0, the right 1.
    rw [Nat.sub_add_comm hj]
    ring

/- SKELETON · coeff_pascal   (replace `sorry` with `by`, then these steps)
  (milestone 2: one binomial weight of level m + 1 from two of level m; used by milestone 3)
  1. Pascal's rule on the left coefficient, the cast into the sum, the exponent:  R4, R5, R1
     Checkpoint: the goal is then
       `(↑(m.choose j) + ↑(m.choose (j + 1))) * p ^ (j + 1) * (1 - p) ^ (m - j) = p * (↑(m.choose j) * p ^ j * (1 - p) ^ (m - j)) + (1 - p) * (↑(m.choose (j + 1)) * p ^ (j + 1) * (1 - p) ^ (m - (j + 1)))`.
     What is left: `m.choose (j + 1)` carries `(1 - p) ^ (m - j)` on the left and
     `(1 - p) * (1 - p) ^ (m - (j + 1))` on the right. Equal when `j < m`; when `j ≥ m` the
     coefficient is 0.
  2. Two cases:                                                                    R6 (on j and m)
  3. Case `h : j < m`: write `m - j` as `m - (j + 1) + 1`, then finish:            R7, R3
  4. Case `h : j ≥ m`: `m.choose (j + 1)` is 0 (the `<` fact by omega), then finish:   R8, R9, R3
     Checkpoint: after R8 and R9 the goal is
       `(↑(m.choose j) + 0) * p ^ (j + 1) * (1 - p) ^ (m - j) = p * (↑(m.choose j) * p ^ j * (1 - p) ^ (m - j)) + (1 - p) * (0 * p ^ (j + 1) * (1 - p) ^ (m - (j + 1)))`.
-/
-- MILESTONE (optional: change or delete)
theorem coeff_pascal (p : ℝ) (m j : ℕ) :
    ((m + 1).choose (j + 1) : ℝ) * p ^ (j + 1) * (1 - p) ^ (m + 1 - (j + 1)) =
      p * ((m.choose j : ℝ) * p ^ j * (1 - p) ^ (m - j)) +
        (1 - p) * ((m.choose (j + 1) : ℝ) * p ^ (j + 1) * (1 - p) ^ (m - (j + 1))) := by
  rw [Nat.choose_succ_succ', Nat.cast_add, Nat.add_sub_add_right]
  rcases Nat.lt_or_ge j m with h | h
  · rw [show m - j = m - (j + 1) + 1 by omega]
    ring
  · -- WHY: past the top of the tree the exponents no longer match, but the coefficient is 0.
    rw [Nat.choose_eq_zero_of_lt (by omega : m < j + 1), Nat.cast_zero]
    ring

/- SKELETON · pascal_step   (replace `sorry` with `by`, then these steps)
  (milestone 3: one period of backward induction on the weights; used by `crr_formula`, step 5)
  Prove milestone 2 first.
  1. Right side: split off the term `j = 0`. The `_ (m + 1)` makes `rw` skip the two left sums,
     which run over `range (m + 1)`:                                    R10, R12: Finset.sum_range_succ' _ (m + 1)
     Checkpoint: the right side is then
       `∑ k ∈ Finset.range (m + 1), ↑((m + 1).choose (k + 1)) * p ^ (k + 1) * (1 - p) ^ (m + 1 - (k + 1)) * F (k + 1) + ↑((m + 1).choose 0) * p ^ 0 * (1 - p) ^ (m + 1 - 0) * F 0`.
  2. Inside that sum, milestone 2 on every term, then split it into two sums:     R13, R14
  3. Four rewrites; each one hits the first sum over `range (m + 1)` still left (R12):
       top split (R11) of the first left sum,  bottom split (R10) of the second left sum,
       top split (R11) of the first right sum, top split (R11) of the second right sum.
     All four take the explicit `_ m`.                                            R11, R10, R12
     Checkpoint: every sum then runs over `Finset.range m`; the second right sum has the extra
       term `(1 - p) * (↑(m.choose (m + 1)) * p ^ (m + 1) * (1 - p) ^ (m - (m + 1))) * F (m + 1)`.
  4. Move `p` and `1 - p` into the left sums:                                      R15
  5. Bracket every product the same way, and remove `m.choose (m + 1)`:            R16, R17
     (Neither is strictly needed: step 6's `simp` also knows R17, and step 7's `ring` falls back
     to `ring_nf`, which brackets inside the sums by itself. With step 5 the goal closes in
     `ring`'s first, strict pass, `ring1`, and the edge terms read as in the checkpoint.)
  6. Clean the edge terms:                                                         R18
     Checkpoint: the edge terms are then `p * (p ^ m * F (m + 1))` (twice),
       `(1 - p) * ((1 - p) ^ m * F 0)` on the left and `(1 - p) ^ (m + 1) * F 0` on the right.
  7. Finish (the matching sums are now identical):                                 R19
-/
-- MILESTONE (optional: change or delete)
theorem pascal_step (p : ℝ) (m : ℕ) (F : ℕ → ℝ) :
    p * ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * p ^ j * (1 - p) ^ (m - j) * F (j + 1) +
        (1 - p) * ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * p ^ j * (1 - p) ^ (m - j) * F j =
      ∑ j ∈ Finset.range (m + 1 + 1),
        ((m + 1).choose j : ℝ) * p ^ j * (1 - p) ^ (m + 1 - j) * F j := by
  rw [Finset.sum_range_succ' _ (m + 1)]
  simp only [coeff_pascal, add_mul, Finset.sum_add_distrib]
  -- WHY: each `rw` hits the first sum over `range (m + 1)` that is left, so the order matters.
  rw [Finset.sum_range_succ _ m, Finset.sum_range_succ' _ m, Finset.sum_range_succ _ m,
    Finset.sum_range_succ _ m]
  rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
  simp only [mul_assoc, Nat.choose_succ_self]
  simp
  ring

/- SKELETON · crr_formula   (replace `sorry` with `by`, then these steps)
  Prove milestones 1 and 3 first.
  1. Induction on `m`, for every stock price `s`:                                  R20
  2. Case `zero`: `simp` with the name `euroV` closes it.
  3. Case `succ m ih`: unfold one period, then use `ih` at `u * s` and at `d * s`:  R21, R22
     Checkpoint: the left side is then
       `(q r u d * ((∑ j ∈ Finset.range (m + 1), ↑(m.choose j) * q r u d ^ j * (1 - q r u d) ^ (m - j) * g (u ^ j * d ^ (m - j) * (u * s))) / (1 + r) ^ m) + (1 - q r u d) * ((∑ j ∈ Finset.range (m + 1), ↑(m.choose j) * q r u d ^ j * (1 - q r u d) ^ (m - j) * g (u ^ j * d ^ (m - j) * (d * s))) / (1 + r) ^ m)) / (1 + r)`.
  4. Rename the nodes inside the two sums, as two `have`s. Their statements, ready to paste
     (keep each second line indented more than its `have`):
       have hA : ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * q r u d ^ j * (1 - q r u d) ^ (m - j) * g (u ^ j * d ^ (m - j) * (u * s)) =
           ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * q r u d ^ j * (1 - q r u d) ^ (m - j) * g (u ^ (j + 1) * d ^ (m + 1 - (j + 1)) * s) := by
       have hB : ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * q r u d ^ j * (1 - q r u d) ^ (m - j) * g (u ^ j * d ^ (m - j) * (d * s)) =
           ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * q r u d ^ j * (1 - q r u d) ^ (m - j) * g (u ^ j * d ^ (m + 1 - j) * s) := by
     proof of each: compare the sums term by term (`intro j hj`), turn `hj` into `j < m + 1`,
     then rewrite with milestone 1 (`.1` for hA, `.2` for hB; its `j ≤ m` by omega):  R23, R24
     Then `rw [hA, hB]`.
  5. Merge the two sums into one with milestone 3, read right to left. Its `p` is `q r u d`, and
     its `F` is the payoff at the node with `j` ups after `m + 1` periods:              R25
       F := fun j => g (u ^ j * d ^ (m + 1 - j) * s)
     Checkpoint: the right side is then
       `(q r u d * ∑ j ∈ Finset.range (m + 1), ↑(m.choose j) * q r u d ^ j * (1 - q r u d) ^ (m - j) * g (u ^ (j + 1) * d ^ (m + 1 - (j + 1)) * s) + (1 - q r u d) * ∑ j ∈ Finset.range (m + 1), ↑(m.choose j) * q r u d ^ j * (1 - q r u d) ^ (m - j) * g (u ^ j * d ^ (m + 1 - j) * s)) / (1 + r) ^ (m + 1)`.
  6. The discount: split `(1 + r) ^ (m + 1)` into `(1 + r) ^ m * (1 + r)` (give R26 its base,
     `pow_succ (1 + r)`), then into two divisions:                                 R26, R27
     Checkpoint: the right side is then
       `(q r u d * ∑ j ∈ Finset.range (m + 1), ↑(m.choose j) * q r u d ^ j * (1 - q r u d) ^ (m - j) * g (u ^ (j + 1) * d ^ (m + 1 - (j + 1)) * s) + (1 - q r u d) * ∑ j ∈ Finset.range (m + 1), ↑(m.choose j) * q r u d ^ j * (1 - q r u d) ^ (m - j) * g (u ^ j * d ^ (m + 1 - j) * s)) / (1 + r) ^ m / (1 + r)`.
     finish:                                                                       R28
-/
-- BEGIN SPEC
theorem crr_formula (r u d : ℝ) (g : ℝ → ℝ) (m : ℕ) (s : ℝ) :
    euroV r u d g m s =
      (∑ j ∈ Finset.range (m + 1),
          (m.choose j : ℝ) * q r u d ^ j * (1 - q r u d) ^ (m - j) * g (u ^ j * d ^ (m - j) * s))
        / (1 + r) ^ m :=
-- END SPEC
  by
    induction m generalizing s with
    | zero => simp [euroV]
    | succ m ih =>
      rw [euroV, ih, ih]
      have hA : ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * q r u d ^ j * (1 - q r u d) ^ (m - j) *
            g (u ^ j * d ^ (m - j) * (u * s)) =
          ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * q r u d ^ j * (1 - q r u d) ^ (m - j) *
            g (u ^ (j + 1) * d ^ (m + 1 - (j + 1)) * s) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.mem_range] at hj
        rw [(node_shift u d s m j (by omega)).1]
      have hB : ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * q r u d ^ j * (1 - q r u d) ^ (m - j) *
            g (u ^ j * d ^ (m - j) * (d * s)) =
          ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * q r u d ^ j * (1 - q r u d) ^ (m - j) *
            g (u ^ j * d ^ (m + 1 - j) * s) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.mem_range] at hj
        rw [(node_shift u d s m j (by omega)).2]
      rw [hA, hB, ← pascal_step (q r u d) m (fun j => g (u ^ j * d ^ (m + 1 - j) * s))]
      -- WHY: `ring` alone expands `(1 + r) ^ (m + 1)` and cannot match it with `(1 + r) ^ m`.
      rw [pow_succ (1 + r), ← div_div]
      ring

end H164

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Induct on `m` for every `s`. One period back, the induction hypothesis gives two sums of
    level `m`: one over the nodes reached after an up move, one after a down move. Rename those
    nodes as nodes of level `m + 1` (the tree recombines), then merge the two sums with Pascal's
    rule `C(m+1, j+1) = C(m, j) + C(m, j+1)`: that merge is milestone 3, and the only real work.
H2. Milestone 2: `Nat.choose_succ_succ'`, `Nat.cast_add`, `Nat.add_sub_add_right` (R4, R5, R1),
    then cases `j < m` / `j ≥ m` (R6). Milestone 3: split off `j = 0` on the right
    (`Finset.sum_range_succ'`, R10), milestone 2 under the sum (`simp only`, R13), split the
    edges off the four remaining sums (R10, R11, in the order R12 explains), `Finset.mul_sum`,
    `simp only [mul_assoc, Nat.choose_succ_self]`, `simp`, `ring`. Main proof: R20–R22,
    `Finset.sum_congr rfl` with milestone 1 (R23, R24), milestone 3 backwards (R25), R26–R28.
H3. Milestone 3, step 3: `rw [Finset.sum_range_succ _ m, Finset.sum_range_succ' _ m,
    Finset.sum_range_succ _ m, Finset.sum_range_succ _ m]`, then
    `rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]`.
    Main proof: `induction m generalizing s with | zero => simp [euroV] | succ m ih => ?_`, then
    `rw [euroV, ih, ih]`, hA and hB, `rw [hA, hB, ← pascal_step (q r u d) m (fun j => g (u ^ j *
    d ^ (m + 1 - j) * s))]`, and `rw [pow_succ (1 + r), ← div_div]; ring`.
-/
