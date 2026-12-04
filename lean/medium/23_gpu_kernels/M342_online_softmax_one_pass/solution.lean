/- M342 | Online softmax: running max and rescaled sum | 15-20 min | online softmax, Triton kernel model, List.foldl, induction generalizing, List.foldl_cons, Real.exp_add, sub_add_sub_cancel, List.max?, List.sum_map_mul_right, mul_inv_cancel₀, List.sum_pos, mathlib
GOAL
  Online softmax reads one row of scores `x :: xs : List ℝ` (reals, never floats) in a single pass and
  keeps the state `(m, l)`: the running max `m` and the running sum `l` of `exp (y - m)` over the scores
  `y` read so far. `step` reads one score; when the max grows from `m` to `m'` it rescales `l` by
  `exp (m - m')`. A program instance is Triton's name for one launched copy of the kernel; here it owns
  one row and plays the role of the topic's thread, with its loop a `List.foldl` rather than a `∑`.
  `kernel` is pass 1 of one program instance, started at the first score in the state `(x, 1)` (what
  `step` makes of `(-∞, 0)`, so no −∞ is needed). `softmax` is pass 2: `exp (y - m) / l` for each
  score. `xs.foldl max m` is the max of `m` and the scores in `xs`. Prove (1) the fold invariant from
  any start state `(m, l)`; (2) `kernel` returns M and the sum of exp (y − M) over every score y of the
  row (repeats counted), where M is the row max, `(x :: xs).max? = some M` (core's `List.max?`);
  (3) the outputs of `softmax` sum to 1.

BANNED: grind, try?

GUIDE
  Entries R1–R23: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M342

-- BEGIN SPEC
-- One iteration of the online-softmax loop (Triton fused softmax / attention), state `(m_i, l_i)`:
-- `m_ij = tl.maximum(m_i, x)`; `l_i = l_i * tl.exp(m_i - m_ij) + tl.exp(x - m_ij)`; `m_i = m_ij`.
noncomputable def step (s : ℝ × ℝ) (x : ℝ) : ℝ × ℝ :=
  (max s.1 x, s.2 * Real.exp (s.1 - max s.1 x) + Real.exp (x - max s.1 x))

-- Pass 1 of the program instance that owns the row `x :: xs`:
-- `m_i = row[0]; l_i = 1.0; for x in row[1:]: <step>`. Returns `(m_i, l_i)`.
noncomputable def kernel (x : ℝ) (xs : List ℝ) : ℝ × ℝ :=
  xs.foldl step (x, 1)

-- Pass 2, the store: `out[j] = tl.exp(row[j] - m_i) / l_i` for every score of the row.
noncomputable def softmax (x : ℝ) (xs : List ℝ) : List ℝ :=
  (x :: xs).map fun y => Real.exp (y - (kernel x xs).1) / (kernel x xs).2
-- END SPEC

/- SKELETON · foldl_step
  1. Induct on the list, keeping the start state `(m, l)` universal, so
     the hypothesis `ih` works for the state after the first score:          R1
  2. `[]`: nothing read, `exp (m - m) = 1` (automatic)                        simp
  3. `y :: ys`: run the first iteration and unfold `step`; the left side
     is now the fold of `ys` from the state `(max m y, …)`:                  R2, R3
  4. That is `ih` at this new state:                                         R4
  5. Expand the right side's `foldl max`, `map`, `sum` on `y :: ys`; this
     also reads the pair projections `(m, l).1` as `m`:                      R2, R5, R6, R7
  6. Distribute the factor `exp (max m y - M)` and regroup `l * … * …`:      R8, R9
  7. Two rescalings in a row, once for `l`, once for the new term:
     merge exponentials, cancel the middle max                               R10, R10, R11, R11
  8. Regroup the sum; the rewrite closes the goal:                           R12
-/
-- BEGIN SPEC
-- The loop invariant of the kernel: after reading `xs` from the state `(m, l)`, the state is the max
-- `M` of everything read and the old sum, rescaled to `M`, plus the new terms `exp (y - M)`.
theorem foldl_step (xs : List ℝ) (m l : ℝ) :
    xs.foldl step (m, l) =
      (xs.foldl max m, l * Real.exp (m - xs.foldl max m) +
        (xs.map fun y => Real.exp (y - xs.foldl max m)).sum) :=
-- END SPEC
  by
    -- WHY: generalize the start state; after one score it is `(max m y, …)`, not `(m, l)`.
    induction xs generalizing m l with
    | nil => simp
    | cons y ys ih =>
      rw [List.foldl_cons, step, ih]
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      -- WHY: E175 twice: exp (m - a) * exp (a - M) = exp (m - M), for `l` and for the new term.
      rw [add_mul, mul_assoc, ← Real.exp_add, ← Real.exp_add, sub_add_sub_cancel,
        sub_add_sub_cancel, add_assoc]

/- SKELETON · kernel_eq
  1. Turn `(x :: xs).max? = some M` into `List.foldl max x xs = M`:         R13, R14
  2. Unfold `kernel` and use Part 1 at the start state `(x, 1)`:            rw [kernel], rw [foldl_step]
  3. Replace the fold by `M`, also inside the `fun y => …`:                  R15
  4. `1 * exp (x - M)` plus the sum over `xs` is the sum over `x :: xs`
     (automatic)                                                             simp
-/
-- BEGIN SPEC
theorem kernel_eq (x : ℝ) (xs : List ℝ) (M : ℝ) (hM : (x :: xs).max? = some M) :
    kernel x xs = (M, ((x :: xs).map fun y => Real.exp (y - M)).sum) :=
-- END SPEC
  by
    simp only [List.max?, Option.some.injEq] at hM
    rw [kernel, foldl_step, hM]
    simp

/- SKELETON · softmax_sum_one
  1. Unfold `softmax`, then replace `kernel x xs` by Part 2's pair; its
     hypothesis holds by `rfl`, and `_` lets Lean find `M`:                  rw [softmax], R16
  2. Divide → multiply by the inverse, under the `fun`; this also reads
     the pair projections:                                                   R17
  3. Pull the constant factor `l⁻¹` out of the sum:                          R18
  4. `l * l⁻¹ = 1` once `l ≠ 0`, i.e. once `0 < l`:                          R19, R20
  5. A sum of positive terms over a nonempty list is positive: two goals    R21
     every term `exp (…)` is positive                                        R22
     the list `x :: xs` is not empty                                         R23
-/
-- BEGIN SPEC
theorem softmax_sum_one (x : ℝ) (xs : List ℝ) : (softmax x xs).sum = 1 :=
-- END SPEC
  by
    -- WHY: `rfl` proves `(x :: xs).max? = some ?M` by unfolding, which also fixes `?M`.
    rw [softmax, kernel_eq x xs _ rfl]
    simp only [div_eq_mul_inv]
    rw [List.sum_map_mul_right]
    apply mul_inv_cancel₀
    apply ne_of_gt
    apply List.sum_pos
    · simp [Real.exp_pos]
    · simp

end M342

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Part 1 is an induction on `xs`, and the state changes after the first score: the hypothesis must
    hold for every start state. Parts 2 and 3 are Part 1 at `(x, 1)` plus list-sum bookkeeping.
H2. Part 1: `induction xs generalizing m l` (R1), then in the `cons` case `List.foldl_cons`, `step`, `ih`
    (R2–R4); expand the right side (R5–R7); then E175's rescaling twice (R8–R12).
    Part 2: `simp only [List.max?, Option.some.injEq] at hM` (R13, R14), then Part 1.
    Part 3: Part 2 with `rfl` (R16), `div_eq_mul_inv` (R17), `List.sum_map_mul_right` (R18), then
    `mul_inv_cancel₀` and `List.sum_pos` (R19–R23).
H3. Part 1, `cons y ys ih` case: `rw [List.foldl_cons, step, ih]`, then
    `simp only [List.foldl_cons, List.map_cons, List.sum_cons]`, then
    `rw [add_mul, mul_assoc, ← Real.exp_add, ← Real.exp_add, sub_add_sub_cancel, sub_add_sub_cancel, add_assoc]`.
    Part 2: after R13, R14: `rw [kernel, foldl_step, hM]; simp`.
    Part 3: `rw [softmax, kernel_eq x xs _ rfl]; simp only [div_eq_mul_inv]; rw [List.sum_map_mul_right]`,
    then `apply mul_inv_cancel₀; apply ne_of_gt; apply List.sum_pos`, closing the two goals with
    `simp [Real.exp_pos]` and `simp`.
-/
