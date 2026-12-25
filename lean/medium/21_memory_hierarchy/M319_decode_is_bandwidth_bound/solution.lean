/- M319 | When is LLM decode bandwidth-bound? | 20 min | roofline model, LLM decode, Real, max, calc, div_le_div_of_nonneg_left, div_le_div_iff₀, div_lt_div_iff₀, mul_le_mul_of_nonneg_left, positivity, linarith, induction, Finset.sum_range_succ, push_cast, linear_combination, mathlib
GOAL
  On peak P flop/s and bandwidth β byte/s, one dense decode step for a batch of b sequences (N
  parameters of w bytes, kv KV-cache bytes per sequence) does 2·N·b flops, reads w·N + b·kv bytes and
  emits b tokens; its time is the roofline `kTime` below. Prove: (1) tokens/s ≤ β·b / (w·N + b·kv),
  bandwidth over bytes per token; (2) equality below the ridge, 2·N·b·β ≤ P·(w·N + b·kv); (3) a batch
  b₂ with 2·b₂·β ≤ w·P is below the ridge, so every smaller batch b₁ gets fewer tokens/s; (4) T tokens
  with k·(c₀ + t) KV bytes at step t take ≥ (T·(w·N + k·c₀) + k·T·(T − 1)/2) / β s. Each part states
  the positivity it uses: (2) only 0 < P, β; (4) none. (1) is a ceiling and holds always; decode is
  bandwidth-bound, that is, it reaches the ceiling, under the conditions of (2) and (3).
  Two sittings are possible: finish (1) and (2), the ceiling and when it is reached, then (3) and (4).

GUIDE
  Entries R1–R17: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M319

-- BEGIN SPEC
-- Roofline time (s) of a kernel with F flops and Q bytes on peak P flop/s and bandwidth β byte/s.
noncomputable def kTime (P β F Q : ℝ) : ℝ := max (F / P) (Q / β)

-- Dense decode step, batch b: 2 flops per parameter per token; reads w * N weight + b * kv KV bytes.
noncomputable def stepTime (P β N w kv b : ℝ) : ℝ := kTime P β (2 * N * b) (w * N + b * kv)

-- Decode throughput in tokens per second: one token per sequence per step.
noncomputable def tokensPerSec (P β N w kv b : ℝ) : ℝ := b / stepTime P β N w kv b
-- END SPEC

/- SKELETON · tokensPerSec_le
  On paper: a `max` is at least its memory term, and dividing `b` by something larger gives less:
    b / max (compute) (bytes / β)  ≤  b / (bytes / β)  =  β * b / bytes.
  1. Unfold the three definitions, outermost first (one `rw`, three names):       R1
     checkpoint   ⊢ b / max (2 * N * b / P) ((w * N + b * kv) / β) ≤ β * b / (w * N + b * kv)
  2. Chain through the middle term `b / ((w * N + b * kv) / β)`:                  R2
  3. The `≤` step: larger denominator, smaller quotient; three side goals
       `0 ≤ b`, `0 < (w * N + b * kv) / β`, and the `max` fact:                   R3, R4, R4, R5
  4. The `=` step: turn the nested division around, then swap `b * β`:            R6, R7
-/
-- BEGIN SPEC
theorem tokensPerSec_le (P β N w kv b : ℝ) (hβ : 0 < β) (hN : 0 < N) (hw : 0 < w)
    (hkv : 0 < kv) (hb : 0 < b) :
    tokensPerSec P β N w kv b ≤ β * b / (w * N + b * kv) :=
-- END SPEC
  by
    rw [tokensPerSec, stepTime, kTime]
    calc _ ≤ b / ((w * N + b * kv) / β) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (le_max_right _ _)
      -- WHY: `div_div_eq_mul_div` gives `b * β`; the statement writes `β * b`.
      _ = β * b / (w * N + b * kv) := by rw [div_div_eq_mul_div, mul_comm b β]

/- SKELETON · tokensPerSec_eq
  On paper: below the ridge the compute term is the smaller one, so the `max` IS the memory term
  and the bound of Part 1 is reached.
  1. Prove first that the compute term is at most the memory term:
       hle : 2 * N * b / P ≤ (w * N + b * kv) / β
     proof: cross-multiply (uses hP, hβ), then match `h` up to factor order:      R8, R9
     checkpoint   ⊢ 2 * N * b * β ≤ (w * N + b * kv) * P
  2. Unfold the three definitions, then drop the `max` with hle:                 R1, R10
     checkpoint   ⊢ b / ((w * N + b * kv) / β) = β * b / (w * N + b * kv)
  3. Finish as in Part 1's `=` step:                                              R6, R7
-/
-- BEGIN SPEC
theorem tokensPerSec_eq (P β N w kv b : ℝ) (hP : 0 < P) (hβ : 0 < β)
    (h : 2 * N * b * β ≤ P * (w * N + b * kv)) :
    tokensPerSec P β N w kv b = β * b / (w * N + b * kv) :=
-- END SPEC
  by
    have hle : 2 * N * b / P ≤ (w * N + b * kv) / β := by
      rw [div_le_div_iff₀ hP hβ]
      -- WHY: the cross-multiplied form has `(…) * P`, `h` has `P * (…)`; linarith matches them.
      linarith
    rw [tokensPerSec, stepTime, kTime, max_eq_right hle, div_div_eq_mul_div, mul_comm b β]

/- SKELETON · tokensPerSec_lt
  On paper: first, decode at b₂ is below the ridge. Multiply hsmall by N; the weight bytes w·N are
  only part of what a step reads:  2·N·b₂·β ≤ N·(w·P) = P·(w·N) ≤ P·(w·N + b₂·kv).  Then
    tokens/s at b₁  ≤  β·b₁ / (w·N + b₁·kv)  <  β·b₂ / (w·N + b₂·kv)  =  tokens/s at b₂
  by Part 1, a cross-multiplied comparison, and Part 2. Cross-multiplied, the b₁·b₂·kv terms cancel
  and what is left is β·(w·N)·b₁ < β·(w·N)·b₂: the weight bytes are shared by the whole batch.
  1. hb₂ : 0 < b₂  (from hb₁ and hlt)                                              R9
  2. h₂ : 2 * N * b₂ * β ≤ P * (w * N + b₂ * kv), the ridge condition for b₂. Two facts first:
       k₁ : hsmall multiplied by N on the left (`hN.le : 0 ≤ N`)                  R11
       checkpoint   k₁ : N * (2 * b₂ * β) ≤ N * (w * P)
       k₂ : 0 ≤ P * (b₂ * kv)                                                      R4
     then linarith: it reads `N * (w * P)` and `P * (w * N)` as one product        R9
  3. Chain three steps through the two memory roofs:                               R2
       _ ≤ β * b₁ / (w * N + b₁ * kv)    Part 1 at b₁: all six arguments, then hβ hN hw hkv hb₁
       _ < β * b₂ / (w * N + b₂ * kv)    steps 4 and 5
       _ = tokensPerSec P β N w kv b₂    `rw` with Part 2 at b₂: six arguments, then hP hβ h₂
  4. The `<` step: cross-multiply; both denominators are positive:            R12, R4
     checkpoint   ⊢ β * b₁ * (w * N + b₂ * kv) < β * b₂ * (w * N + b₁ * kv)
  5. Multiply `hlt` by the positive factor `β * (w * N)` (R4 proves `0 < …`):     R13
       key : β * (w * N) * b₁ < β * (w * N) * b₂
     then linarith multiplies the products out, so the b₁ * b₂ terms cancel:       R9
-/
-- BEGIN SPEC
theorem tokensPerSec_lt (P β N w kv b₁ b₂ : ℝ) (hP : 0 < P) (hβ : 0 < β) (hN : 0 < N)
    (hw : 0 < w) (hkv : 0 < kv) (hb₁ : 0 < b₁) (hlt : b₁ < b₂)
    (hsmall : 2 * b₂ * β ≤ w * P) :
    tokensPerSec P β N w kv b₁ < tokensPerSec P β N w kv b₂ :=
-- END SPEC
  by
    have hb₂ : 0 < b₂ := by linarith
    -- WHY: the ridge condition for b₂. linarith cannot multiply `hsmall` by `N` itself, and it
    -- needs the KV term `P * (b₂ * kv)` known to be nonnegative.
    have h₂ : 2 * N * b₂ * β ≤ P * (w * N + b₂ * kv) := by
      have k₁ := mul_le_mul_of_nonneg_left hsmall hN.le
      have k₂ : 0 ≤ P * (b₂ * kv) := by positivity
      linarith
    calc _ ≤ β * b₁ / (w * N + b₁ * kv) := tokensPerSec_le P β N w kv b₁ hβ hN hw hkv hb₁
      _ < β * b₂ / (w * N + b₂ * kv) := by
          rw [div_lt_div_iff₀ (by positivity) (by positivity)]
          -- WHY: after cancelling, the difference is a product of four unknowns; linarith cannot
          -- multiply hypotheses itself, so hand it `hlt` scaled by the positive factor.
          have key := mul_lt_mul_of_pos_left hlt (by positivity : 0 < β * (w * N))
          linarith
      -- WHY: Part 2 turns the right side into the memory roof; `rw` then closes by `rfl`.
      _ = tokensPerSec P β N w kv b₂ := by rw [tokensPerSec_eq P β N w kv b₂ hP hβ h₂]

/- SKELETON · generate_time_ge
  On paper: step t reads w * N + k * (c₀ + t) bytes, so it takes at least that over β. Summed over
  t = 0, …, T - 1 this is T * (w * N + k * c₀) + k * (0 + 1 + … + (T - 1)), and the last sum is
  T * (T - 1) / 2. By induction: going from n to n + 1 steps adds exactly the last step's bytes / β.
  1. Induction on T:                                                              R14
  2. T = 0: both sides are 0:                                                     simp
  3. T = n + 1: split the last step off the sum:                                 R15
     checkpoint   ⊢ (↑(n + 1) * (w * N + k * c₀) + k * ↑(n + 1) * (↑(n + 1) - 1) / 2) / β ≤
                      ∑ x ∈ Finset.range n, stepTime P β N w (k * (c₀ + ↑x)) 1 +
                        stepTime P β N w (k * (c₀ + ↑n)) 1
  4. The last step is at least its memory term (R5 sees through `stepTime`, `kTime`):   R5
       hstep : (w * N + 1 * (k * (c₀ + n))) / β ≤ stepTime P β N w (k * (c₀ + n)) 1
  5. Push the casts in, `↑(n + 1)` → `↑n + 1`:                                    R16
     checkpoint   ⊢ ((↑n + 1) * (w * N + k * c₀) + k * (↑n + 1) * (↑n + 1 - 1) / 2) / β ≤
                      (the same right side)
  6. Add `ih` and `hstep`; what is left is a ring identity:                       R17
-/
-- BEGIN SPEC
theorem generate_time_ge (P β N w k c₀ : ℝ) (T : ℕ) :
    ((T : ℝ) * (w * N + k * c₀) + k * T * (T - 1) / 2) / β ≤
      ∑ t ∈ Finset.range T, stepTime P β N w (k * (c₀ + t)) 1 :=
-- END SPEC
  by
    induction T with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      -- WHY: `le_max_right` closes this through the definitions, but the `1 * …` must match
      -- the unfolded `stepTime` (batch size 1) exactly.
      have hstep : (w * N + 1 * (k * (c₀ + n))) / β ≤ stepTime P β N w (k * (c₀ + n)) 1 :=
        le_max_right _ _
      -- WHY: `↑(n + 1)` is one unknown to `ring`; push_cast makes it `↑n + 1`.
      push_cast
      linear_combination ih + hstep

end M319

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Every part is about `max (compute) (memory)`. Parts 1 and 4 only need "a max is at least its
    right side" (`le_max_right`, R5); Part 2 needs "the max IS its right side" (`max_eq_right`, R10).
    Part 3 proves the ridge condition for b₂ from `hsmall`, then chains Part 1 at b₁ and Part 2 at b₂.
H2. Part 1: after `rw [tokensPerSec, stepTime, kTime]`, write
    `calc _ ≤ b / ((w * N + b * kv) / β) := … ` then `_ = β * b / (w * N + b * kv) := …`, using
    `div_le_div_of_nonneg_left` (R3) and `div_div_eq_mul_div` (R6). Part 2: prove `hle` with
    `div_le_div_iff₀ hP hβ` and `linarith`. Part 3: `h₂` from `mul_le_mul_of_nonneg_left` (R11),
    `positivity` and `linarith`; then a three-step `calc`. Part 4: `induction T with`,
    `Finset.sum_range_succ`.
H3. Part 1's `≤` step is `div_le_div_of_nonneg_left (by positivity) (by positivity) (le_max_right _ _)`
    and its `=` step `rw [div_div_eq_mul_div, mul_comm b β]`. Part 2 ends with
    `rw [tokensPerSec, stepTime, kTime, max_eq_right hle, div_div_eq_mul_div, mul_comm b β]`.
    Part 3: `have k₁ := mul_le_mul_of_nonneg_left hsmall hN.le`; the calc steps are
    `tokensPerSec_le P β N w kv b₁ hβ hN hw hkv hb₁`, then `rw [div_lt_div_iff₀ …]`,
    `have key := mul_lt_mul_of_pos_left hlt (by positivity : 0 < β * (w * N))`, `linarith`, then
    `by rw [tokensPerSec_eq P β N w kv b₂ hP hβ h₂]`. Part 4's successor case:
    `rw [Finset.sum_range_succ]`, `hstep` by `le_max_right _ _`, `push_cast`,
    `linear_combination ih + hstep`.
-/
