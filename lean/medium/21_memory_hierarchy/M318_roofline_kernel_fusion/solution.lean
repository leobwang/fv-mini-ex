/- M318 | Roofline: kernel fusion never hurts | 15-20 min | roofline model, kernel fusion, Real, max, max_le, le_max_left, le_max_right, max_eq_right, add_div, sub_div, add_le_add, div_nonneg, div_le_div_iff₀, linarith, ring, mathlib
GOAL
  A kernel doing F flops and moving Q bytes, on peak P > 0 flop/s and bandwidth β > 0 byte/s, takes
  `kTime P β F Q = max (F / P) (Q / β)` seconds. Fusing (F₁, Q₁) with (F₂, Q₂) keeps the X ≥ 0 bytes
  kernel 1 passes to kernel 2 on chip. Prove fused ≤ time₁ + time₂, saving exactly 2 * X / β if all 3 are bandwidth-bound.

GUIDE
  Entries R1–R14: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M318

-- BEGIN SPEC
-- The ridge point (flop per byte): the intensity F / Q at which F / P = Q / β (compute = transfer time).
noncomputable def ridge (P β : ℝ) : ℝ := P / β

-- Roofline time in seconds of a kernel doing F flops and moving Q bytes, on peak P flop/s and
-- bandwidth β byte/s: compute and transfer overlap, so the longer of the two is the time.
noncomputable def kTime (P β F Q : ℝ) : ℝ := max (F / P) (Q / β)

-- A kernel moving Q > 0 bytes is bandwidth-bound when its intensity F / Q is at most the ridge.
def bandwidthBound (P β F Q : ℝ) : Prop := F / Q ≤ ridge P β
-- END SPEC

/- SKELETON · fusion_never_hurts
  On paper: the fused time is the larger of its compute time and its transfer time, so bound each
  one by the unfused total. Compute: (F₁ + F₂) / P = F₁ / P + F₂ / P, and each term is at most its
  own kernel's `max`. Transfer: (Q₁ + Q₂ - 2 * X) / β = Q₁ / β + Q₂ / β - 2 * X / β; the saved term
  2 * X / β is ≥ 0, and each Qᵢ / β is at most its own kernel's `max`.
  1. Unfold `kTime` (all three):                                          R1
     checkpoint   ⊢ max ((F₁ + F₂) / P) ((Q₁ + Q₂ - 2 * X) / β) ≤
                      max (F₁ / P) (Q₁ / β) + max (F₂ / P) (Q₂ / β)
  2. Split the `max` on the left into a compute goal and a transfer goal:  R2
  3. Compute goal: split the division over the sum                        R3
     checkpoint   ⊢ F₁ / P + F₂ / P ≤ max (F₁ / P) (Q₁ / β) + max (F₂ / P) (Q₂ / β)
       R4 on `F₁ / P` `Q₁ / β` and on `F₂ / P` `Q₂ / β`, then add the two   R4, R5
  4. Transfer goal: split the difference, then the sum                    R6, R3
     checkpoint   ⊢ Q₁ / β + Q₂ / β - 2 * X / β ≤
                      max (F₁ / P) (Q₁ / β) + max (F₂ / P) (Q₂ / β)
       h0 : 0 ≤ 2 * X / β       (`0 ≤ 2 * X` by linarith from hX; hβ)     R7
       R8 on `F₁ / P` `Q₁ / β` and on `F₂ / P` `Q₂ / β`                   R8
       add up (it cannot do steps R6 and R3 for you)                      R9
-/
-- BEGIN SPEC
theorem fusion_never_hurts (P β F₁ Q₁ F₂ Q₂ X : ℝ) (hβ : 0 < β) (hX : 0 ≤ X) :
    kTime P β (F₁ + F₂) (Q₁ + Q₂ - 2 * X) ≤ kTime P β F₁ Q₁ + kTime P β F₂ Q₂ :=
-- END SPEC
  by
    unfold kTime
    apply max_le
    · -- compute time: each kernel's share is at most its own `max`
      rw [add_div]
      exact add_le_add (le_max_left _ _) (le_max_left _ _)
    · -- WHY: `linarith` sees `(Q₁ + Q₂ - 2 * X) / β` as one unknown; split it first.
      rw [sub_div, add_div]
      have h0 : 0 ≤ 2 * X / β := div_nonneg (by linarith) hβ.le
      have h1 := le_max_right (F₁ / P) (Q₁ / β)
      have h2 := le_max_right (F₂ / P) (Q₂ / β)
      linarith

/- SKELETON · fusion_saving
  On paper: in a bandwidth-bound kernel the `max` is the transfer time Q / β. When all three kernels
  are bandwidth-bound, all three `max`es are transfer times, and what is left,
  (Q₁ + Q₂ - 2 * X) / β = Q₁ / β + Q₂ / β - 2 * X / β, is algebra. The work is turning
  `bandwidthBound` (F / Q ≤ P / β) into "compute time ≤ transfer time" (F / P ≤ Q / β), three
  times: prove it once, for any kernel, as a fact `key`.
  1. key : ∀ F Q : ℝ, 0 < Q → bandwidthBound P β F Q → F / P ≤ Q / β
       take F, Q and the two hypotheses `hq`, `hb`                        R10
       in hb: unfold `bandwidthBound`, `ridge`; cross-multiply (hq, hβ)   R11, R12 at hb
       in the goal: cross-multiply (hP, hβ)                                R12
     checkpoint   hb : F * β ≤ P * Q ⊢ F * β ≤ Q * P
       finish (`P * Q` and `Q * P` are the same to it)                    R9
  2. Unfold `kTime`:                                                      R1
  3. Replace each `max` by its right side, with key on `F₁ Q₁ hQ₁ h₁`,
     on `F₂ Q₂ hQ₂ h₂`, and on the fused kernel with `hQ h`:              R13 (three times)
     checkpoint   ⊢ (Q₁ + Q₂ - 2 * X) / β = Q₁ / β + Q₂ / β - 2 * X / β
  4. Finish:                                                              R14
-/
-- BEGIN SPEC
theorem fusion_saving (P β F₁ Q₁ F₂ Q₂ X : ℝ) (hP : 0 < P) (hβ : 0 < β)
    (hQ₁ : 0 < Q₁) (hQ₂ : 0 < Q₂) (hQ : 0 < Q₁ + Q₂ - 2 * X)
    (h₁ : bandwidthBound P β F₁ Q₁) (h₂ : bandwidthBound P β F₂ Q₂)
    (h : bandwidthBound P β (F₁ + F₂) (Q₁ + Q₂ - 2 * X)) :
    kTime P β (F₁ + F₂) (Q₁ + Q₂ - 2 * X) = kTime P β F₁ Q₁ + kTime P β F₂ Q₂ - 2 * X / β :=
-- END SPEC
  by
    -- WHY: the same conversion is needed for three kernels, each with its own `0 < Q`.
    have key : ∀ F Q : ℝ, 0 < Q → bandwidthBound P β F Q → F / P ≤ Q / β := by
      intro F Q hq hb
      rw [bandwidthBound, ridge, div_le_div_iff₀ hq hβ] at hb
      rw [div_le_div_iff₀ hP hβ]
      linarith
    unfold kTime
    rw [max_eq_right (key _ _ hQ₁ h₁), max_eq_right (key _ _ hQ₂ h₂), max_eq_right (key _ _ hQ h)]
    ring

end M318

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Both theorems are about `max`. Part 1 bounds a `max` from above (R2) and each kernel's time from
    below (R4, R8). Part 2 decides which side each `max` takes (R13), once `bandwidthBound` has been
    turned into "compute time ≤ transfer time".
H2. Part 1: `linarith` cannot look inside `(… + …) / β`; split the divisions yourself (R3, R6) and
    put the `le_max` facts of both kernels and the sign of the saved term in the context first.
    Part 2: first prove `key : ∀ F Q : ℝ, 0 < Q → bandwidthBound P β F Q → F / P ≤ Q / β`.
H3. Inside key, cross-multiply twice: with `div_le_div_iff₀ hq hβ` in hb (once it is unfolded) and
    with `div_le_div_iff₀ hP hβ` in the goal. Then each `max` falls to `max_eq_right (key _ _ hQ₁ h₁)`
    or one of its two siblings.
-/
