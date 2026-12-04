/- Guide for M267 (Symmetric int8 quantization error is at most s/2).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (a 4-bit clip to [-7, 7], the
scales 2 and 3 instead of s, a code bound of 8 instead of 128).
Assumed: Lean basics (E001–E033), `omega` (E011), `linarith` (E035), `positivity` (E037),
`exact_mod_cast` (E063) and M263 (`Finset.le_sup'`, rewriting with an earlier theorem).
-/
import Mathlib

open Finset Real

namespace M267Guide

/-! # Part R · Reference entries -/

/-! ## The clamp and the scale -/

/-- `clip k` clamps an integer code to the 4-bit symmetric range [-7, 7]. -/
def clip (k : ℤ) : ℤ := max (-7) (min 7 k)

/-! ### R1. `unfold clip` · goal: the name → its body -/
example (k : ℤ) (P : ℤ → Prop) (h : P (max (-7) (min 7 k))) : P (clip k) := by
  unfold clip
  exact h

/-! ### R2. `rw [abs_div]` · goal: `|a / b|` → `|a| / |b|` -/
example (a b : ℝ) (P : ℝ → Prop) (h : P (|a| / |b|)) : P |a / b| := by
  rw [abs_div]
  exact h

/-! ### R3. `rw [abs_of_pos hb]` · goal: `|b|` → `b`, given `hb : 0 < b` -/
example (b : ℝ) (hb : 0 < b) (P : ℝ → Prop) (h : P b) : P |b| := by
  rw [abs_of_pos hb]
  exact h

/-! ### R4. `rw [div_le_iff₀ hc]` · goal: `a / c ≤ b` → `a ≤ b * c`, given `hc : 0 < c` -/
example (a b c : ℝ) (hc : 0 < c) (h : a ≤ b * c) : a / c ≤ b := by
  rw [div_le_iff₀ hc]
  exact h

/-! ### R5. `rw [abs_le] at h` · in `h`: `|a| ≤ b` → `-b ≤ a ∧ a ≤ b` -/
example (a b : ℝ) (h : |a| ≤ b) (G : Prop) (g : -b ≤ a ∧ a ≤ b → G) : G := by
  rw [abs_le] at h
  exact g h

/-! ## Rounding to the nearest integer -/

/-! ### R6. `have h := round_le_add_half y` · context gains `↑(round y) ≤ y + 1 / 2`
`round y` is an integer (`ℤ`); `↑(round y)` is that integer cast back into `ℝ`. -/
example (y : ℝ) (G : Prop) (g : (round y : ℝ) ≤ y + 1 / 2 → G) : G := by
  have h := round_le_add_half y
  exact g h

/-! ### R7. `have h := sub_half_lt_round y` · context gains `y - 1 / 2 < ↑(round y)` -/
example (y : ℝ) (G : Prop) (g : y - 1 / 2 < (round y : ℝ) → G) : G := by
  have h := sub_half_lt_round y
  exact g h

/-! ### R8. `linarith` · closes a linear (in)equality that follows from hypotheses
It treats `↑(round y)`, `|…|` and `univ.sup' ⋯ f` as unknowns, and it uses both halves of a
hypothesis `A ∧ B`: below, `h` is a conjunction and is not split first. -/
example (y r : ℝ) (h : -7 ≤ y ∧ y ≤ 7) (hr : r ≤ y + 1 / 2) : r < 8 := by
  linarith

/-! ### R9. `exact_mod_cast h` · closes an integer goal from the same fact cast into `ℝ`
`h : (↑k : ℝ) < 8` proves `k < 8` in `ℤ`; the numeral `8` is read as a cast too. -/
example (k : ℤ) (h : (k : ℝ) < 8) : k < 8 := by
  exact_mod_cast h

/-! ### R10. `omega` · closes linear integer goals from integer hypotheses: `k < 8` gives `k ≤ 7` -/
example (k : ℤ) (h : k < 8) : k ≤ 7 := by
  omega

/-! ### R11. `rw [min_eq_right h]` · goal: `min a b` → `b`, given `h : b ≤ a`
Write `rw [min_eq_right (by omega)]` to prove `b ≤ a` on the spot (R10). -/
example (a b : ℤ) (h : b ≤ a) (P : ℤ → Prop) (hP : P b) : P (min a b) := by
  rw [min_eq_right h]
  exact hP

/-! ### R12. `rw [max_eq_right h]` · goal: `max a b` → `b`, given `h : a ≤ b` -/
example (a b : ℤ) (h : a ≤ b) (P : ℤ → Prop) (hP : P b) : P (max a b) := by
  rw [max_eq_right h]
  exact hP

/-! ## The error bound -/

/-! ### R13. `rw [hF a ha]` · goal: `F a` → `G a`, for `hF : ∀ c, 0 < c → F c = G c`
A theorem with hypotheses is rewritten with after giving its arguments and its hypothesis proofs. -/
example (F G : ℝ → ℤ) (hF : ∀ c, 0 < c → F c = G c) (a : ℝ) (ha : 0 < a) (P : ℤ → Prop)
    (h : P (G a)) : P (F a) := by
  rw [hF a ha]
  exact h

/-! ### R14. `have h := abs_sub_round y` · context gains `|y - ↑(round y)| ≤ 1 / 2` -/
example (y : ℝ) (G : Prop) (g : |y - (round y : ℝ)| ≤ 1 / 2 → G) : G := by
  have h := abs_sub_round y
  exact g h

/-! ### R15. `rw [mul_sub]` · goal: `a * (b - c)` → `a * b - a * c` -/
example (a b c : ℝ) (P : ℝ → Prop) (h : P (a * b - a * c)) : P (a * (b - c)) := by
  rw [mul_sub]
  exact h

/-! ### R16. `rw [mul_div_cancel₀ a hb]` · goal: `b * (a / b)` → `a`, given `hb : b ≠ 0`
Get `hb` from `h : 0 < b` as `h.ne'`; for a numeral write `(by norm_num : (3 : ℝ) ≠ 0)`. -/
example (a b : ℝ) (hb : b ≠ 0) (P : ℝ → Prop) (h : P a) : P (b * (a / b)) := by
  rw [mul_div_cancel₀ a hb]
  exact h

/-! ### R17. `rw [abs_mul]` · goal: `|a * b|` → `|a| * |b|` -/
example (a b : ℝ) (P : ℝ → Prop) (h : P (|a| * |b|)) : P |a * b| := by
  rw [abs_mul]
  exact h

/-! ### R18. `rw [abs_sub_comm]` · goal: `|a - b|` → `|b - a|` -/
example (a b : ℝ) (P : ℝ → Prop) (h : P |b - a|) : P |a - b| := by
  rw [abs_sub_comm]
  exact h

/-! ### R19. `have h' := mul_le_mul_of_nonneg_left h hc` · context gains `c * a ≤ c * b`
`mul_le_mul_of_nonneg_left : a ≤ b → 0 ≤ c → c * a ≤ c * b`. From `hc : 0 < c`, pass `hc.le`. -/
example (a b c : ℝ) (h : a ≤ b) (hc : 0 ≤ c) (G : Prop) (g : c * a ≤ c * b → G) : G := by
  have h' := mul_le_mul_of_nonneg_left h hc
  exact g h'

/-! ## The absmax scale -/

/-! ### R20. `positivity` · closes `0 < a / 3` when the context has `ha : 0 < a`
`positivity` builds `0 <` from the shape of the expression. For a piece it cannot see into, such as
`univ.sup' ⋯ f`, it looks for a hypothesis `0 < piece`; without `ha` it fails here. -/
example {m : ℕ} (y : Fin (m + 1) → ℝ) (ha : 0 < univ.sup' univ_nonempty (fun j => |y j|)) :
    0 < univ.sup' univ_nonempty (fun j => |y j|) / 3 := by
  positivity

/-! ### R21. `exact Finset.le_sup' f (Finset.mem_univ i)` with `f := fun j => |y j|` · closes
`|y i| ≤ univ.sup' ⋯ fun j => |y j|`
The lemma proves `(fun j => |y j|) i ≤ …`; `exact` accepts it for `|y i| ≤ …`, since applying the
`fun` to `i` gives exactly `|y i|`. -/
example {m : ℕ} (y : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
    |y i| ≤ univ.sup' univ_nonempty (fun j => |y j|) := by
  exact Finset.le_sup' (fun j => |y j|) (Finset.mem_univ i)

/-! ### R22. `exact hF _ _ ha hb` · closes the goal with an earlier theorem; `_` lets Lean find the
arguments from the goal -/
example (F : ℝ → ℝ → ℝ) (hF : ∀ a b, 0 < a → a ≤ b → F a b ≤ a / 2) (a b : ℝ) (ha : 0 < a)
    (hb : a ≤ b) : F a b ≤ a / 2 := by
  exact hF _ _ ha hb

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. The scale 2 turns `|x| ≤ 7 * 2` into `|x / 2| ≤ 7`: R2, R3, R4 -/
example (x : ℝ) (hx : |x| ≤ 7 * 2) : |x / 2| ≤ 7 := by
  rw [abs_div]
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  exact hx

/-! ### W2. A real in [-7, 7] rounds to an integer code below 8: R5, R6, R8, R9 -/
example (y : ℝ) (hy : |y| ≤ 7) : round y < 8 := by
  rw [abs_le] at hy
  have h1 := round_le_add_half y
  have hup : (round y : ℝ) < 8 := by linarith
  exact_mod_cast hup

/-! ### W3. The 4-bit clip is a no-op on codes strictly between -8 and 8: R1, R11, R12 with R10 -/
example (k : ℤ) (h1 : -8 < k) (h2 : k < 8) : clip k = k := by
  unfold clip
  rw [min_eq_right (by omega)]
  rw [max_eq_right (by omega)]

/-! ### W4. Scaling an error of at most 1 / 2 by 3 gives at most 3 / 2: R17, R3, R19, R8 -/
example (a b : ℝ) (h : |a - b| ≤ 1 / 2) : |3 * (a - b)| ≤ 3 / 2 := by
  rw [abs_mul]
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  have h' := mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 3)
  linarith

/-! ### W5. Every entry fits under 3 times the scale `(max_j |y j|) / 3`: R16, R21 -/
example {m : ℕ} (y : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
    |y i| ≤ 3 * (univ.sup' univ_nonempty (fun j => |y j|) / 3) := by
  rw [mul_div_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0)]
  exact Finset.le_sup' (fun j => |y j|) (Finset.mem_univ i)

end M267Guide
