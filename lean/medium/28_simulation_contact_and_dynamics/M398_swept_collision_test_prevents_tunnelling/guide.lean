/- Guide for M398 (Swept collision detection: continuous-time overlap and tunnelling).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (a tank that fills, and the point
of a shelf nearest to a mark).
Assumed: Lean basics.
-/
import Mathlib

namespace M398Guide

/-! # Part R · Reference entries -/

/-! ## Reading the statement -/

/-! ### R1. `unfold D` · goal: the name `D` → its body -/
def Big (y : ℝ) : Prop := 10 ≤ y
example (y : ℝ) (h : 10 ≤ y) : Big y := by
  unfold Big
  exact h

/-! ### R2. `rw [min_le_iff]` · goal: `min y z ≤ c` → `y ≤ c ∨ z ≤ c` -/
example (y z c : ℝ) (P : Prop → Prop) (h : P (y ≤ c ∨ z ≤ c)) : P (min y z ≤ c) := by
  rw [min_le_iff]
  exact h

/-! ### R3. `rw [le_max_iff]` · goal: `c ≤ max y z` → `c ≤ y ∨ c ≤ z` -/
example (y z c : ℝ) (P : Prop → Prop) (h : P (c ≤ y ∨ c ≤ z)) : P (c ≤ max y z) := by
  rw [le_max_iff]
  exact h

/-! ### R4. `constructor` on `↔` or `∧` · goal list: one goal per direction, or per part -/
example (A B : Prop) (h1 : A → B) (h2 : B → A) : A ↔ B := by
  constructor
  exact h1
  exact h2
example (A B : Prop) (h1 : A) (h2 : B) : A ∧ B := by
  constructor
  exact h1
  exact h2

/-! ### R5. `rintro ⟨t, h0, h1⟩` · context gains the parts of an `∃` or `∧`; goal loses the `→` -/
example (A B : ℝ → Prop) (G : Prop) (g : ∀ t, A t → B t → G) : (∃ t, A t ∧ B t) → G := by
  rintro ⟨t, h0, h1⟩
  exact g t h0 h1
example (A B G : Prop) (g : A → B → G) : A ∧ B → G := by
  rintro ⟨ha, hb⟩
  exact g ha hb

/-! ## Case splits -/

/-! ### R6. `rcases h with h' | h'` · goal list: one goal per case of an `∨`
The `∨` can be a hypothesis, or a library fact about any two real numbers. -/
example (A B G : Prop) (ga : A → G) (gb : B → G) (h : A ∨ B) : G := by
  rcases h with h' | h'
  exact ga h'
  exact gb h'
example (r : ℝ) (G : Prop) (g1 : 0 ≤ r → G) (g2 : r ≤ 0 → G) : G := by
  rcases le_total 0 r with hr | hr
  exact g1 hr
  exact g2 hr
example (y c : ℝ) (G : Prop) (g1 : y < c → G) (g2 : c ≤ y → G) : G := by
  rcases lt_or_ge y c with hy | hy
  exact g1 hy
  exact g2 hy
example (y c : ℝ) (G : Prop) (g1 : y ≤ c → G) (g2 : c < y → G) : G := by
  rcases le_or_gt y c with hy | hy
  exact g1 hy
  exact g2 hy

/-! ## Products of two unknowns -/

/-! ### R7. `mul_nonneg`, `mul_nonpos_of_nonneg_of_nonpos` · context gains the sign of a product -/
example (t r : ℝ) (G : Prop) (ht : 0 ≤ t) (hr : 0 ≤ r) (g : 0 ≤ t * r → G) : G := by
  have e := mul_nonneg ht hr
  exact g e
example (t r : ℝ) (G : Prop) (ht : 0 ≤ t) (hr : r ≤ 0) (g : t * r ≤ 0 → G) : G := by
  have e := mul_nonpos_of_nonneg_of_nonpos ht hr
  exact g e

/-! ### R8. `mul_le_mul_of_nonneg_right`, `mul_le_mul_of_nonpos_right` · context gains a product inequality
A factor `r ≤ 0` turns the inequality around. -/
example (t T r : ℝ) (G : Prop) (ht : t ≤ T) (hr : 0 ≤ r) (g : t * r ≤ T * r → G) : G := by
  have e := mul_le_mul_of_nonneg_right ht hr
  exact g e
example (t T r : ℝ) (G : Prop) (ht : t ≤ T) (hr : r ≤ 0) (g : T * r ≤ t * r → G) : G := by
  have e := mul_le_mul_of_nonpos_right ht hr
  exact g e

/-! ## Finishing -/

/-! ### R9. `left`, `right` · goal: `A ∨ B` → the side you will prove
`linarith` does not choose a side: do it first. -/
example (A B : Prop) (h : A) : A ∨ B := by
  left
  exact h
example (A B : Prop) (h : B) : A ∨ B := by
  right
  exact h

/-! ### R10. `linarith` · closes a goal that is a linear combination of hypotheses
A product such as `t * r` is one unknown to it. It also closes any goal when the hypotheses
contradict each other. -/
example (c L t r : ℝ) (h1 : L ≤ c + t * r) (h2 : t * r ≤ 0) : L ≤ c := by
  linarith
example (y c : ℝ) (G : Prop) (h1 : y < c) (h2 : c ≤ y) : G := by
  linarith

/-! ## Naming a witness -/

/-! ### R11. `refine ⟨w, ?_, ?_⟩` · goal: `∃ t, A t ∧ B t` → one goal per part, with `w` for `t` -/
example (A B : ℝ → Prop) (w : ℝ) (ha : A w) (hb : B w) : ∃ t, A t ∧ B t := by
  refine ⟨w, ?_, ?_⟩
  exact ha
  exact hb

/-! ### R12. `nlinarith` · closes the sign of a factor, from the sign of a product
In the third example the sign of `t * r` is spread over two linear facts. -/
example (t r : ℝ) (ht : 0 ≤ t) (h : 0 < t * r) : 0 < r := by
  nlinarith
example (t r : ℝ) (ht : 0 ≤ t) (h : t * r < 0) : r < 0 := by
  nlinarith
example (t r y c : ℝ) (ht : 0 ≤ t) (h2 : y < c) (h3 : c ≤ y + t * r) : 0 < r := by
  nlinarith

/-! ### R13. `div_mul_cancel₀ y hr` · context gains `y / r * r = y`; `hr : r ≠ 0`
From `hr : 0 < r` write `hr.ne'`; from `hr : r < 0` write `hr.ne`. -/
example (y r : ℝ) (G : Prop) (hr : 0 < r) (g : y / r * r = y → G) : G := by
  have e := div_mul_cancel₀ y hr.ne'
  exact g e
example (y r : ℝ) (G : Prop) (hr : r < 0) (g : y / r * r = y → G) : G := by
  have e := div_mul_cancel₀ y hr.ne
  exact g e

/-! ### R14. `div_nonneg`, `div_nonneg_of_nonpos` · goal: `0 ≤ y / r` → the signs of `y` and `r` -/
example (y r : ℝ) (hy : 0 ≤ y) (hr : 0 ≤ r) : 0 ≤ y / r := by
  apply div_nonneg
  exact hy
  exact hr
example (y r : ℝ) (hy : y ≤ 0) (hr : r ≤ 0) : 0 ≤ y / r := by
  apply div_nonneg_of_nonpos
  exact hy
  exact hr

/-! ### R15. `rw [div_le_iff₀ hr]`, `rw [div_le_iff_of_neg hr]` · goal: `y / r ≤ T` → no division
A divisor `r < 0` turns the inequality around. -/
example (y r T : ℝ) (hr : 0 < r) (h : y ≤ T * r) : y / r ≤ T := by
  rw [div_le_iff₀ hr]
  exact h
example (y r T : ℝ) (hr : r < 0) (h : T * r ≤ y) : y / r ≤ T := by
  rw [div_le_iff_of_neg hr]
  exact h

/-! ## Using a hypothesis -/

/-! ### R16. `obtain ⟨t, h0, h1⟩ := h` · context: an `∃` hypothesis → its witness and facts
It looks through a definition by itself, so `h : D …` works too. -/
example (A B : ℝ → Prop) (G : Prop) (g : ∀ t, A t → B t → G) (h : ∃ t, A t ∧ B t) : G := by
  obtain ⟨t, h0, h1⟩ := h
  exact g t h0 h1

/-! ### R17. `rw [abs_of_pos hr] at h`, `rw [abs_of_neg hr] at h` · context: `|r|` → `r` or `-r` -/
example (T r c : ℝ) (G : Prop) (hr : 0 < r) (g : T * r ≤ c → G) (h : T * |r| ≤ c) : G := by
  rw [abs_of_pos hr] at h
  exact g h
example (T r c : ℝ) (G : Prop) (hr : r < 0) (g : T * -r ≤ c → G) (h : T * |r| ≤ c) : G := by
  rw [abs_of_neg hr] at h
  exact g h

/-! ### R18. `constructor` on a definition · goal list: it opens the definition and splits its `∧` -/
def Mid (y : ℝ) : Prop := 2 ≤ y ∧ y ≤ 5
example (y : ℝ) (h1 : 2 ≤ y) (h2 : y ≤ 5) : Mid y := by
  constructor
  exact h1
  exact h2

/-! ### R19. `norm_num [D]` · closes a statement about numbers, after unfolding `D`
It evaluates `¬`, `∧`, `≤` and `<` on numerals. -/
example : ¬ Mid (4 + 3) := by
  norm_num [Mid]
example : 0 ≤ (1 / 4 : ℝ) ∧ (2 : ℝ) ≤ 1 + 1 / 4 * 8 := by
  norm_num

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A witness that is a quotient (R11, R13, R14, R15)
A tank fills at rate `r`. If `L` litres fit in the time `T`, some time `t ≤ T` gives exactly `L`. -/
example (r L T : ℝ) (hr : 0 < r) (hL : 0 ≤ L) (hT : L ≤ T * r) :
    ∃ t, 0 ≤ t ∧ t ≤ T ∧ t * r = L := by
  refine ⟨L / r, ?_, ?_, ?_⟩
  · exact div_nonneg hL hr.le
  · rw [div_le_iff₀ hr]
    exact hT
  · exact div_mul_cancel₀ L hr.ne'

/-! ### W2. The sign of the rate from the level (R12, R8, R10)
The level is `c + t * r` at time `t`. It was above `c` at time `t`, so at `T ≥ t` it is at least as high. -/
example (c t T r : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ T) (h : c < c + t * r) : c + t * r ≤ c + T * r := by
  have hr : 0 < r := by nlinarith
  have e := mul_le_mul_of_nonneg_right h1 hr.le
  linarith

/-! ### W3. Three places, three witnesses (R6, R11)
The point of the shelf from `lo` to `hi` nearest to a mark `m`. -/
example (lo hi m : ℝ) (hle : lo ≤ hi) :
    ∃ y, lo ≤ y ∧ y ≤ hi ∧ (y = m ∨ m < y ∧ y = lo ∨ y < m ∧ y = hi) := by
  rcases lt_or_ge m lo with hm | hm
  · exact ⟨lo, le_rfl, hle, by right; left; exact ⟨hm, rfl⟩⟩
  · rcases le_or_gt m hi with hm' | hm'
    · exact ⟨m, hm, hm', by left; rfl⟩
    · exact ⟨hi, hle, le_rfl, by right; right; exact ⟨hm', rfl⟩⟩

end M398Guide
