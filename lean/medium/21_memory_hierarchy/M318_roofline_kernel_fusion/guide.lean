/- Guide for M318 (Roofline: kernel fusion never hurts).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal" (not the peak `P` of the exercise): the step changes only the
part shown inside `P (…)`. A hypothesis `h` in an entry is only there to finish the example; it shows
what the goal became. `G` is a goal that the entry does not touch, and `k` a hypothesis that finishes it.
Part W: worked combinations on objects that are NOT the exercise's (E166's capped value
`min c (x + 1)` and per-unit cost `x / n`).
Assumed: Lean basics (E001–E033) and E166.
-/
import Mathlib

namespace M318Guide

/-- A value capped at `c`. -/
def capped (c x : ℝ) : ℝ := min c (x + 1)

/-- A cost `x` shared out over `n` units. -/
noncomputable def perUnit (x n : ℝ) : ℝ := x / n

/-! # Part R · Reference entries -/

/-! ## Unfolding a definition everywhere -/

/-! ### R1. `unfold D` · goal: every occurrence of `D` → its body
`rw [D]` rewrites only the first instance (and copies of it); `unfold` does them all. -/
example (c x y : ℝ) (P : ℝ → Prop) (h : P (min c (x + 1) + min c (y + 1))) :
    P (capped c x + capped c y) := by
  unfold capped
  exact h

/-! ## A `max` below a bound -/

/-! ### R2. `apply max_le` · goal list: `max a b ≤ c` → two goals `a ≤ c` and `b ≤ c`
`max_le : a ≤ c → b ≤ c → max a b ≤ c`. -/
example {α : Type} [LinearOrder α] (a b c : α) (ha : a ≤ c) (hb : b ≤ c) : max a b ≤ c := by
  apply max_le
  · exact ha
  · exact hb

/-! ## A sum: split the division, bound each term by its `max` -/

/-! ### R3. `rw [add_div]` · goal: `(a + b) / c` → `a / c + b / c`
`add_div : (a + b) / c = a / c + b / c`. No hypothesis on `c` is needed. -/
example (a b c : ℝ) (P : ℝ → Prop) (h : P (a / c + b / c)) : P ((a + b) / c) := by
  rw [add_div]
  exact h

/-! ### R4. `have h := le_max_left a b` · context gains `h : a ≤ max a b`
`le_max_left : a ≤ max a b`. -/
example {α : Type} [LinearOrder α] (a b : α) (G : Prop) (k : a ≤ max a b → G) : G := by
  have h := le_max_left a b
  exact k h

/-! ### R5. `exact add_le_add h₁ h₂` · closes `a + c ≤ b + d` from `h₁ : a ≤ b` and `h₂ : c ≤ d`
`add_le_add : a ≤ b → c ≤ d → a + c ≤ b + d`. -/
example (a b c d : ℝ) (h₁ : a ≤ b) (h₂ : c ≤ d) : a + c ≤ b + d := by
  exact add_le_add h₁ h₂

/-! ## A difference: split, give the sign, add up -/

/-! ### R6. `rw [sub_div]` · goal: `(a - b) / c` → `a / c - b / c`
`sub_div : (a - b) / c = a / c - b / c`. -/
example (a b c : ℝ) (P : ℝ → Prop) (h : P (a / c - b / c)) : P ((a - b) / c) := by
  rw [sub_div]
  exact h

/-! ### R7. `have h : 0 ≤ a / c := div_nonneg ha hc.le` · context gains `h`
`div_nonneg : 0 ≤ a → 0 ≤ b → 0 ≤ a / b`. `hc.le` turns `hc : 0 < c` into `0 ≤ c`. -/
example (a c : ℝ) (ha : 0 ≤ a) (hc : 0 < c) (G : Prop) (k : 0 ≤ a / c → G) : G := by
  have h : 0 ≤ a / c := div_nonneg ha hc.le
  exact k h

/-! ### R8. `have h := le_max_right a b` · context gains `h : b ≤ max a b`
`le_max_right : b ≤ max a b`. -/
example {α : Type} [LinearOrder α] (a b : α) (G : Prop) (k : b ≤ max a b → G) : G := by
  have h := le_max_right a b
  exact k h

/-! ### R9. `linarith` · closes a goal that follows from the hypotheses by adding them up
It treats `a / c`, `max a b` and products as unknowns, and `x * y` and `y * x` as the same unknown.
It does not split `(a + b) / c` into `a / c + b / c`. -/
example (a b c d : ℝ) (h₁ : a ≤ max a b) (h₂ : c ≤ max c d) (h₃ : 0 ≤ d / b) :
    a + c - d / b ≤ max a b + max c d := by
  linarith

/-! ## A general fact, proved once and used several times -/

/-! ### R10. `intro x hx` · goal `∀ x, 0 < x → Q x` → context gains `x` and `hx`, goal `Q x` -/
example (Q : ℝ → Prop) (h : ∀ y, 0 < y → Q y) : ∀ x : ℝ, 0 < x → Q x := by
  intro x hx
  exact h x hx

/-! ### R11. `rw [D] at h` · context: the defined name `D` inside `h` → its body; goal unchanged -/
example (x n b : ℝ) (G : Prop) (k : x / n ≤ b → G) (h : perUnit x n ≤ b) : G := by
  rw [perUnit] at h
  exact k h

/-! ## Comparing two quotients -/

/-! ### R12. `rw [div_le_div_iff₀ hb hd]` · goal: `a / b ≤ c / d` → `a * d ≤ c * b`
`div_le_div_iff₀ : 0 < b → 0 < d → (a / b ≤ c / d ↔ a * d ≤ c * b)`: cross-multiply by the two
positive divisors. Each divisor ends up on the other side. `rw [div_le_div_iff₀ hb hd] at h` does the
same to a hypothesis. -/
example (a b c d : ℝ) (hb : 0 < b) (hd : 0 < d) (h : a * d ≤ c * b) : a / b ≤ c / d := by
  rw [div_le_div_iff₀ hb hd]
  exact h

/-! ## Deciding a `max`, then computing -/

/-! ### R13. `rw [max_eq_right h]` · goal: `max a b` → `b`, given `h : a ≤ b`
`max_eq_right : a ≤ b → max a b = b`. -/
example {α : Type} [LinearOrder α] (a b : α) (P : α → Prop) (hab : a ≤ b) (h : P b) :
    P (max a b) := by
  rw [max_eq_right hab]
  exact h

/-! ### R14. `ring` · closes an identity of commutative rings and fields
In `ℝ` it reads `a / c` as `a * c⁻¹`, so it splits divisions over sums by itself. It does not use
hypotheses, and it never needs `c ≠ 0` for such a split. What it cannot do is cancel: `c * c⁻¹ = 1`
needs `c ≠ 0`, and `ring` fails on it (that is `field_simp`'s job). -/
example (a b d c : ℝ) : (a + b - d) / c = a / c + b / c - d / c := by
  ring

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A `max` below a `max`: R1, R2, then R6, R7, R4, R9 and R8 -/
example (x y n : ℝ) (hn : 0 < n) (hy : 0 ≤ y) :
    max (perUnit (x - y) n) 0 ≤ max (perUnit x n) 0 := by
  unfold perUnit
  apply max_le
  · rw [sub_div]
    have h0 : 0 ≤ y / n := div_nonneg hy hn.le
    have h1 := le_max_left (x / n) 0
    linarith
  · exact le_max_right (x / n) 0

/-! ### W2. One general fact `key`, used three times: R10, R1, `exact` with R7's `div_nonneg`, then R9 -/
example (x a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hx : 0 ≤ x) :
    0 ≤ perUnit x a + perUnit x b + perUnit x c := by
  have key : ∀ n : ℝ, 0 < n → 0 ≤ perUnit x n := by
    intro n hn
    unfold perUnit
    exact div_nonneg hx hn.le
  have h1 := key a ha
  have h2 := key b hb
  have h3 := key c hc
  linarith

/-! ### W3. Turning one quotient comparison into another: R11, R12 at h, R12, R9 -/
example (x y n m : ℝ) (hn : 0 < n) (hm : 0 < m) (hy : 0 < y) (h : perUnit x n ≤ perUnit y m) :
    x / y ≤ n / m := by
  rw [perUnit, perUnit, div_le_div_iff₀ hn hm] at h
  rw [div_le_div_iff₀ hy hm]
  linarith

/-! ### W4. Decide two `max`es, then compute: R13 twice, then R14 -/
example (a b c d e : ℝ) (h₁ : a / e ≤ b / e) (h₂ : c / e ≤ d / e) :
    max (a / e) (b / e) + max (c / e) (d / e) = (b + d) / e := by
  rw [max_eq_right h₁, max_eq_right h₂]
  ring

end M318Guide
