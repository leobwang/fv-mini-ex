/- Guide for H211 (Kyle's one-period linear equilibrium).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
The guide's own objects, which are NOT the exercise's:
  `triple`  `3 * y` (R2, R17);
  `Fair`    the proposition `y = c / 2` (R8);
  `Box`     a three-way `∧` hidden behind a name (R15).
Part W: worked combinations on other numbers and other functions.
Assumed: Lean basics (E001–E033), `ring` (E034) and `linarith` (E035); M356 (the insider's best
response) is the medium this problem builds on.
-/
import Mathlib

namespace H211Guide

/-- Three times `y`. -/
def triple (y : ℝ) : ℝ := 3 * y

/-- A proposition behind a name: `y` is half of `c`. -/
noncomputable def Fair (c y : ℝ) : Prop := y = c / 2

/-- A three-way `∧` behind a name. -/
def Box (A B C : Prop) : Prop := A ∧ B ∧ C

/-! # Part R · Reference entries -/

/-! ## Using an optimality hypothesis -/

/-! ### R1. `have h1 := h t s` · context: `h : ∀ y z, Q y z` gives `h1 : Q t s`
Choose the points yourself. A theorem works the same way: `T a b hab` is `T` at `a, b` with its
hypothesis `hab`; `_` lets Lean find an argument from the expected type. -/
example (Q : ℝ → ℝ → Prop) (h : ∀ y z, Q y z) (t s : ℝ) (G : Prop) (hg : Q t s → G) : G := by
  have h1 := h t s
  exact hg h1

/-! ### R2. `simp only [d] at h` · context: the name `d` inside `h` → its body -/
example (y : ℝ) (P : ℝ → Prop) (h : P (triple y)) (G : Prop) (hg : P (3 * y) → G) : G := by
  simp only [triple] at h
  exact hg h

/-! ### R3. `field_simp at h` · context: every `/` in `h` cleared
On an inequality it multiplies through by the denominators, so it must know they are POSITIVE:
`hc : 0 < c` in the context. On an equation `c ≠ 0` is enough. -/
example (c y : ℝ) (hc : 0 < c) (h : 3 / (2 * c) ≤ y * (1 - c)) (G : Prop)
    (hg : 3 ≤ 2 * c * y * (1 - c) → G) : G := by
  field_simp at h
  exact hg h

example (c y : ℝ) (hc : 0 < c) (h : y = 2 / (c + 1 / c)) (G : Prop)
    (hg : y * (c ^ 2 + 1) = 2 * c → G) : G := by
  field_simp at h
  exact hg h

/-! ### R4. `linear_combination k * h` · closes `L ≤ R` or `L = R` when it is `h` rearranged
It checks `(L - R) - k * (lhs of h - rhs of h)` with `ring` (for `≤`: that this is `≤ 0` by `ring`,
with `k ≥ 0`). `k = 1` is `linear_combination h`; `-h` is `k = -1`. -/
example (a b : ℝ) (h : a ^ 2 + b ^ 2 ≤ 2 * a * b) : (a - b) ^ 2 ≤ 0 := by
  linear_combination h

example (a b : ℝ) (h : a * b = 1) : 3 - 3 * a * b = 0 := by
  linear_combination (-3) * h

/-! ### R5. `le_antisymm h (sq_nonneg e)` · context: `e ^ 2 ≤ 0` → `e ^ 2 = 0`
`sq_nonneg e : 0 ≤ e ^ 2`; `le_antisymm : a ≤ b → b ≤ a → a = b`. -/
example (e : ℝ) (h : e ^ 2 ≤ 0) (G : Prop) (hg : e ^ 2 = 0 → G) : G := by
  have h0 : e ^ 2 = 0 := le_antisymm h (sq_nonneg e)
  exact hg h0

/-! ### R6. `pow_eq_zero_iff` · `n ≠ 0 → (a ^ n = 0 ↔ a = 0)` · context: a square that is zero → its base
`(pow_eq_zero_iff two_ne_zero).mp h` turns `h : e ^ 2 = 0` into `e = 0`. -/
example (e : ℝ) (h : e ^ 2 = 0) (G : Prop) (hg : e = 0 → G) : G := by
  have he : e = 0 := (pow_eq_zero_iff two_ne_zero).mp h
  exact hg he

/-! ## Clearing denominators in the goal and substituting -/

/-! ### R7. `field_simp` · goal: every `/` cleared; closes the goal if what is left is an identity -/
example (c y : ℝ) (hc : 0 < c) (h : y * 3 * c = 1) : y = 1 / (3 * c) := by
  field_simp
  exact h

example (c d : ℝ) (hc : 0 < c) (hd : 0 < d) : 3 * (c / (3 * d)) * (d / c) = 1 := by
  field_simp

/-! ### R8. `rw [d, h] at h'` · context: unfold the name `d` in `h'`, then substitute `h : x = e` there
`rw [d]` unfolds a definition by its defining equation, also for a `Prop` such as `Fair`. -/
example (c y : ℝ) (h' : Fair c y) (hc : c = 4) (G : Prop) (hg : y = 4 / 2 → G) : G := by
  rw [Fair, hc] at h'
  exact hg h'

/-! ## Square roots -/

/-! ### R9. `Real.sqrt_eq_iff_mul_self_eq` · `0 ≤ x → 0 ≤ y → (√x = y ↔ x = y * y)` · goal: the `√` is gone -/
example (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x = y * y) : Real.sqrt x = y := by
  rw [Real.sqrt_eq_iff_mul_self_eq hx hy]
  exact h

/-! ### R10. `h.le` · `h : a < b` gives `h.le : a ≤ b`
Lemmas such as R9, R18 and R20 want `0 ≤ x`; from `hx : 0 < x` write `hx.le`. -/
example (a b : ℝ) (h : a < b) : a ≤ b := h.le

/-! ### R11. `(by positivity)` · proves a side condition `0 < e`, `0 ≤ e` or `e ≠ 0` on the spot
It knows products, sums, squares and `√` of positive things; for a variable it uses `0 < c` from
the context. -/
example (c d : ℝ) (hc : 0 < c) (hd : 0 < d) : 0 < 2 * c * d := by
  positivity

example (c d : ℝ) (hc : 0 < c) (hd : 0 < d) : 0 ≤ 2 * c * d := by
  positivity

example (x : ℝ) (hx : 0 < x) : 0 < Real.sqrt x := by
  positivity

/-! ## Completing the square -/

/-! ### R12. `le_div_iff₀` · `0 < c → (a ≤ b / c ↔ a * c ≤ b)` · goal: the division is gone -/
example (a b c : ℝ) (hc : 0 < c) (h : a * c ≤ b) : a ≤ b / c := by
  rw [le_div_iff₀ hc]
  exact h

/-! ### R13. `nlinarith [sq_nonneg e]` · closes a polynomial inequality once the square `e ^ 2 ≥ 0`
is given as a hint. Pick `e` so that `e ^ 2` expands to the gap between the two sides. -/
example (a b : ℝ) : 2 * a * b ≤ a ^ 2 + b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

/-! ## The `↔` and its halves -/

/-! ### R14. `constructor` on `↔` · goal list: `A ↔ B` → `A → B` (case `mp`) and `B → A` (case `mpr`) -/
example (A B : Prop) (hab : A → B) (hba : B → A) : A ↔ B := by
  constructor
  · exact hab
  · exact hba

/-! ### R15. `rintro ⟨ha, hb, hc⟩` · goal `Box A B C → G` → context gains the three parts
`rintro` sees through a definition whose body is an `∧`; no `unfold` needed. -/
example (A B C G : Prop) (hg : A → B → C → G) : Box A B C → G := by
  rintro ⟨ha, hb, hc⟩
  exact hg ha hb hc

/-! ### R16. `rintro ⟨rfl, rfl⟩` · goal `x = e₁ ∧ y = e₂ → Q x y` → `Q e₁ e₂`
Both equations are introduced and substituted; `x` and `y` must be local variables. -/
example (c d : ℝ) (Q : ℝ → ℝ → Prop) (h : Q (c / 2) (d / 3)) (x y : ℝ) :
    x = c / 2 ∧ y = d / 3 → Q x y := by
  rintro ⟨rfl, rfl⟩
  exact h

/-! ## Finishing a computation -/

/-! ### R17. `unfold d` · goal: the name `d` → its body -/
example (y : ℝ) (P : ℝ → Prop) (h : P (3 * y)) : P (triple y) := by
  unfold triple
  exact h

/-! ### R18. `Real.sq_sqrt` · `0 ≤ x → √x ^ 2 = x` · goal: the square of a root → the number -/
example (x : ℝ) (hx : 0 ≤ x) (P : ℝ → Prop) (h : P x) : P (Real.sqrt x ^ 2) := by
  rw [Real.sq_sqrt hx]
  exact h

/-! ## Using an `↔` theorem forward -/

/-! ### R19. `obtain ⟨…⟩ := e` · context: take a proof `e` of an `∧` apart
`e` may be a hypothesis or `(T args).mp h`, the `→` half of an `↔` theorem `T`. In the pattern,
`rfl` substitutes an equation and `-` drops a part. -/
example (A B C G : Prop) (h : A ∧ B ∧ C) (hg : A → B → G) : G := by
  obtain ⟨ha, hb, -⟩ := h
  exact hg ha hb

example (c x y : ℝ) (A : Prop) (T : A ↔ x = c / 2 ∧ y = c / 3) (hA : A) (R : ℝ → ℝ → Prop)
    (hr : R (c / 2) (c / 3)) : R x y := by
  obtain ⟨rfl, rfl⟩ := T.mp hA
  exact hr

example (c x y : ℝ) (A : Prop) (T : A ↔ x = c / 2 ∧ y = c / 3) (hA : A) (R : ℝ → Prop)
    (hr : R (c / 3)) : R y := by
  obtain ⟨-, rfl⟩ := T.mp hA
  exact hr

/-! ## Comparing two equilibria -/

/-! ### R20. `Real.sqrt_lt_sqrt` · `0 ≤ x → x < y → √x < √y` · closes the goal -/
example (x y : ℝ) (hx : 0 ≤ x) (hxy : x < y) : Real.sqrt x < Real.sqrt y := by
  exact Real.sqrt_lt_sqrt hx hxy

/-! ### R21. `div_lt_div_of_pos_right` · `a < b → 0 < c → a / c < b / c` · closes the goal -/
example (a b c : ℝ) (hab : a < b) (hc : 0 < c) : a / c < b / c := by
  exact div_lt_div_of_pos_right hab hc

/-! ### R22. `div_lt_div_of_pos_left` · `0 < a → 0 < c → c < b → a / b < a / c` · closes the goal
The same positive numerator over a larger denominator is smaller. -/
example (a b c : ℝ) (ha : 0 < a) (hc : 0 < c) (hcb : c < b) : a / b < a / c := by
  exact div_lt_div_of_pos_left ha hc hcb

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A square hidden in a polynomial bound: R4, then R5 and R6 in one `have`, then `linarith`
`4 * y ^ 2 + 9 ≤ 12 * y` says `(2 * y - 3) ^ 2 ≤ 0`, which forces `2 * y = 3`. -/
example (y : ℝ) (h : 4 * y ^ 2 + 9 ≤ 12 * y) : 2 * y = 3 := by
  have h2 : (2 * y - 3) ^ 2 ≤ 0 := by linear_combination h
  have h3 : 2 * y - 3 = 0 := (pow_eq_zero_iff two_ne_zero).mp (le_antisymm h2 (sq_nonneg _))
  linarith

/-! ### W2. A root in a denominator: R7 knows `√x ≠ 0` from `0 < x`, R18 with R10 finishes -/
example (x : ℝ) (hx : 0 < x) : x / Real.sqrt x = Real.sqrt x := by
  field_simp
  rw [Real.sq_sqrt hx.le]

/-! ### W3. A root divided by a constant keeps the order: R21 with R20 and R10 inside -/
example (x y : ℝ) (hx : 0 < x) (hxy : x < y) : Real.sqrt x / 5 < Real.sqrt y / 5 := by
  exact div_lt_div_of_pos_right (Real.sqrt_lt_sqrt hx.le hxy) (by norm_num)

end H211Guide
