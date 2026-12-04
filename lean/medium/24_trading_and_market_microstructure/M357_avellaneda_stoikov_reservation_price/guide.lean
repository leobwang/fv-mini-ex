/- Guide for M357 (Avellaneda-Stoikov: reservation prices from the exponential ansatz).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
The guide's own objects, which are NOT the exercise's:
  `w`          a one-factor exponential value `-exp (-a * x)` (R1);
  `scale_iff`  `a * b = a ↔ b = 1` for `a ≠ 0`, an iff lemma to use with `.mp` (R12);
  `v`          a two-factor exponential value with a whole-number count `n` (Part W).
Part W: worked combinations on these objects.
Assumed: Lean basics (E001–E033), `ring` and `linarith`.
-/
import Mathlib

namespace M357Guide

/-- A one-factor exponential value. -/
noncomputable def w (a x : ℝ) : ℝ := -Real.exp (-a * x)

/-! # Part R · Reference entries -/

/-! ## Unfolding and signs -/

/-! ### R1. `unfold d` · goal: the name `d` → its body -/
example (a x : ℝ) (P : ℝ → Prop) (h : P (-Real.exp (-a * x))) : P (w a x) := by
  unfold w
  exact h

/-! ### R2. `simp only [neg_mul]` · goal: every `-a * b` → `-(a * b)`
The lemma is `neg_mul : -a * b = -(a * b)`. `simp only` rewrites every product that starts with a
minus, with its own `a` and `b`. -/
example (a b c d : ℝ) (P : ℝ → ℝ → Prop) (h : P (-(a * b)) (-(c * d))) : P (-a * b) (-c * d) := by
  simp only [neg_mul]
  exact h

/-! `rw [neg_mul]` instead fixes `a` and `b` at the first match and rewrites only that product. -/
example (a b c d : ℝ) (P : ℝ → ℝ → Prop) (h : P (-(a * b)) (-(c * d))) : P (-a * b) (-c * d) := by
  rw [neg_mul]
  rw [neg_mul]
  exact h

/-! ### R3. `rw [neg_inj]` · goal: `-a = -b` → `a = b`
The lemma is `neg_inj : -a = -b ↔ a = b`. `rw` with an `↔` lemma replaces the statement on its left
by the one on its right, here inside a larger `↔`. -/
example (a b : ℝ) (C : Prop) (h : a = b ↔ C) : -a = -b ↔ C := by
  rw [neg_inj]
  exact h

/-! ## Exponentials -/

/-! ### R4. `rw [← Real.exp_add]` · goal: `exp x * exp y` → `exp (x + y)`
The lemma is `Real.exp_add : exp (x + y) = exp x * exp y`; `←` uses it right to left. Each `rw`
merges one product (and its copies). -/
example (x y : ℝ) (P : ℝ → Prop) (h : P (Real.exp (x + y))) : P (Real.exp x * Real.exp y) := by
  rw [← Real.exp_add]
  exact h

/-! ### R5. `rw [Real.exp_eq_exp]` · goal: `exp x = exp y` → `x = y`
The lemma is `Real.exp_eq_exp : exp x = exp y ↔ x = y` (`exp` is injective). -/
example (x y : ℝ) (C : Prop) (h : x = y ↔ C) : Real.exp x = Real.exp y ↔ C := by
  rw [Real.exp_eq_exp]
  exact h

/-! ## Casts -/

/-! ### R6. `push_cast` · goal: `↑(n + 1)` → `↑n + 1`, `↑(n - 1)` → `↑n - 1`
`↑n` is the whole number `n : ℤ` cast into `ℝ`. `push_cast` moves the cast inward, past `+`, `-`
and `*`, so that `ring` and `linear_combination` see the same atom `↑n` everywhere. -/
example (n : ℤ) (P : ℝ → ℝ → Prop) (h : P ((n : ℝ) + 1) ((n : ℝ) - 1)) :
    P ((n + 1 : ℤ) : ℝ) ((n - 1 : ℤ) : ℝ) := by
  push_cast
  exact h

/-! ## Proving an `↔` -/

/-! ### R7. `constructor` on `A ↔ B` · goal list: one goal → `A → B` and `B → A` -/
example (A B : Prop) (hab : A → B) (hba : B → A) : A ↔ B := by
  constructor
  exact hab
  exact hba

/-! ### R8. `intro h` · goal `A → B` → context gains `h : A`, goal `B` -/
example (A B : Prop) (f : A → B) : A → B := by
  intro h
  exact f h

/-! ## Cancelling a nonzero factor -/

/-! ### R9. `apply mul_left_cancel₀ ha` · goal `b = c` → `a * b = a * c`
The lemma is `mul_left_cancel₀ : a ≠ 0 → a * b = a * c → b = c`. Given `ha : a ≠ 0`, `apply`
leaves the product equation as the new goal; Lean reads `a` from `ha`. -/
example (a b c : ℝ) (ha : a ≠ 0) (h : a * b = a * c) : b = c := by
  apply mul_left_cancel₀ ha
  exact h

/-! ### R10. `ha.ne'` · from `ha : 0 < a`, the fact `a ≠ 0`
`ha.ne'` is `LT.lt.ne' ha : a ≠ 0` (without the prime, `ha.ne : 0 ≠ a`). Write it directly as the
argument of R9: `apply mul_left_cancel₀ ha.ne'`. -/
example (a : ℝ) (ha : 0 < a) (G : Prop) (g : a ≠ 0 → G) : G := by
  have h := ha.ne'
  exact g h

/-! ### R11. `linear_combination k * h` · closes a goal that is `k` times the equation `h`, up to `ring`
It checks `(goal left - goal right) - k * (h left - h right) = 0` with `ring`. `k` is any expression;
`linear_combination h` is `k = 1`, and `linear_combination -h` is `k = -1`. -/
example (a b c : ℝ) (h : a + 2 * b = c) : 2 * a + 4 * b = 2 * c := by
  linear_combination 2 * h

example (a b c : ℝ) (h : a - b = c) : b - a = -c := by
  linear_combination -h

/-! ## Using an earlier `↔` theorem -/

/-- An iff lemma with a side condition. -/
theorem scale_iff (a b : ℝ) (ha : a ≠ 0) : a * b = a ↔ b = 1 := by
  constructor
  · intro h
    apply mul_left_cancel₀ ha
    linear_combination h
  · intro h
    rw [h]
    ring

/-! ### R12. `have h' := (L args).mp h` · context gains the right side of the iff `L`
`L : A ↔ B` and `h : A` give `L.mp h : B` (`.mpr` goes from `B` to `A`). Pass `L`'s arguments
first, its side condition included. -/
example (a b : ℝ) (ha : a ≠ 0) (hab : a * b = a) (G : Prop) (g : b = 1 → G) : G := by
  have h' := (scale_iff a b ha).mp hab
  exact g h'

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-- A two-factor exponential value with a whole-number count `n`. -/
noncomputable def v (a x : ℝ) (n : ℤ) : ℝ := -Real.exp (-a * x) * Real.exp (a * n)

/-! ### W1. Two exponentials on each side → one equation of exponents → cancel `a`
R1, R2, R3, R4 twice, R5, R6, then R7, R8 and R10 → R9, R11. After `constructor` the tactics run on
the first goal (`mp`) until it is closed, then on `mpr`; in a proof, `·` bullets make that explicit. -/
example (a x p : ℝ) (n : ℤ) (ha : 0 < a) : v a (x - p) (n + 1) = v a x n ↔ p = -1 := by
  unfold v
  simp only [neg_mul]
  rw [neg_inj]
  rw [← Real.exp_add]
  rw [← Real.exp_add]
  rw [Real.exp_eq_exp]
  push_cast
  constructor
  intro h
  apply mul_left_cancel₀ ha.ne'
  linear_combination h
  intro h
  rw [h]
  ring

/-! ### W2. Two `↔` facts, then both conjuncts by substitution: R12, `constructor`, `rw`, `ring` -/
example (a b c : ℝ) (ha : a ≠ 0) (h1 : a * b = a) (h2 : a * c = a) : b + c = 2 ∧ b - c = 0 := by
  have hb := (scale_iff a b ha).mp h1
  have hc := (scale_iff a c ha).mp h2
  constructor
  rw [hb, hc]
  ring
  rw [hb, hc]
  ring

end M357Guide
