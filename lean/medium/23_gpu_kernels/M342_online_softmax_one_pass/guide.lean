/- Guide for M342 (Online softmax: running max and rescaled sum).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (a running (sum, count) fold, a
rescaled running sum with letters `p q r s`, weights `exp (2 * y)` normalized to sum 1).
Assumed: Lean basics (E001–E033), E175 (`Real.exp_add`, `sub_add_sub_cancel`) and M336 (a loop as a
`List.foldl`, induction with the accumulator generalized). R1–R4 repeat that for a pair state.
-/
import Mathlib

namespace M342Guide

/-! # Part R · Reference entries -/

/-! ## Induction over a fold, with the accumulator kept general -/

/-! ### R1. `induction xs generalizing a with | nil => … | cons y ys ih => …` · goal → two goals
`generalizing a` takes `a` out of the context first, so `ih` holds for EVERY `a` (`∀ (a : ℕ), …`),
and `a` comes back in each case. Without it, `ih` is only about the `a` you started with. The arms
`?_` leave both cases as goals, so the infoview shows them. -/
example (P : ℕ → List ℕ → Prop) (h0 : ∀ a, P a [])
    (hs : ∀ y ys, (∀ a, P a ys) → ∀ a, P a (y :: ys)) (xs : List ℕ) (a : ℕ) : P a xs := by
  induction xs generalizing a with | nil => ?_ | cons y ys ih => ?_
  · exact h0 a
  · exact hs y ys ih a

/-! ### R2. `List.foldl_cons` · `foldl f b (a :: l) = foldl f (f b a) l`: run the first iteration
`rw` fixes `f` at the FIRST fold it meets on a cons; other folds (another `f`) are left alone. -/
example {α β : Type} (f : β → α → β) (b : β) (a : α) (l : List α) (P : β → Prop)
    (h : P (l.foldl f (f b a))) : P ((a :: l).foldl f b) := by
  rw [List.foldl_cons]
  exact h

/-! ### R3. `rw [d]` on a definition over pairs · goal: `d (a, n) y` → its body
The body says `s.1`, `s.2`; after the rewrite they read `(a, n).1`, `(a, n).2` (R7 reads them). -/
def cnt (s : ℕ × ℕ) (y : ℕ) : ℕ × ℕ := (s.1 + y, s.2 + 1)
example (a n y : ℕ) (P : ℕ × ℕ → Prop) (h : P ((a, n).1 + y, (a, n).2 + 1)) : P (cnt (a, n) y) := by
  rw [cnt]
  exact h

/-! ### R4. `rw [ih]` with `ih : ∀ a b, …` · goal: `rw` picks `a`, `b` from the goal
The pattern is `ys.foldl f (?a, ?b)`: the state must be written as a pair `(_, _)`. -/
example (f : ℕ × ℕ → ℕ → ℕ × ℕ) (g : ℕ → ℕ → ℕ × ℕ) (ys : List ℕ) (c d : ℕ)
    (ih : ∀ a b, ys.foldl f (a, b) = g a b) (P : ℕ × ℕ → Prop) (h : P (g c d)) :
    P (ys.foldl f (c, d)) := by
  rw [ih]
  exact h

/-! ## Lists: `map`, `sum`, pairs -/

/-! ### R5. `List.map_cons` · `map f (a :: l) = f a :: map f l` -/
example (f : ℝ → ℝ) (a : ℝ) (l : List ℝ) (P : List ℝ → Prop) (h : P (f a :: l.map f)) :
    P ((a :: l).map f) := by
  rw [List.map_cons]
  exact h

/-! ### R6. `List.sum_cons` · `(a :: l).sum = a + l.sum` -/
example (a : ℝ) (l : List ℝ) (P : ℝ → Prop) (h : P (a + l.sum)) : P (a :: l).sum := by
  rw [List.sum_cons]
  exact h

/-! ### R7. `simp only [...]` also reads pair projections · goal: `(a, b).1` → `a`
Any `simp only` does this on the side; `simp only []` does only this. -/
example (P : ℕ → Prop) (a b : ℕ) (h : P a) : P (a, b).1 := by
  simp only []
  exact h

/-! ## Rescaling: distribute, regroup, merge exponentials -/

/-! ### R8. `add_mul` · `(a + b) * c = a * c + b * c` -/
example (a b c : ℝ) (P : ℝ → Prop) (h : P (a * c + b * c)) : P ((a + b) * c) := by
  rw [add_mul]
  exact h

/-! ### R9. `mul_assoc` · `a * b * c = a * (b * c)`: bring two factors together -/
example (a b c : ℝ) (P : ℝ → Prop) (h : P (a * (b * c))) : P (a * b * c) := by
  rw [mul_assoc]
  exact h

/-! ### R10. `rw [← Real.exp_add]` · `exp a * exp b` → `exp (a + b)` (E175 R1)
With several products of two exponentials, `rw` merges the first one it meets, reading left to right. -/
example (a b c d : ℝ) (P : ℝ → ℝ → Prop) (h : P (Real.exp (a + b)) (Real.exp c * Real.exp d)) :
    P (Real.exp a * Real.exp b) (Real.exp c * Real.exp d) := by
  rw [← Real.exp_add]
  exact h

/-! ### R11. `sub_add_sub_cancel` · `a - b + (b - c) = a - c` (E175 R2) -/
example (a b c : ℝ) (P : ℝ → Prop) (h : P (a - c)) : P (a - b + (b - c)) := by
  rw [sub_add_sub_cancel]
  exact h

/-! ### R12. `add_assoc` · `a + b + c = a + (b + c)`; when the goal becomes `t = t`, `rw` closes it -/
example (a b c : ℝ) : a + b + c = a + (b + c) := by
  rw [add_assoc]

/-! ## From `List.max?` to a fold -/

/-! ### R13. `simp only [List.max?] at h` · context: `(x :: xs).max?` → `some (List.foldl max x xs)`
Core defines the max of a nonempty list as a fold of `max` from its first element. -/
example (x M : ℝ) (xs : List ℝ) (h : (x :: xs).max? = some M) (P : Prop)
    (k : some (xs.foldl max x) = some M → P) : P := by
  simp only [List.max?] at h
  exact k h

/-! ### R14. `simp only [Option.some.injEq] at h` · context: `some a = some b` → `a = b` -/
example (a b : ℝ) (h : some a = some b) (P : Prop) (k : a = b → P) : P := by
  simp only [Option.some.injEq] at h
  exact k h

/-! ### R15. `rw [h]` with `h : t = M` · goal: every `t`, also inside `fun y => …`
This works because `t` does not mention the bound `y`. -/
example (t M : ℝ) (h : t = M) (l : List ℝ) (P : ℝ → List ℝ → Prop)
    (k : P M (l.map fun y => y - M)) : P t (l.map fun y => y - t) := by
  rw [h]
  exact k

/-! ## Using a lemma whose hypothesis holds by `rfl` -/

/-! ### R16. `rw [lemma a _ rfl]` · goal: `rfl` proves the hypothesis, and `_` is found while doing so
Here `rfl` proves `a + a = ?b`, which sets `?b := a + a`. -/
theorem twice_eq (a b : ℕ) (h : a + a = b) : 2 * a = b := by omega
example (a : ℕ) (P : ℕ → Prop) (h : P (a + a)) : P (2 * a) := by
  rw [twice_eq a _ rfl]
  exact h

/-! ## Normalizing a sum -/

/-! ### R17. `simp only [div_eq_mul_inv]` · goal: `a / b` → `a * b⁻¹`, also under `fun` -/
example (l : List ℝ) (f : ℝ → ℝ) (c : ℝ) (P : List ℝ → Prop) (h : P (l.map fun y => f y * c⁻¹)) :
    P (l.map fun y => f y / c) := by
  simp only [div_eq_mul_inv]
  exact h

/-! ### R18. `List.sum_map_mul_right` · `(map (fun b => f b * r) l).sum = (map f l).sum * r` -/
example (l : List ℝ) (f : ℝ → ℝ) (r : ℝ) (P : ℝ → Prop) (h : P ((l.map f).sum * r)) :
    P (l.map fun b => f b * r).sum := by
  rw [List.sum_map_mul_right]
  exact h

/-! ### R19. `apply mul_inv_cancel₀` · goal `a * a⁻¹ = 1` → `a ≠ 0` -/
example (a : ℝ) (ha : a ≠ 0) : a * a⁻¹ = 1 := by
  apply mul_inv_cancel₀
  exact ha

/-! ### R20. `apply ne_of_gt` · goal `a ≠ 0` → `0 < a` -/
example (a : ℝ) (ha : 0 < a) : a ≠ 0 := by
  apply ne_of_gt
  exact ha

/-! ### R21. `apply List.sum_pos` · goal `0 < l.sum` → every element positive, and `l ≠ []` -/
example (l : List ℝ) (hpos : ∀ z ∈ l, 0 < z) (hne : l ≠ []) : 0 < l.sum := by
  apply List.sum_pos
  · exact hpos
  · exact hne

/-! ### R22. `simp [Real.exp_pos]` · closes `∀ z ∈ map (fun y => exp …) l, 0 < z`
Plain `simp` stops at `∀ a ∈ l, 0 < Real.exp …`: it needs `Real.exp_pos : 0 < Real.exp x`. -/
example (l : List ℝ) (c : ℝ) : ∀ z ∈ l.map (fun y => Real.exp (y - c)), 0 < z := by
  simp [Real.exp_pos]

/-! ### R23. `simp` · closes `map f (a :: l) ≠ []` -/
example (f : ℝ → ℝ) (a : ℝ) (l : List ℝ) : (a :: l).map f ≠ [] := by
  simp

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A running (sum, count) fold: induction with the state kept general (R1–R7) -/
example (xs : List ℕ) (a n : ℕ) : xs.foldl cnt (a, n) = (a + xs.sum, n + xs.length) := by
  induction xs generalizing a n with | nil => ?_ | cons y ys ih => ?_
  · simp
  rw [List.foldl_cons]
  rw [cnt]
  rw [ih]
  simp only [List.sum_cons, List.length_cons]
  rw [add_assoc]
  rw [add_assoc]
  rw [Nat.add_comm 1]

/-! ### W2. Rescale a running sum plus a new term to a new reference `s` (R8–R11) -/
example (c p q r s : ℝ) :
    (c * Real.exp (p - q) + Real.exp (r - q)) * Real.exp (q - s) =
      c * Real.exp (p - s) + Real.exp (r - s) := by
  rw [add_mul]
  rw [mul_assoc]
  rw [← Real.exp_add]
  rw [← Real.exp_add]
  rw [sub_add_sub_cancel]
  rw [sub_add_sub_cancel]

/-! ### W3. Positive weights divided by their total sum to 1 (R17–R23) -/
example (a : ℝ) (l : List ℝ) :
    ((a :: l).map fun y => Real.exp (2 * y) / ((a :: l).map fun z => Real.exp (2 * z)).sum).sum
      = 1 := by
  simp only [div_eq_mul_inv]
  rw [List.sum_map_mul_right]
  apply mul_inv_cancel₀
  apply ne_of_gt
  apply List.sum_pos
  · simp [Real.exp_pos]
  · simp

end M342Guide
