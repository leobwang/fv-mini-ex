/- Guide for M347 (CuTe composition with a strided layout).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (a ring-buffer slot `slot`, the
squares `sq`).
Assumed: Lean basics.
-/
import Mathlib

namespace M347Guide

/-! # Part R · Reference entries -/

/-! ## Equations between functions and composition -/

/-! ### R1. `funext x` · goal `f = g` (functions) → context gains `x`, goal `f x = g x` -/
example {α β : Type} (f g : α → β) (h : ∀ x, f x = g x) : f = g := by
  funext x
  exact h x

/-! ### R2. `Function.comp_apply` · goal: `(f ∘ g) x` → `f (g x)` -/
example {α β γ : Type} (f : β → γ) (g : α → β) (x : α) (P : γ → Prop) (h : P (f (g x))) :
    P ((f ∘ g) x) := by
  rw [Function.comp_apply]
  exact h

/-! ### R3. `simp only [u]` · goal: every `u a b`, whatever its arguments → the body of `u`
`rw [u]` would unfold only the occurrences with the same arguments as the first one it finds. -/
def u (a b : ℕ) : ℕ := a + 2 * b
example (x y : ℕ) (P : ℕ → ℕ → Prop) (h : P (1 + 2 * x) (y + 2 * 3)) : P (u 1 x) (u y 3) := by
  simp only [u]
  exact h

/-! ## Scaling a `%` and a `/` by a common factor -/

/-! ### R4. `Nat.mul_mod_mul_left` · goal: `z * x % (z * y)` → `z * (x % y)` -/
example (z x y : ℕ) (P : ℕ → Prop) (h : P (z * (x % y))) : P (z * x % (z * y)) := by
  rw [Nat.mul_mod_mul_left]
  exact h

/-! ### R5. `Nat.mul_div_mul_left _ _ hz` · goal: `z * x / (z * y)` → `x / y`, given `hz : 0 < z` -/
example (z x y : ℕ) (hz : 0 < z) (P : ℕ → Prop) (h : P (x / y)) : P (z * x / (z * y)) := by
  rw [Nat.mul_div_mul_left _ _ hz]
  exact h

/-! ### R6. `ring` with `%` and `/` inside · closes; `m % n` and `m / n` count as plain unknowns -/
example (a b c m n : ℕ) : b * (c * (m / n)) + m % n * a = a * (m % n) + c * b * (m / n) := by
  ring

/-! ## Refuting an existential -/

/-! ### R7. `rintro ⟨k, hk⟩` · goal `¬ ∃ k, Q k` → goal `False`, context gains `k` and `hk : Q k` -/
example (Q : ℕ → Prop) (h : ∀ k, Q k → False) : ¬ ∃ k, Q k := by
  rintro ⟨k, hk⟩
  exact h k hk

/-! ### R8. `have h1 := hk 1 (by norm_num)` · context gains the instance `i := 1` of `∀ i < 3, Q i`
`∀ i < 3, Q i` is `∀ i, i < 3 → Q i`: give `i`, then a proof of `1 < 3`. -/
example (Q : ℕ → Prop) (hk : ∀ i < 3, Q i) (h : Q 1 → False) : False := by
  have h1 := hk 1 (by norm_num)
  exact h h1

/-! ### R9. `simp only [u] at h1 h2` · context: `u` unfolded in the hypotheses `h1`, `h2` -/
example (k : ℕ) (h1 : u 1 1 = k) (h2 : u 2 1 = 2 * k) (h : 1 + 2 * 1 = k → 2 + 2 * 1 = 2 * k → False) :
    False := by
  simp only [u] at h1 h2
  exact h h1 h2

/-! ### R10. `omega` · closes linear arithmetic over `ℕ`, using the hypotheses
`%` and `/` by numerals and products with a numeral factor are fine; an unfolded name is not. -/
example (k : ℕ) (h1 : 5 % 3 * 2 = k) (h2 : 10 % 3 * 2 + 10 / 3 = 2 * k) : False := by
  omega

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A ring-buffer slot read with stride 2: R1, R2, R3, then R4 closes the goal -/
def slot (s x : ℕ) : ℕ := x % s
example (s : ℕ) : slot (2 * s) ∘ (fun i => 2 * i) = fun i => 2 * slot s i := by
  funext x
  rw [Function.comp_apply]
  simp only [slot]
  rw [Nat.mul_mod_mul_left]

/-! ### W2. The squares 0, 1, 4 are no single stride: R7, R8, R9, R10 -/
def sq (x : ℕ) : ℕ := x * x
example : ¬ ∃ k : ℕ, ∀ i < 3, sq i = i * k := by
  rintro ⟨k, hk⟩
  have h1 := hk 1 (by norm_num)
  have h2 := hk 2 (by norm_num)
  simp only [sq] at h1 h2
  omega

end M347Guide
