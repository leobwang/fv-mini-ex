/- Guide for E150 (Diffie-Hellman key agreement).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (a cube map on `ZMod p`).
Assumed: Lean basics (E001–E033).
-/
import Mathlib

namespace E150Guide

/-! # Part R · Reference entries -/

/-! ## Opening definitions -/

/-! ### R1. `unfold D₁ D₂` · goal: each name → its body, outermost first
`ZMod p` is the integers mod `p`; `y ^ n` with `n : ℕ` is `y` multiplied by itself `n` times. -/
def sq {p : ℕ} (y : ZMod p) : ZMod p := y ^ 2
def cube {p : ℕ} (y : ZMod p) : ZMod p := y ^ 3
example {p : ℕ} (y : ZMod p) (P : ZMod p → Prop) (h : P ((y ^ 2) ^ 3)) : P (cube (sq y)) := by
  unfold cube sq
  exact h

/-! ## Exponent arithmetic -/

/-! ### R2. `pow_mul` · `a ^ (m * n) = (a ^ m) ^ n`; right to left, `rw [← pow_mul]` merges a power of
a power into one exponent -/
example {M : Type} [Monoid M] (a : M) (m n : ℕ) (P : M → Prop) (h : P (a ^ (m * n))) :
    P ((a ^ m) ^ n) := by
  rw [← pow_mul]
  exact h

/-! ### R3. `mul_comm` · `a * b = b * a` · goal: the first product found → its swap
`rw [mul_comm m n]` names the product to swap; `rw [mul_comm]` takes the first one it meets. -/
example (m n : ℕ) (P : ℕ → Prop) (h : P (n * m)) : P (m * n) := by
  rw [mul_comm]
  exact h

/-! ## Rewriting with a proved equation that has variables -/

/-! ### R4. `rw [hf]` with `hf : ∀ x, f x = k x` · goal: only the first match is rewritten
The first match fixes `x`; `rw` then rewrites that instance everywhere and nothing else. A second
`rw [hf]` rewrites the next one. An earlier `theorem` works the same way: `rw [my_theorem]`. -/
example (f k : ℕ → ℕ) (hf : ∀ x, f x = k x) (a b : ℕ) (P : ℕ → ℕ → Prop) (h : P (k a) (k b)) :
    P (f a) (f b) := by
  rw [hf]
  rw [hf]
  exact h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. Unfold, merge the exponents, swap the factors: R1, R2, R3
The last `rw` leaves `y ^ (3 * n) = y ^ (3 * n)`, which `rw` closes by itself. -/
theorem cube_pow {p : ℕ} (y : ZMod p) (n : ℕ) : cube (y ^ n) = y ^ (3 * n) := by
  unfold cube
  rw [← pow_mul]
  rw [mul_comm]

/-! ### W2. Use W1 as a rewrite rule, once per occurrence: R4 -/
example {p : ℕ} (y : ZMod p) (m n : ℕ) :
    cube (y ^ m) * cube (y ^ n) = y ^ (3 * m) * y ^ (3 * n) := by
  rw [cube_pow]
  rw [cube_pow]

end E150Guide
