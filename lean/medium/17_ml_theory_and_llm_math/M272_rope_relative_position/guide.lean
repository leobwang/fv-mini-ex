/- Guide for M272 (RoPE scores depend only on relative position).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (two angles `a b` and no sum,
a sum of norms without the square, a shift added on the left).
Assumed: Lean basics (E001–E033).
-/
import Mathlib

open Finset Complex

namespace M272Guide

/-! # Part R · Reference entries -/

/-! ## Opening the definitions and going to one coordinate -/

/-- `spin φ z` turns every complex coordinate `z i` by its own angle `φ i`. -/
noncomputable def spin {ι : Type} [Fintype ι] (φ : ι → ℝ) (z : ι → ℂ) : ι → ℂ :=
  fun i => z i * cexp (↑(φ i) * I)

/-- `pair z w` multiplies two complex vectors coordinate by coordinate and adds up. -/
def pair {ι : Type} [Fintype ι] (z w : ι → ℂ) : ℂ :=
  ∑ i, z i * w i

/-! ### R1. `unfold pair spin` · goal: both names → their bodies, each applied to its index
`unfold` puts `spin φ z i` in as `z i * cexp (↑(φ i) * I)`: the body's `fun i` is applied to `i`. -/
example {ι : Type} [Fintype ι] (φ : ι → ℝ) (z w : ι → ℂ) (P : ℂ → Prop)
    (h : P (∑ i, z i * cexp (↑(φ i) * I) * w i)) : P (pair (spin φ z) w) := by
  unfold pair spin
  exact h

/-! ### R2. `congr 1` · goal `S.re = T.re` → `S = T`
`congr 1` strips one function application that both sides share, here `Complex.re`. -/
example (S T : ℂ) (h : T = S) : S.re = T.re := by
  congr 1
  exact h.symm

/-! ### R3. `apply Finset.sum_congr rfl` · goal: two sums over the same indices → equal terms
`Finset.sum_congr : s₁ = s₂ → (∀ x ∈ s₂, f x = g x) → s₁.sum f = s₂.sum g`. `rfl` says both sums run
over `univ`; what is left is one equation per index. Follow it with `intro i _`. -/
example {ι : Type} [Fintype ι] (f g : ι → ℂ) (h : ∀ i, f i = g i) : ∑ i, f i = ∑ i, g i := by
  apply Finset.sum_congr rfl
  intro i _
  exact h i

/-! ## Conjugating a rotation -/

/-! ### R4. `rw [map_mul]` · goal: `starRingEnd ℂ (z * w)` → `starRingEnd ℂ z * starRingEnd ℂ w`
`map_mul f x y : f (x * y) = f x * f y` for any map `f` that respects `*`; the complex conjugate
`starRingEnd ℂ` is one. -/
example (z w : ℂ) (P : ℂ → Prop) (h : P (starRingEnd ℂ z * starRingEnd ℂ w)) :
    P (starRingEnd ℂ (z * w)) := by
  rw [map_mul]
  exact h

/-! ### R5. `rw [← Complex.exp_conj]` · goal: `starRingEnd ℂ (cexp z)` → `cexp (starRingEnd ℂ z)`
`Complex.exp_conj x : cexp (starRingEnd ℂ x) = starRingEnd ℂ (cexp x)`; `←` uses it right to left. -/
example (z : ℂ) (P : ℂ → Prop) (h : P (cexp (starRingEnd ℂ z))) : P (starRingEnd ℂ (cexp z)) := by
  rw [← Complex.exp_conj]
  exact h

/-! ### R6. `rw [Complex.conj_ofReal]` · goal: `starRingEnd ℂ ↑r` → `↑r` (a real number is its own conjugate) -/
example (r : ℝ) (P : ℂ → Prop) (h : P ↑r) : P (starRingEnd ℂ ↑r) := by
  rw [Complex.conj_ofReal]
  exact h

/-! ### R7. `rw [Complex.conj_I]` · goal: `starRingEnd ℂ I` → `-I` -/
example (P : ℂ → Prop) (h : P (-I)) : P (starRingEnd ℂ I) := by
  rw [Complex.conj_I]
  exact h

/-! ## Merging the two rotations -/

/-! ### R8. `rw [mul_mul_mul_comm]` · goal: `a * b * (c * d)` → `a * c * (b * d)` -/
example (a b c d : ℂ) (P : ℂ → Prop) (h : P (a * c * (b * d))) : P (a * b * (c * d)) := by
  rw [mul_mul_mul_comm]
  exact h

/-! ### R9. `rw [← Complex.exp_add]` · goal: `cexp x * cexp y` → `cexp (x + y)`
`Complex.exp_add x y : cexp (x + y) = cexp x * cexp y`; `←` uses it right to left. -/
example (x y : ℂ) (P : ℂ → Prop) (h : P (cexp (x + y))) : P (cexp x * cexp y) := by
  rw [← Complex.exp_add]
  exact h

/-! ### R10. `push_cast` · goal: casts moved inward, `↑(↑m * r)` → `↑m * ↑r`, `↑(m - n)` → `↑m - ↑n`
Here `m n : ℤ` are cast to `ℝ`, and the real product to `ℂ`. Afterwards every cast sits on a single
variable, so `ring_nf` (R11) can compare the two sides. -/
example (m n : ℤ) (r : ℝ) (P : ℂ → Prop) (h : P ((↑m - ↑n) * ↑r)) :
    P (((((m - n : ℤ) : ℝ) * r : ℝ) : ℂ)) := by
  push_cast
  exact h

/-! ### R11. `ring_nf` · goal: a ring identity whose `cexp` arguments agree only up to ring laws → closed
`ring_nf` puts both sides in ring normal form, and it also normalizes the arguments of functions such as
`cexp`: `cexp (x + y)` and `cexp (y + x)` both become the same term. `ring` would treat them as two
different unknowns, fail, and print `Try this: ring_nf`. -/
example (z w x y : ℂ) : z * cexp (x + y) * w = w * z * cexp (y + x) := by
  ring_nf

/-! ## Using the first part twice -/

/-! ### R12. `rw [hF, hF]` · goal: two different instances of `F _ _` → `G (_ - _)`, one per `rw`
`hF : ∀ a b, F a b = G (a - b)`. Each `rw [hF]` takes the first `F _ _` it finds, fixes `a` and `b`
there, and rewrites that instance; the second `rw [hF]` then catches the other one. -/
example (F : ℤ → ℤ → ℝ) (G : ℤ → ℝ) (hF : ∀ a b, F a b = G (a - b)) (a b c d : ℤ)
    (P : ℝ → ℝ → Prop) (h : P (G (a - b)) (G (c - d))) : P (F a b) (F c d) := by
  rw [hF, hF]
  exact h

/-! ### R13. `rw [add_sub_add_right_eq_sub]` · goal: `a + c - (b + c)` → `a - b`
After the rewrite, `rw` tries `rfl`, which closes the goal when both sides became equal. -/
example (a b c : ℤ) (P : ℤ → Prop) (h : P (a - b)) : P (a + c - (b + c)) := by
  rw [add_sub_add_right_eq_sub]
  exact h

/-! ## Rotations keep lengths -/

/-! ### R14. `rw [norm_mul]` · goal: `‖z * w‖` → `‖z‖ * ‖w‖` (`‖z‖` is the modulus of `z`) -/
example (z w : ℂ) (P : ℝ → Prop) (h : P (‖z‖ * ‖w‖)) : P ‖z * w‖ := by
  rw [norm_mul]
  exact h

/-! ### R15. `rw [Complex.norm_exp_ofReal_mul_I]` · goal: `‖cexp (↑x * I)‖` → `1`
`Complex.norm_exp_ofReal_mul_I x : ‖cexp (↑x * I)‖ = 1`: a rotation has length 1. The exponent
must have exactly the shape `↑x * I` with `x : ℝ`. -/
example (x : ℝ) (P : ℝ → Prop) (h : P 1) : P ‖cexp (↑x * I)‖ := by
  rw [Complex.norm_exp_ofReal_mul_I]
  exact h

/-! ### R16. `rw [mul_one]` · goal: `a * 1` → `a`; `rw` then closes `a ^ 2 = a ^ 2` by `rfl` -/
example (a : ℝ) : (a * 1) ^ 2 = a ^ 2 := by
  rw [mul_one]

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. Turn `z` by `a` and `w` by `b`: the product with the conjugate turns by `a - b`.
R4, R5, R4, R6, R7, then R8, R9, R10, R11 -/
example (z w : ℂ) (a b : ℝ) :
    z * cexp (↑a * I) * starRingEnd ℂ (w * cexp (↑b * I)) =
      z * starRingEnd ℂ w * cexp (↑(a - b) * I) := by
  rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  rw [mul_mul_mul_comm, ← Complex.exp_add]
  push_cast
  ring_nf

/-! ### W2. Turning every coordinate keeps the sum of moduli (no square here): R3, R1, R14, R15, R16 -/
example {ι : Type} [Fintype ι] (φ : ι → ℝ) (z : ι → ℂ) : ∑ i, ‖spin φ z i‖ = ∑ i, ‖z i‖ := by
  apply Finset.sum_congr rfl
  intro i _
  unfold spin
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

/-! ### W3. A shift added on the LEFT cancels: R12, then `add_sub_add_left_eq_sub`
(`c + a - (c + b) = a - b`) in place of R13 -/
example (F : ℤ → ℤ → ℝ) (G : ℤ → ℝ) (hF : ∀ a b, F a b = G (a - b)) (a b c : ℤ) :
    F (c + a) (c + b) = F a b := by
  rw [hF, hF]
  rw [add_sub_add_left_eq_sub]

end M272Guide
