/- Guide for E153 (Dual numbers carry a derivative).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (a product of two different
dual numbers).
Assumed: Lean basics (E001–E033).
-/
import Mathlib

open DualNumber TrivSqZeroExt

namespace E153Guide

/-! # Part R · Reference entries
`R[ε]` is `DualNumber R`: the numbers `a + b ε` over a semiring `R` (ℝ in the exercise), with
`ε * ε = 0`. `inl a` is `a + 0 ε`; `fst d` is the real part `a`, `snd d` the ε-coefficient `b`. -/

/-! ## The dual unit -/

/-! ### R1. `DualNumber.eps_mul_eps` · `ε * ε = 0` · goal: `ε * ε` → `0` -/
example {R : Type} [Semiring R] (P : R[ε] → Prop) (h : P 0) : P (ε * ε) := by
  rw [DualNumber.eps_mul_eps]
  exact h

/-! ## Splitting an equation of dual numbers -/

/-! ### R2. `pow_two` · `a ^ 2 = a * a` · goal: a square → a product -/
example {M : Type} [Monoid M] (a : M) (P : M → Prop) (h : P (a * a)) : P (a ^ 2) := by
  rw [pow_two]
  exact h

/-! ### R3. `ext` (lemma `TrivSqZeroExt.ext`) · goal `d = e` → two goals: `fst` parts, `snd` parts -/
example {R : Type} [Semiring R] (d e : R[ε]) (h1 : fst d = fst e) (h2 : snd d = snd e) :
    d = e := by
  ext
  exacts [h1, h2]

/-! ## Components of a product -/

/-! ### R4. `TrivSqZeroExt.fst_mul` · `fst (d * e) = fst d * fst e` · goal -/
example {R : Type} [Semiring R] (d e : R[ε]) (P : R → Prop) (h : P (fst d * fst e)) :
    P (fst (d * e)) := by
  rw [TrivSqZeroExt.fst_mul]
  exact h

/-! ### R5. `DualNumber.snd_mul` · `snd (d * e) = fst d * snd e + snd d * fst e` (the product rule)
Write the full name: with both namespaces open, `snd_mul` alone is ambiguous. -/
example {R : Type} [Semiring R] (d e : R[ε]) (P : R → Prop)
    (h : P (fst d * snd e + snd d * fst e)) : P (snd (d * e)) := by
  rw [DualNumber.snd_mul]
  exact h

/-! ## Components of `inl`, `ε`, `+` and `•` (`simp` applies these by itself) -/

/-! ### R6. `TrivSqZeroExt.fst_add`, `TrivSqZeroExt.snd_add` · goal: components of a sum -/
example {R : Type} [Semiring R] (d e : R[ε]) (P : R → R → Prop)
    (h : P (fst d + fst e) (snd d + snd e)) : P (fst (d + e)) (snd (d + e)) := by
  rw [TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add]
  exact h

/-! ### R7. `TrivSqZeroExt.fst_inl`, `TrivSqZeroExt.snd_inl` · goal: `fst (inl a)` → `a`, `snd (inl a)` → `0` -/
example {R : Type} [Semiring R] (a : R) (P : R → R → Prop) (h : P a 0) :
    P (fst (inl a : R[ε])) (snd (inl a : R[ε])) := by
  rw [TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl]
  exact h

/-! ### R8. `DualNumber.fst_eps`, `DualNumber.snd_eps` · goal: `fst ε` → `0`, `snd ε` → `1` -/
example {R : Type} [Semiring R] (P : R → R → Prop) (h : P 0 1) :
    P (fst (ε : R[ε])) (snd (ε : R[ε])) := by
  rw [DualNumber.fst_eps, DualNumber.snd_eps]
  exact h

/-! ### R9. `TrivSqZeroExt.fst_smul`, `TrivSqZeroExt.snd_smul`, then `smul_eq_mul` · goal: components
of `c • d` → `c • (component)` → `c * (component)` -/
example {R : Type} [Semiring R] (c : R) (d : R[ε]) (P : R → R → Prop)
    (h : P (c * fst d) (c * snd d)) : P (fst (c • d)) (snd (c • d)) := by
  rw [TrivSqZeroExt.fst_smul, TrivSqZeroExt.snd_smul]
  rw [smul_eq_mul, smul_eq_mul]
  exact h

/-! ### R10. `simp` · goal: applies R6–R9 and drops `+ 0`, `* 1`, `* 0` in one step
The components of `inl a + b • ε` come out as `a` and `b`. -/
example {R : Type} [Semiring R] (a b : R) (P : R → R → Prop) (h : P a b) :
    P (fst (inl a + b • ε : R[ε])) (snd (inl a + b • ε : R[ε])) := by
  simp
  exact h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A product of two different dual numbers: R3, then R4 or R5, then R10 and `ring`
Each factor has ε-coefficient `1`, so by the product rule the product's is `a * 1 + 1 * b`. -/
example (a b : ℝ) : (inl a + ε : ℝ[ε]) * (inl b + ε) = inl (a * b) + (b + a) • ε := by
  ext
  · rw [TrivSqZeroExt.fst_mul]
    simp
  · rw [DualNumber.snd_mul]
    simp
    ring

/-! ### W2. The ε-coefficient alone, one step at a time: R5, R10, `ring`
`simp` leaves `a + b`, while the right side reads `b + a`: `ring` closes that. -/
example (a b : ℝ) : snd ((inl a + ε : ℝ[ε]) * (inl b + ε)) = b + a := by
  rw [DualNumber.snd_mul]
  simp
  ring

end E153Guide
