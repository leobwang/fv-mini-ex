/- Guide for M399 (Multi-contact LCP: uniqueness and the contact QP).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became. When a
step changes a hypothesis or adds one, the goal is just `G`.
Part W: worked combinations on statements that are NOT the exercise's.
Assumed: Lean basics.
-/
import Mathlib

open Matrix

namespace M399Guide

/-! # Part R · Reference entries -/

/-! ## Hypotheses -/

/-! ### R1. `obtain ⟨h1, h2, h3⟩ := h` · context: `h` → its three parts
It sees through a definition: `h : Small a` need not be unfolded first. -/
def Small (a : ℝ) : Prop := 0 ≤ a ∧ a ≤ 1 ∧ a ≠ 1 / 2
example (a : ℝ) (G : Prop) (g : 0 ≤ a → a ≤ 1 → a ≠ 1 / 2 → G) (h : Small a) : G := by
  obtain ⟨h1, h2, h3⟩ := h
  exact g h1 h2 h3

/-! ### R2. `by_contra hne` · goal: `A` → `False`; context gains `hne : ¬A` -/
example (A : Prop) (f : ¬A → False) : A := by
  by_contra hne
  exact f hne

/-! ### R3. `sub_ne_zero.mpr hne` · a proof of `u - v ≠ 0` from `hne : ¬u = v` -/
example {n : ℕ} (u v : Fin n → ℝ) (hne : ¬u = v) : u - v ≠ 0 := by
  exact sub_ne_zero.mpr hne

/-! ### R4. `have hp := H u hu` · context gains the `∀` fact `H` at the vector `u` you choose -/
example {n : ℕ} (F : (Fin n → ℝ) → ℝ) (G : Prop) (H : ∀ x ≠ 0, 0 < F x) (u : Fin n → ℝ)
    (hu : u ≠ 0) (g : 0 < F u → G) : G := by
  have hp := H u hu
  exact g hp

/-! ### R5. `dotProduct_nonneg_of_nonneg hu hv` · context gains `0 ≤ u ⬝ᵥ v` from `0 ≤ u` and `0 ≤ v` -/
example {n : ℕ} (u v : Fin n → ℝ) (G : Prop) (g : 0 ≤ u ⬝ᵥ v → G) (hu : 0 ≤ u) (hv : 0 ≤ v) : G := by
  have h1 := dotProduct_nonneg_of_nonneg hu hv
  exact g h1

/-! ## Multiplying out -/

/-! ### R6. `mulVec_sub` · goal: matrix times a difference → a difference -/
example {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ) (P : (Fin n → ℝ) → Prop)
    (h : P (A *ᵥ u - A *ᵥ v)) : P (A *ᵥ (u - v)) := by
  rw [mulVec_sub]
  exact h

/-! ### R7. `dotProduct_sub` · goal: a difference on the right of `⬝ᵥ` → a difference of numbers -/
example {n : ℕ} (u v w : Fin n → ℝ) (P : ℝ → Prop) (h : P (u ⬝ᵥ v - u ⬝ᵥ w)) :
    P (u ⬝ᵥ (v - w)) := by
  rw [dotProduct_sub]
  exact h

/-! ### R8. `sub_dotProduct` · goal: a difference on the left of `⬝ᵥ` → a difference of numbers -/
example {n : ℕ} (u v w : Fin n → ℝ) (P : ℝ → Prop) (h : P (u ⬝ᵥ w - v ⬝ᵥ w)) :
    P ((u - v) ⬝ᵥ w) := by
  rw [sub_dotProduct]
  exact h

/-! ### R9. `dotProduct_add` · goal: a sum on the right of `⬝ᵥ` → a sum of numbers -/
example {n : ℕ} (u v w : Fin n → ℝ) (P : ℝ → Prop) (h : P (u ⬝ᵥ v + u ⬝ᵥ w)) :
    P (u ⬝ᵥ (v + w)) := by
  rw [dotProduct_add]
  exact h

/-! ### R10. `simp only [lemmas] at h1 h2` · context: rewrites `h1` and `h2` until no lemma applies
Each lemma may be used in some of the hypotheses only. -/
example {n : ℕ} (u v w : Fin n → ℝ) (G : Prop)
    (g : 0 ≤ u ⬝ᵥ v - u ⬝ᵥ w → 0 ≤ w ⬝ᵥ u + w ⬝ᵥ v → G)
    (h1 : 0 ≤ u ⬝ᵥ (v - w)) (h2 : 0 ≤ w ⬝ᵥ (u + v)) : G := by
  simp only [dotProduct_sub, dotProduct_add] at h1 h2
  exact g h1 h2

/-! With the name of a definition and no `at`, it replaces the name by its body in the goal. -/
noncomputable def half (a : ℝ) : ℝ := a / 2
example (a : ℝ) (P : ℝ → Prop) (h : P (a / 2)) : P (half a) := by
  simp only [half]
  exact h

/-! ### R11. `linarith` · closes a linear goal, or `False`; each `u ⬝ᵥ v` counts as one unknown -/
example {n : ℕ} (u v w : Fin n → ℝ) (h1 : 0 < u ⬝ᵥ v - u ⬝ᵥ w) (h2 : u ⬝ᵥ v = 0)
    (h3 : 0 ≤ u ⬝ᵥ w) : False := by
  linarith

/-! ## Moving a matrix across a dot product -/

/-! ### R12. `dotProduct_mulVec` · goal: the matrix moves to the left vector: `u ⬝ᵥ A *ᵥ v` → `u ᵥ* A ⬝ᵥ v` -/
example {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ) (P : ℝ → Prop)
    (h : P (u ᵥ* A ⬝ᵥ v)) : P (u ⬝ᵥ A *ᵥ v) := by
  rw [dotProduct_mulVec]
  exact h

/-! ### R13. `← mulVec_transpose` · goal: row vector times `A` → `Aᵀ` times column vector -/
example {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ) (P : (Fin n → ℝ) → Prop)
    (h : P (Aᵀ *ᵥ u)) : P (u ᵥ* A) := by
  rw [← mulVec_transpose]
  exact h

/-! ### R14. `dotProduct_comm u v` · goal: `u ⬝ᵥ v` → `v ⬝ᵥ u`
With `u v` given, only that product is turned around. Without them, `rw` takes the first `⬝ᵥ` it finds. -/
example {n : ℕ} (u v w : Fin n → ℝ) (P : ℝ → Prop) (h : P (w ⬝ᵥ u + v ⬝ᵥ u)) :
    P (w ⬝ᵥ u + u ⬝ᵥ v) := by
  rw [dotProduct_comm u v]
  exact h

/-! # Part W · Worked combinations (not the exercise's statements) -/

/-! ### W1. Definiteness applied to a difference (R2, R3, R4, R6): `A` sends different vectors to
different vectors -/
example {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ)
    (H : ∀ x ≠ 0, 0 < x ⬝ᵥ (A *ᵥ x)) (h : A *ᵥ u = A *ᵥ v) : u = v := by
  by_contra hne
  have hp := H (u - v) (sub_ne_zero.mpr hne)
  rw [mulVec_sub, h, sub_self, dotProduct_zero] at hp
  exact lt_irrefl 0 hp

/-! ### W2. Multiply out, then `linarith` (R4, R6–R8, R10, R11): mixed terms are bounded by pure ones -/
example {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ)
    (H : ∀ x, 0 ≤ x ⬝ᵥ (A *ᵥ x)) :
    u ⬝ᵥ A *ᵥ v + v ⬝ᵥ A *ᵥ u ≤ u ⬝ᵥ A *ᵥ u + v ⬝ᵥ A *ᵥ v := by
  have hp := H (u - v)
  simp only [mulVec_sub, dotProduct_sub, sub_dotProduct] at hp
  linarith

/-! ### W3. A transpose moves to the other side of `⬝ᵥ` as the plain matrix (R13, R12, both reversed) -/
example {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ) :
    Aᵀ *ᵥ u ⬝ᵥ v = u ⬝ᵥ A *ᵥ v := by
  rw [mulVec_transpose]
  rw [← dotProduct_mulVec]

end M399Guide
