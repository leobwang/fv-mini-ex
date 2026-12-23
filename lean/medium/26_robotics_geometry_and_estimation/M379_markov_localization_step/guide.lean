/- Guide for M379 (One step of Markov localization is the exact Bayes posterior).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. In entries
that add a hypothesis, `G` is the whole goal and `g` only finishes the example. A hypothesis `h` is
there for the same reason: it shows what the goal became (in R17, `h` is the equation being used).
`K : Fin m → Fin n → ℝ` is a table of numbers with `m` rows and `n` columns.
Part W: worked combinations on objects that are NOT the exercise's (a table whose rows sum to 1, shares of
a known total, a scaled table, an all-zero vector).
Assumed: Lean basics.
-/
import Mathlib

namespace M379Guide

/-! # Part R · Reference entries -/

/-! ## Taking apart, splitting, unfolding -/

/-! ### R1. `obtain ⟨h1, h2⟩ := h` · context: a conjunction → its two parts
It also opens a definition whose body is `A ∧ B`, as `Bounded` is here. -/
def Bounded (x : ℝ) : Prop := 0 ≤ x ∧ x ≤ 5
example (x : ℝ) (G : Prop) (g : 0 ≤ x → x ≤ 5 → G) (h : Bounded x) : G := by
  obtain ⟨h1, h2⟩ := h
  exact g h1 h2

/-! ### R2. `refine ⟨?_, ?_⟩` · goal → two goals; it opens such a definition too -/
example (x : ℝ) (h1 : 0 ≤ x) (h2 : x ≤ 5) : Bounded x := by
  refine ⟨?_, ?_⟩
  exacts [h1, h2]

/-! ### R3. `intro i` · goal `∀ i, …` → context gains `i` -/
example {n : ℕ} (Q : Fin n → Prop) (h : ∀ i, Q i) : ∀ i, Q i := by
  intro i
  exact h i

/-! ### R4. `simp only [D]` · goal: a defined name → its body, with the argument put in -/
def D {n : ℕ} (f : Fin n → ℝ) : Fin n → ℝ := fun j => f j + 3
example {n : ℕ} (f : Fin n → ℝ) (j : Fin n) (P : ℝ → Prop) (h : P (f j + 3)) : P (D f j) := by
  simp only [D]
  exact h

/-! ## Sums of numbers `≥ 0`, and swapping a double sum -/

/-! ### R5. `Finset.sum_nonneg` · closes `0 ≤ ∑ i, f i`
`Finset.sum_nonneg : (∀ i ∈ s, 0 ≤ f i) → 0 ≤ ∑ i ∈ s, f i`. The `_` is the proof of `i ∈ univ`. -/
example {n : ℕ} (f : Fin n → ℝ) (hf : ∀ i, 0 ≤ f i) : 0 ≤ ∑ i, f i := by
  exact Finset.sum_nonneg fun i _ => hf i

/-! ### R6. `mul_nonneg` · closes `0 ≤ x * y` · `mul_nonneg : 0 ≤ a → 0 ≤ b → 0 ≤ a * b` -/
example (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x * y := by
  exact mul_nonneg hx hy

/-! ### R7. `Finset.sum_comm` · goal: the two sums of a double sum change places -/
example {m n : ℕ} (K : Fin m → Fin n → ℝ) (P : ℝ → Prop) (h : P (∑ i, ∑ j, K i j)) :
    P (∑ j, ∑ i, K i j) := by
  rw [Finset.sum_comm]
  exact h

/-! ### R8. `Finset.mul_sum`, right to left · goal: a constant factor leaves the sum
`Finset.mul_sum : b * ∑ i ∈ s, f i = ∑ i ∈ s, b * f i` (`s` and `f` are explicit arguments).
`simp only [← …]` also works under an outer `∑`, where `rw` does not. -/
example {m n : ℕ} (c : Fin m → ℝ) (K : Fin m → Fin n → ℝ) (P : ℝ → Prop)
    (h : P (∑ i, c i * ∑ j, K i j)) : P (∑ i, ∑ j, c i * K i j) := by
  simp only [← Finset.mul_sum]
  exact h

/-! ### R9. `simp only [hK, mul_one]` · goal: use `hK : ∀ i, … = 1` for every term, then drop `* 1` -/
example {m n : ℕ} (c : Fin m → ℝ) (K : Fin m → Fin n → ℝ) (hK : ∀ i, ∑ j, K i j = 1) (P : ℝ → Prop)
    (h : P (∑ i, c i)) : P (∑ i, c i * ∑ j, K i j) := by
  simp only [hK, mul_one]
  exact h

/-! ## Quotients -/

/-! ### R10. `obtain ⟨h1, _⟩ := thm x hx` · context: use a proved theorem and keep one part -/
example (A B : ℝ → Prop) (thm : ∀ x, 0 ≤ x → A x ∧ B x) (x : ℝ) (hx : 0 ≤ x) (G : Prop) (g : A x → G) :
    G := by
  obtain ⟨h1, _⟩ := thm x hx
  exact g h1

/-! ### R11. `div_nonneg` · closes `0 ≤ x / s` · `div_nonneg : 0 ≤ a → 0 ≤ b → 0 ≤ a / b`
For `hs : 0 < s`, `hs.le` is the proof of `0 ≤ s`. -/
example (x s : ℝ) (hx : 0 ≤ x) (hs : 0 < s) : 0 ≤ x / s := by
  exact div_nonneg hx hs.le

/-! ### R12. `Finset.sum_div`, right to left · goal: a sum of fractions over `s` → one fraction
`Finset.sum_div : (∑ i ∈ s, f i) / a = ∑ i ∈ s, f i / a`. -/
example {n : ℕ} (f : Fin n → ℝ) (s : ℝ) (P : ℝ → Prop) (h : P ((∑ i, f i) / s)) :
    P (∑ i, f i / s) := by
  rw [← Finset.sum_div]
  exact h

/-! ### R13. `div_self` · closes `s / s = 1` · `div_self : a ≠ 0 → a / a = 1`
For `hs : 0 < s`, `hs.ne'` is the proof of `s ≠ 0`. -/
example (s : ℝ) (hs : 0 < s) : s / s = 1 := by
  exact div_self hs.ne'

/-! ## Comparing two sums -/

/-! ### R14. `Finset.mul_sum`, left to right · goal: a factor goes into the sum -/
example {n : ℕ} (c : ℝ) (f : Fin n → ℝ) (P : ℝ → Prop) (h : P (∑ i, c * f i)) : P (c * ∑ i, f i) := by
  rw [Finset.mul_sum]
  exact h

/-! ### R15. `apply Finset.sum_congr rfl` · goal: two sums are equal → their terms are equal -/
example {n : ℕ} (f k : Fin n → ℝ) (h : ∀ i, f i = k i) : ∑ i, f i = ∑ i, k i := by
  apply Finset.sum_congr rfl
  intro i _
  exact h i

/-! ### R16. `ring` · closes an identity of commutative rings; here: reorder a product -/
example (x y z : ℝ) : x * (y * z) = z * x * y := by
  ring

/-! ### R17. `simp only [h]` with `h : ∀ k, f k = u k` · goal: rewrites every `f _`, also under `∑ k` -/
example {n : ℕ} (f u : Fin n → ℝ) (j : Fin n) (h : ∀ k, f k = u k) (P : ℝ → Prop)
    (g : P (u j / ∑ k, u k)) : P (f j / ∑ k, f k) := by
  simp only [h]
  exact g

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. Swap, then use the row sums: R7, R9. A table with `m` rows that each sum to 1 has total `m` -/
example {m n : ℕ} (K : Fin m → Fin n → ℝ) (hK : ∀ i, ∑ j, K i j = 1) : ∑ j, ∑ i, K i j = m := by
  rw [Finset.sum_comm]
  simp only [hK]
  simp

/-! ### W2. Shares of a known total `s` add up to 1: R12, `rw`, R13 -/
example {n : ℕ} (f : Fin n → ℝ) (s : ℝ) (hf : ∑ i, f i = s) (hs : 0 < s) : ∑ i, f i / s = 1 := by
  rw [← Finset.sum_div]
  rw [hf]
  exact div_self hs.ne'

/-! ### W3. Prove a fact about one column `k`: R14, R15, R16 -/
example {m n : ℕ} (c : ℝ) (K : Fin m → Fin n → ℝ) (k : Fin n) :
    c * ∑ i, K i k = ∑ i, K i k * c := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-! ### W4. Use that fact for every `k` under `∑ k`, then swap: R17, R7 -/
example {m n : ℕ} (c : ℝ) (K : Fin m → Fin n → ℝ) (h : ∀ k, c * ∑ i, K i k = ∑ i, K i k * c) :
    ∑ k, c * ∑ i, K i k = ∑ i, ∑ k, K i k * c := by
  simp only [h]
  rw [Finset.sum_comm]

/-! ### W5. Why a positive total is needed: in Lean `a / 0 = 0`, so shares of total 0 add up to 0, not 1 -/
example {n : ℕ} (f : Fin n → ℝ) (hf : ∀ i, f i = 0) : ∑ i, f i / ∑ k, f k = 0 := by
  simp [hf]

end M379Guide
