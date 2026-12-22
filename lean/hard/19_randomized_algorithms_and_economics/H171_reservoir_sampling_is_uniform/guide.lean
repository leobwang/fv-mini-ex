/- Guide for H171 (Reservoir sampling picks a uniform item).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (a blinking light, a coin turned over).
Assumed: Lean basics.
-/
import Mathlib

open scoped ENNReal

namespace H171Guide

/-- Toy: a light that blinks (`true`) for one draw out of `n + 3`. -/
noncomputable def blink (n : ℕ) : PMF Bool :=
  (PMF.uniformOfFintype (Fin (n + 3))).map fun j => if j = 1 then true else false

/-- Toy: a fair coin, turned over `n` times. `PMF.pure a` gives `a` with probability 1, so one turn takes the
side `b` to the other side `!b` for certain. -/
noncomputable def spin : ℕ → PMF Bool
  | 0 => PMF.uniformOfFintype Bool
  | n + 1 => (spin n).bind fun b => PMF.pure (!b)

/-! # Part R · Reference entries -/

/-! ## From a probability to a count -/

/-! ### R1. `rw [d]` · goal: a defined name → its body -/
example (n : ℕ) (P : PMF Bool → Prop)
    (h : P ((PMF.uniformOfFintype (Fin (n + 3))).map fun j => if j = 1 then true else false)) :
    P (blink n) := by
  rw [blink]
  exact h

/-! ### R2. `PMF.map_apply` · goal: a probability after `map` → a sum over the draws -/
open Classical in
example {α β : Type} (p : PMF α) (f : α → β) (b : β) (P : ℝ≥0∞ → Prop)
    (h : P (∑' a, if b = f a then p a else 0)) : P ((p.map f) b) := by
  rw [PMF.map_apply]
  exact h

/-! ### R3. `tsum_fintype` · goal: `∑'` over a finite type → a finite sum `∑` -/
example {α : Type} [Fintype α] (f : α → ℝ≥0∞) (P : ℝ≥0∞ → Prop) (h : P (∑ a, f a)) :
    P (∑' a, f a) := by
  rw [tsum_fintype]
  exact h

/-! ### R4. `simp only [PMF.uniformOfFintype_apply]` · goal: uniform weights, also under `∑` -/
example {α : Type} [Fintype α] [Nonempty α] (f : α → ℝ≥0∞) (P : ℝ≥0∞ → Prop)
    (h : P (∑ a, (↑(Fintype.card α))⁻¹ * f a)) :
    P (∑ a, PMF.uniformOfFintype α a * f a) := by
  simp only [PMF.uniformOfFintype_apply]
  exact h

/-! ### R5. `rw [← Finset.sum_filter]` · goal: a sum of `if … then … else 0` → a sum over a subset -/
example {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] (f : α → ℝ≥0∞) (P : ℝ≥0∞ → Prop)
    (h : P (∑ a with p a, f a)) : P (∑ a, if p a then f a else 0) := by
  rw [← Finset.sum_filter]
  exact h

/-! ### R6. `rw [Finset.sum_const]` · goal: a sum of equal terms → (number of terms) • term -/
example {α : Type} (S : Finset α) (c : ℝ≥0∞) (P : ℝ≥0∞ → Prop) (h : P (S.card • c)) :
    P (∑ _a ∈ S, c) := by
  rw [Finset.sum_const]
  exact h

/-! ## Finding the set of draws -/

/-! ### R7. `ext j` on finite sets · context gains `j`; goal `S = T` → same members -/
example {α : Type} (S T : Finset α) (h : ∀ j, j ∈ S ↔ j ∈ T) : S = T := by
  ext j
  exact h j

/-! ### R8. `by_cases hj : j = a` · goal list: one goal with `hj`, one with its negation -/
example {α : Type} (a j : α) (G : Prop) (h1 : j = a → G) (h2 : ¬j = a → G) : G := by
  by_cases hj : j = a
  · exact h1 hj
  · exact h2 hj

/-! ### R9. `simp [hj, hbc]` · closes a membership `↔` once it knows which branch the `if` takes -/
example {k : ℕ} {β : Type} [DecidableEq β] (a j : Fin k) (b c : β) (hbc : b ≠ c) (hj : ¬j = a) :
    j ∈ ({j | b = if j = a then b else c} : Finset (Fin k)) ↔ j ∈ ({a} : Finset (Fin k)) := by
  simp [hj, hbc]

/-! ### R10. `Fin.castSucc_ne_last` · context: an old index is not the new last one; `.symm` turns it round -/
example (k : ℕ) (s : Fin k) (G : Prop)
    (g : s.castSucc ≠ Fin.last k → Fin.last k ≠ s.castSucc → G) : G := by
  have h1 := Fin.castSucc_ne_last s
  have h2 := h1.symm
  exact g h1 h2

example {α : Type} (x y : α) (h : ¬x = y) (G : Prop) (g : y ≠ x → G) : G := by
  have h3 := Ne.symm h
  exact g h3

/-! ## Evaluating the count -/

/-! ### R11. `Finset.card_singleton`, `Finset.card_empty`, `Finset.card_compl` · goal: sizes of sets -/
example {α : Type} (a : α) (P : ℕ → Prop) (h : P 1) : P (({a} : Finset α).card) := by
  rw [Finset.card_singleton]
  exact h

example {α : Type} (P : ℕ → Prop) (h : P 0) : P ((∅ : Finset α).card) := by
  rw [Finset.card_empty]
  exact h

example {α : Type} [Fintype α] [DecidableEq α] (S : Finset α) (P : ℕ → Prop)
    (h : P (Fintype.card α - S.card)) : P (Sᶜ.card) := by
  rw [Finset.card_compl]
  exact h

/-! ### R12. `Fintype.card_fin` · goal: the size of the type `Fin k` is `k` -/
example (k : ℕ) (P : ℕ → Prop) (h : P k) : P (Fintype.card (Fin k)) := by
  rw [Fintype.card_fin]
  exact h

/-! ### R13. `one_smul`, `zero_smul`, `nsmul_eq_mul` · goal: "count • term" → arithmetic -/
example (c : ℝ≥0∞) (P : ℝ≥0∞ → Prop) (h : P c) : P (1 • c) := by
  rw [one_smul]
  exact h

example (c : ℝ≥0∞) (P : ℝ≥0∞ → Prop) (h : P 0) : P (0 • c) := by
  rw [zero_smul]
  exact h

example (k : ℕ) (c : ℝ≥0∞) (P : ℝ≥0∞ → Prop) (h : P (↑k * c)) : P (k • c) := by
  rw [nsmul_eq_mul]
  exact h

/-! ### R14. `split_ifs with h` · goal list: one goal per branch of an `if`, with the condition as `h` -/
example (q : Prop) [Decidable q] (x y z : ℝ≥0∞) (h1 : q → x = y) (h2 : ¬q → x = z) :
    x = if q then y else z := by
  split_ifs with h
  · exact h1 h
  · exact h2 h

/-! ### R15. `rfl` · closes an equation whose sides compute to the same thing, here `k + 3 - 1` -/
example (k : ℕ) (c : ℝ≥0∞) : ((k + 3 - 1 : ℕ) : ℝ≥0∞) * c = ((k + 2 : ℕ) : ℝ≥0∞) * c := by
  rfl

/-! ## The two-stage draw -/

/-! ### R16. The facts that cancellation in `ℝ≥0∞` needs · context gains `h0`, `ht` -/
example (k : ℕ) (G : Prop)
    (g : ((k + 3 : ℕ) : ℝ≥0∞) ≠ 0 → ((k + 3 : ℕ) : ℝ≥0∞) ≠ ⊤ → G) : G := by
  have h0 : ((k + 3 : ℕ) : ℝ≥0∞) ≠ 0 := by simp
  have ht : ((k + 3 : ℕ) : ℝ≥0∞) ≠ ⊤ := by finiteness
  exact g h0 ht

/-! ### R17. `PMF.bind_apply` · goal: a probability after `bind` → a sum over the first draw -/
example {α β : Type} (p : PMF α) (f : α → PMF β) (b : β) (P : ℝ≥0∞ → Prop)
    (h : P (∑' a, p a * f a b)) : P ((p.bind f) b) := by
  rw [PMF.bind_apply]
  exact h

/-! ### R18. `cases i using Fin.lastCases with` · goal list: `i` is the last index, or an old one
The arms are `?_` only to show both goals; in a proof, write tactics after each `=>`. -/
example (k : ℕ) (P : Fin (k + 1) → Prop) (h1 : P (Fin.last k)) (h2 : ∀ t : Fin k, P t.castSucc)
    (i : Fin (k + 1)) : P i := by
  cases i using Fin.lastCases with | last => ?_ | cast t => ?_
  · exact h1
  · exact h2 t

/-! ### R19. `simp only [hf]` with a proved `∀` statement · goal: rewrites under `∑` -/
example {α : Type} [Fintype α] (f g : α → ℝ≥0∞) (c : ℝ≥0∞) (hf : ∀ a, f a = g a) (P : ℝ≥0∞ → Prop)
    (h : P (∑ a, c * g a)) : P (∑ a, c * f a) := by
  simp only [hf]
  exact h

/-! ### R20. `Finset.card_univ` · goal: the size of the set of all elements → the size of the type -/
example {α : Type} [Fintype α] (P : ℕ → Prop) (h : P (Fintype.card α)) :
    P ((Finset.univ : Finset α).card) := by
  rw [Finset.card_univ]
  exact h

/-! ### R21. `simp only [mul_ite, mul_zero]` · goal: a factor goes inside the `if` -/
example (q : Prop) [Decidable q] (c x : ℝ≥0∞) (P : ℝ≥0∞ → Prop) (h : P (if q then c * x else 0)) :
    P (c * if q then x else 0) := by
  simp only [mul_ite, mul_zero]
  exact h

/-! ### R22. `Finset.sum_ite_eq'`, then `if_pos` · goal: a sum with one nonzero term → that term -/
example {α : Type} [Fintype α] [DecidableEq α] (a : α) (c : ℝ≥0∞) (P : ℝ≥0∞ → Prop) (h : P c) :
    P (∑ x, if x = a then c else 0) := by
  rw [Finset.sum_ite_eq']
  rw [if_pos (Finset.mem_univ a)]
  exact h

/-! ### R23. `rw [← mul_assoc]` · goal: brackets move to the first two factors -/
example (a b c : ℝ≥0∞) (P : ℝ≥0∞ → Prop) (h : P (a * b * c)) : P (a * (b * c)) := by
  rw [← mul_assoc]
  exact h

/-! ### R24. `ENNReal.mul_inv_cancel`, `ENNReal.inv_mul_cancel`, then `one_mul` · goal: cancel -/
example (a c : ℝ≥0∞) (h0 : a ≠ 0) (ht : a ≠ ⊤) (P : ℝ≥0∞ → Prop) (h : P c) : P (a * a⁻¹ * c) := by
  rw [ENNReal.mul_inv_cancel h0 ht]
  rw [one_mul]
  exact h

example (a c : ℝ≥0∞) (h0 : a ≠ 0) (ht : a ≠ ⊤) (P : ℝ≥0∞ → Prop) (h : P c) : P (a⁻¹ * a * c) := by
  rw [ENNReal.inv_mul_cancel h0 ht]
  rw [one_mul]
  exact h

/-! ## Induction on the number of steps -/

/-! ### R25. `induction n with` · goal list: the case `0`, and `n + 1` with `ih` for `n`
Arms `?_` as in R18, to show both goals. -/
example (P : ℕ → Prop) (h0 : P 0) (h1 : ∀ n, P n → P (n + 1)) (n : ℕ) : P n := by
  induction n with | zero => ?_ | succ n ih => ?_
  · exact h0
  · exact h1 n ih

/-! ### R26. `ext i` on distributions · context gains `i`; goal: equal probabilities at `i` -/
example {α : Type} (p q : PMF α) (h : ∀ i, p i = q i) : p = q := by
  ext i
  exact h i

/-! ### R27. `fin_cases i` when there is one index · context loses `i : Fin (0 + 1)`
`(fun i => i) ⟨0, ⋯⟩` is how Lean prints the index `0`. -/
example (P : Fin (0 + 1) → Prop) (h : P 0) (i : Fin (0 + 1)) : P i := by
  fin_cases i
  exact h

/-! ### R28. `simp [d]` · closes a goal that is a computation once `d` is unfolded -/
example : spin 0 true = 2⁻¹ := by
  simp [spin]

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. One lucky draw: R7–R9 for the set, then R1–R6 and R11–R13 -/
example (n : ℕ) : blink n true = ((n + 3 : ℕ) : ℝ≥0∞)⁻¹ := by
  have hc : (Finset.univ.filter fun j : Fin (n + 3) => true = if j = 1 then true else false) = {1} := by
    ext j
    by_cases hj : j = 1
    · simp [hj]
    · simp [hj]
  rw [blink, PMF.map_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply]
  rw [← Finset.sum_filter, Finset.sum_const]
  rw [hc, Finset.card_singleton, one_smul, Fintype.card_fin]

/-! ### W2. All the other draws: the set is a complement, and its size is a subtraction -/
example (n : ℕ) : blink n false = ((n + 2 : ℕ) : ℝ≥0∞) * ((n + 3 : ℕ) : ℝ≥0∞)⁻¹ := by
  have hc : (Finset.univ.filter fun j : Fin (n + 3) => false = if j = 1 then true else false)
      = {1}ᶜ := by
    ext j
    by_cases hj : j = 1
    · simp [hj]
    · simp [hj]
  rw [blink, PMF.map_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply]
  rw [← Finset.sum_filter, Finset.sum_const]
  rw [hc, Finset.card_compl, Finset.card_singleton, Fintype.card_fin, nsmul_eq_mul]
  rfl

/-! ### W3. A sum in which one term survives, and its factor cancels: R16, R21–R24 -/
example (k : ℕ) (a : Fin (k + 3)) (c : ℝ≥0∞) :
    (∑ x, ((k + 3 : ℕ) : ℝ≥0∞) * if x = a then ((k + 3 : ℕ) : ℝ≥0∞)⁻¹ * c else 0) = c := by
  have h0 : ((k + 3 : ℕ) : ℝ≥0∞) ≠ 0 := by simp
  have ht : ((k + 3 : ℕ) : ℝ≥0∞) ≠ ⊤ := by finiteness
  simp only [mul_ite, mul_zero]
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ a)]
  rw [← mul_assoc]
  rw [ENNReal.mul_inv_cancel h0 ht, one_mul]

/-! ### W4. A distribution that every step preserves: R25, then `ih` turns `spin n` into the uniform one -/
example (n : ℕ) : spin n = PMF.uniformOfFintype Bool := by
  induction n with
  | zero => rw [spin]
  | succ n ih =>
    rw [spin, ih]
    ext b
    rw [PMF.bind_apply, tsum_fintype]
    simp only [PMF.uniformOfFintype_apply]
    cases b <;> simp

end H171Guide
