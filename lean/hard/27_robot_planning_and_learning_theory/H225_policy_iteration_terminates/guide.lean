/- Guide for H225 (Policy iteration terminates with an optimal policy).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` (or `g`) in an entry is only there to finish the example; it shows what the state became.
Part W: worked combinations on objects that are NOT the exercise's (plain functions, weights, counters).
Assumed: Lean basics.
-/
import Mathlib

namespace H225Guide

/-! # Part R · Reference entries -/

/-! ## Milestone 1: the worst state -/

/-! ### R1. `intro i` on `f ≤ g` · context gains `i`; goal: the inequality at `i`
For functions, `f ≤ g` means `∀ i, f i ≤ g i` by definition. -/
example {ι : Type} (f g : ι → ℝ) (h : ∀ i, f i ≤ g i) : f ≤ g := by
  intro i
  exact h i

/-! ### R2. `have : Nonempty ι := ⟨i⟩` · context gains the instance; goal unchanged -/
example {ι : Type} (i : ι) (G : Prop) (g : Nonempty ι → G) : G := by
  have : Nonempty ι := ⟨i⟩
  exact g this

/-! ### R3. `Finite.exists_min` · context gains an index `m` where `f` is smallest -/
example {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → ℝ) (G : Prop)
    (g : ∀ m, (∀ i, f m ≤ f i) → G) : G := by
  obtain ⟨m, hm⟩ := Finite.exists_min f
  exact g m hm

/-! ### R4. `have h : T := e i` with `T` written out · context gains the unfolded statement
Lean accepts `e i` when its statement equals `T` after unfolding definitions. No `unfold` is needed. -/
def cube (f : ℕ → ℝ) : ℕ → ℝ := fun i => f i * f i * f i
example (f : ℕ → ℝ) (i : ℕ) (e : ∀ j, cube f j ≤ 8) (G : Prop) (g : f i * f i * f i ≤ 8 → G) : G := by
  have h : f i * f i * f i ≤ 8 := e i
  exact g h

/-! ### R5. `calc` with `?_` · goal: one relation → one goal per link of the chain
Links may mix `=`, `≤` and `<`. One `<` is enough to make the whole chain a `<`. -/
example (a b c d : ℝ) (h1 : a = b) (h2 : b < c) (h3 : c ≤ d) : a < d := by
  calc a = b := ?_
    _ < c := ?_
    _ ≤ d := ?_
  exacts [h1, h2, h3]

/-! ### R6. `Finset.sum_mul` · `(∑ i, w i) * c = ∑ i, w i * c`; right to left pulls `c` out -/
example {ι : Type} [Fintype ι] (w : ι → ℝ) (c : ℝ) (P : ℝ → Prop) (h : P ((∑ i, w i) * c)) :
    P (∑ i, w i * c) := by
  rw [← Finset.sum_mul]
  exact h

/-! ### R7. `Finset.sum_le_sum` · goal: an inequality of sums → one inequality per term -/
example {ι : Type} [Fintype ι] (f g : ι → ℝ) (h : ∀ i, f i ≤ g i) : ∑ i, f i ≤ ∑ i, g i := by
  refine Finset.sum_le_sum fun i _ => ?_
  exact h i

/-! ### R8. `mul_le_mul_of_nonneg_left` · goal: cancel a common nonnegative left factor -/
example (a b c : ℝ) (hc : 0 ≤ c) (h : a ≤ b) : c * a ≤ c * b := by
  refine mul_le_mul_of_nonneg_left ?_ hc
  exact h

/-! ### R9. `mul_sub`, `Finset.sum_sub_distrib` · goal: split a weighted sum of differences -/
example {ι : Type} [Fintype ι] (w f g : ι → ℝ) (P : ℝ → Prop)
    (h : P (∑ i, w i * f i - ∑ i, w i * g i)) : P (∑ i, w i * (f i - g i)) := by
  simp only [mul_sub]
  rw [Finset.sum_sub_distrib]
  exact h

/-! ### R10. `mul_le_mul_of_nonneg_left h hc` as a term · context gains: `h` multiplied by `c` -/
example (a b c : ℝ) (hc : 0 ≤ c) (h : a ≤ b) (G : Prop) (g : c * a ≤ c * b → G) : G := by
  have h' := mul_le_mul_of_nonneg_left h hc
  exact g h'

/-! ### R11. `linarith` · closes a linear inequality that follows from the context
It multiplies out first, then treats each product such as `c * p` as one unknown. -/
example (c p q r x y : ℝ) (h1 : x = r + c * p) (h2 : y ≤ r + c * q) : c * (p - q) ≤ x - y := by
  linarith

/-! ### R12. `nlinarith [h]` · closes an inequality that needs a product of two facts
It multiplies pairs of facts from the context, your list and the negated goal. Here `c < 1` is a field of the
structure value `D`, so it is not in the context, and `nlinarith` without the list fails. With the list it
multiplies `0 < 1 - D.c` by the negated goal `x < 0`. -/
structure Damper where
  c : ℝ
  c_lt_one : c < 1
example (D : Damper) (x : ℝ) (h : D.c * x ≤ x) : 0 ≤ x := by
  nlinarith [D.c_lt_one]

/-! ## Milestone 2: using a theorem with two `∀` hypotheses -/

/-! ### R13. `refine thm (fun i => ?_) (fun i => ?_)` · goal → one goal per hypothesis, each at one `i` -/
example {ι : Type} (f g : ι → ℝ) (G : Prop) (thm : (∀ i, f i ≤ 0) → (∀ i, 0 ≤ g i) → G)
    (h1 : ∀ i, f i ≤ 0) (h2 : ∀ i, 0 ≤ g i) : G := by
  refine thm (fun i => ?_) (fun i => ?_)
  · exact h1 i
  · exact h2 i

/-! ### R14. `congrFun e i` · context gains: the equation `f = g` at the index `i` -/
example {ι : Type} (f g : ι → ℝ) (e : f = g) (i : ι) (G : Prop) (k : f i = g i → G) : G := by
  have h := congrFun e i
  exact k h

/-! ### R15. `e.symm.trans_le h` · context gains `b ≤ c`, from `e : a = b` and `h : a ≤ c` -/
example (a b c : ℝ) (e : a = b) (h : a ≤ c) (G : Prop) (g : b ≤ c → G) : G := by
  have h' := e.symm.trans_le h
  exact g h'

/-! ### R16. `e.le`, `e.ge` · context gains `a ≤ b`, then `b ≤ a`, from `e : a = b` -/
example (a b : ℝ) (e : a = b) (G : Prop) (g : a ≤ b → b ≤ a → G) : G := by
  have h1 := e.le
  have h2 := e.ge
  exact g h1 h2

/-! ## Milestone 3: a strict gain -/

/-! ### R17. `Function.ne_iff` · context gains an index where two different functions differ -/
example {ι α : Type} (f g : ι → α) (hne : f ≠ g) (G : Prop) (k : ∀ i, f i ≠ g i → G) : G := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  exact k i hi

/-! ### R18. `by_contra h`, then `not_lt.mp h` · context gains the negated goal; goal: `False` -/
example (a b : ℝ) (k : b ≤ a → False) : a < b := by
  by_contra h
  have h' := not_lt.mp h
  exact k h'

/-! ### R19. `unfold f` · goal: the name `f` → its body, everywhere in the goal -/
def twice (x : ℝ) : ℝ := x + x
example (a b : ℝ) (h : a + a ≤ b + b) : twice a ≤ twice b := by
  unfold twice
  exact h

/-! ### R20. `gcongr with i _` · goal: two sides of the same shape → one goal per part that differs
It also asks for `0 ≤ w i` when it cannot prove that itself. It takes `0 ≤ c` from the context. -/
example {ι : Type} [Fintype ι] (r c : ℝ) (hc : 0 ≤ c) (w f g : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (h : ∀ i, f i ≤ g i) : r + c * ∑ i, w i * f i ≤ r + c * ∑ i, w i * g i := by
  gcongr with i _
  · exact hw i
  · exact h i

/-! ### R21. `Pi.lt_def` · goal: `f < g` for functions → one strict index (`hle : f ≤ g` is given) -/
example {ι : Type} (f g : ι → ℝ) (hle : f ≤ g) (i : ι) (h : f i < g i) : f < g := by
  refine Pi.lt_def.mpr ⟨hle, i, ?_⟩
  exact h

/-! ## Milestone 4: iterates indexed by `Fin (n + 1)` -/

/-! ### R22. `Fin.strictMono_iff_lt_succ` · goal: `StrictMono` → compare neighbours -/
example {n : ℕ} (u : ℕ → ℝ) (h : ∀ i : Fin n, u i.castSucc < u i.succ) :
    StrictMono fun i : Fin (n + 1) => u i := by
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  exact h i

/-! ### R23. `Fin.val_castSucc`, `Fin.val_succ` · goal: the two neighbours as numbers -/
example {n : ℕ} (i : Fin n) (P : ℕ → ℕ → Prop) (h : P i (i + 1)) : P i.castSucc i.succ := by
  simp only [Fin.val_castSucc, Fin.val_succ]
  exact h

/-! ### R24. `Function.iterate_succ_apply'` · goal: `f^[n + 1] x` → `f (f^[n] x)`
Without the prime, `Function.iterate_succ_apply` gives `f^[n] (f x)`: the extra step goes first. -/
example {α : Type} (f : α → α) (n : ℕ) (x : α) (P : α → Prop) (h : P (f (f^[n] x))) :
    P (f^[n + 1] x) := by
  rw [Function.iterate_succ_apply']
  exact h

/-! ### R25. `hm.injective` · context gains: a strictly increasing function is injective -/
example {n : ℕ} (u : Fin n → ℝ) (hm : StrictMono u) (G : Prop) (g : Function.Injective u → G) : G := by
  have h := hm.injective
  exact g h

/-! ### R26. `Function.Injective.of_comp` · goal: `u` is injective → `v ∘ u` is injective -/
example {α β γ : Type} (u : α → β) (v : β → γ) (h : Function.Injective (v ∘ u)) :
    Function.Injective u := by
  refine Function.Injective.of_comp (f := v) ?_
  exact h

/-! ## Milestone 5: a stable policy -/

/-! ### R27. `rw [e] at h` · context: `h` is rewritten; goal unchanged -/
example {α : Type} (a b : α) (e : a = b) (P : α → Prop) (h : P a) (G : Prop) (g : P b → G) : G := by
  rw [e] at h
  exact g h

/-! ### R28. `h.trans_eq e` · context gains `a ≤ c`, from `h : a ≤ b` and `e : b = c` -/
example (a b c : ℝ) (h : a ≤ b) (e : b = c) (G : Prop) (g : a ≤ c → G) : G := by
  have h' := h.trans_eq e
  exact g h'

/-! ### R29. `funext i`, `apply le_antisymm` · goal: `f = g` → one index → two inequalities -/
example {ι : Type} (f g : ι → ℝ) (h1 : ∀ i, f i ≤ g i) (h2 : ∀ i, g i ≤ f i) : f = g := by
  funext i
  apply le_antisymm
  · exact h1 i
  · exact h2 i

/-! ### R30. `Finset.sup'_le` · goal: maximum `≤ b` → every value `≤ b` -/
example {α : Type} [Fintype α] [Nonempty α] (f : α → ℝ) (b : ℝ) (h : ∀ a, f a ≤ b) :
    Finset.univ.sup' Finset.univ_nonempty f ≤ b := by
  refine Finset.sup'_le _ _ fun a _ => ?_
  exact h a

/-! ### R31. `Finset.le_sup'` · context gains: one value of `f` is at most the maximum of `f` -/
example {α : Type} [Fintype α] [Nonempty α] (f : α → ℝ) (a : α) (G : Prop)
    (g : f a ≤ Finset.univ.sup' Finset.univ_nonempty f → G) : G := by
  have h := Finset.le_sup' f (Finset.mem_univ a)
  exact g h

/-! ## Main theorem: pigeonhole -/

/-! ### R32. `push Not at h` · context: `¬` moves inside `∃` · goal unchanged -/
example {α : Type} (f : ℕ → α) (x : α) (n : ℕ) (h : ¬∃ k ≤ n, f k = x) (G : Prop)
    (g : (∀ k ≤ n, f k ≠ x) → G) : G := by
  push Not at h
  exact g h

/-! ### R33. `Fintype.card_le_of_injective` · context gains: an injective function needs enough room -/
example {α β : Type} [Fintype α] [Fintype β] (u : α → β) (hu : Function.Injective u) (G : Prop)
    (g : Fintype.card α ≤ Fintype.card β → G) : G := by
  have h := Fintype.card_le_of_injective u hu
  exact g h

/-! ### R34. `Fintype.card_fin` · goal: `Fin n` has `n` elements -/
example (n : ℕ) (P : ℕ → Prop) (h : P n) : P (Fintype.card (Fin n)) := by
  rw [Fintype.card_fin]
  exact h

/-! ### R35. `omega` · closes a goal of linear arithmetic over `ℕ` or `ℤ`, also `False` from the context
Anything it does not know, such as `Fintype.card α`, counts as one unknown number. -/
example {α : Type} [Fintype α] (h : Fintype.card α + 1 ≤ Fintype.card α) : False := by
  omega

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. Looking at the smallest value: R2, R3, R10, R11, R12
Every value of `f` is at least `c` times some value of `f`. Then no value is negative.
Here `hc1 : c < 1` is in the context, so `nlinarith` needs no list. -/
example {ι : Type} [Fintype ι] (f : ι → ℝ) (c : ℝ) (hc : 0 ≤ c) (hc1 : c < 1)
    (hf : ∀ i, ∃ j, c * f j ≤ f i) (i : ι) : 0 ≤ f i := by
  have : Nonempty ι := ⟨i⟩
  obtain ⟨m, hm⟩ := Finite.exists_min f
  obtain ⟨j, hj⟩ := hf m
  have h := mul_le_mul_of_nonneg_left (hm j) hc
  have h0 : 0 ≤ f m := by nlinarith
  linarith [hm i]

/-! ### W2. A lower bound for a weighted sum: R6, R7, R8 (the weights here have no fixed total) -/
example {ι : Type} [Fintype ι] (w x : ι → ℝ) (b : ℝ) (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, b ≤ x i) :
    (∑ i, w i) * b ≤ ∑ i, w i * x i := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  refine mul_le_mul_of_nonneg_left ?_ (hw i)
  exact hx i

/-! ### W3. The step `x ↦ 2 * x + 1` from 0 never repeats a number: R22, R23, R24, R25
Here the numbers themselves increase, so R26 is not needed. -/
example (n : ℕ) : Function.Injective fun i : Fin (n + 1) => (fun x : ℕ => 2 * x + 1)^[i] 0 := by
  have hm : StrictMono fun i : Fin (n + 1) => (fun x : ℕ => 2 * x + 1)^[i] 0 := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    simp only [Fin.val_castSucc, Fin.val_succ]
    rw [Function.iterate_succ_apply']
    omega
  exact hm.injective

/-! ### W4. Pigeonhole: three switches with two positions each, so two agree: R33, R34, R35 -/
example (u : Fin 3 → Bool) : ¬Function.Injective u := by
  intro hu
  have h := Fintype.card_le_of_injective u hu
  rw [Fintype.card_fin, Fintype.card_bool] at h
  omega

end H225Guide
