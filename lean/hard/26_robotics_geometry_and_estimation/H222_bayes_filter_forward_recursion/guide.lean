/- Guide for H222 (The recursive Bayes filter computes the exact trajectory posterior).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. In entries
that change or add a hypothesis, `G` is the whole goal and `g` only finishes the example. A hypothesis `h`
is there for the same reason: it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (a sum of squares, items with labels,
lists that grow at the front, scaled shares, weights with mixed signs).
Assumed: Lean basics.
-/
import Mathlib

namespace H222Guide

/-! # Part R · Reference entries -/

/-! ## Sums over functions -/

/-! ### R1. `Finset.sum_filter` · goal: a sum with a condition → a sum of `if … then … else 0` -/
example {ι : Type} [Fintype ι] (p : ι → Prop) [DecidablePred p] (f : ι → ℝ) (P : ℝ → Prop)
    (h : P (∑ i, if p i then f i else 0)) : P (∑ i with p i, f i) := by
  rw [Finset.sum_filter]
  exact h

/-! ### R2. `rw [← e.sum_comp]` · goal: sum over `β` → sum over `α`, along an equivalence `e : α ≃ β`
`Equiv.sum_comp (e : ι ≃ κ) (g : κ → M) : ∑ i, g (e i) = ∑ i, g i`, used right to left. -/
example {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β) (f : β → ℝ) (P : ℝ → Prop)
    (h : P (∑ a, f (e a))) : P (∑ b, f b) := by
  rw [← e.sum_comp]
  exact h

/-! ### R3. `Equiv.funUnique (Fin 1) (Fin n)` · a function on `Fin 1` is the same as one value
Its inverse `.symm` turns the value `i` into the function that is `i` everywhere; `simp` evaluates it. -/
example {n : ℕ} (i : Fin n) (P : Fin n → Prop) (h : P i) :
    P ((Equiv.funUnique (Fin 1) (Fin n)).symm i 0) := by
  simp
  exact h

/-! ## Longer functions: `Fin.snoc` -/

/-! ### R4. `rw [← Fin.castSucc_zero]` · goal: the index `0` → `Fin.castSucc 0` -/
example {m : ℕ} (P : Fin (m + 2) → Prop) (h : P (Fin.castSucc 0)) : P 0 := by
  rw [← Fin.castSucc_zero]
  exact h

/-! ### R5. `Fin.snoc_castSucc`, `Fin.snoc_last` · goal: entries of `Fin.snoc x a` (`x`, then `a` at the end) -/
example {m : ℕ} {α : Type} (x : Fin m → α) (a : α) (k : Fin m) (P : α → α → Prop) (h : P (x k) a) :
    P ((Fin.snoc x a : Fin (m + 1) → α) k.castSucc)
      ((Fin.snoc x a : Fin (m + 1) → α) (Fin.last m)) := by
  simp only [Fin.snoc_castSucc]
  simp only [Fin.snoc_last]
  exact h

/-! ### R6. `simp only [D]` · goal: a defined name → its body, with the arguments put in -/
def D (f : ℕ → ℝ) (m : ℕ) : ℝ := f 0 + f m
example (f : ℕ → ℝ) (m : ℕ) (P : ℝ → Prop) (h : P (f 0 + f m)) : P (D f m) := by
  simp only [D]
  exact h

/-! ### R7. `Fin.prod_univ_castSucc` · goal: product over `Fin (m + 1)` → first `m` factors, times the last -/
example {m : ℕ} (f : Fin (m + 1) → ℝ) (P : ℝ → Prop)
    (h : P ((∏ i : Fin m, f i.castSucc) * f (Fin.last m))) : P (∏ i, f i) := by
  rw [Fin.prod_univ_castSucc]
  exact h

/-! ### R8. `Fin.succ_castSucc`, `Fin.succ_last` · goal: `succ` goes inside, `castSucc`/`last` comes outside -/
example {m : ℕ} (k : Fin m) (P : Fin (m + 2) → Fin (m + 2) → Prop)
    (h : P k.succ.castSucc (Fin.last (m + 1))) : P k.castSucc.succ (Fin.last m).succ := by
  simp only [Fin.succ_castSucc]
  simp only [Fin.succ_last]
  exact h

/-! ### R9. `Fin.val_castSucc`, `Fin.val_last` · goal: the natural number behind an index -/
example {m : ℕ} (k : Fin m) (P : ℕ → ℕ → Prop) (h : P (k : ℕ) m) :
    P (k.castSucc : ℕ) (Fin.last m : ℕ) := by
  simp only [Fin.val_castSucc]
  simp only [Fin.val_last]
  exact h

/-! ### R10. `ring` · closes an identity of commutative rings; a `∑` or `∏` is an unknown to it -/
example {m : ℕ} (a b c : ℝ) (f : Fin m → ℝ) :
    a * ((∏ i, f i) * (b * c)) = a * (∏ i, f i) * (c * b) := by
  ring

/-! ### R11. `Fin.snocEquiv` · pairs (last value, prefix) ≃ functions; by definition it is `Fin.snoc` -/
example {m n : ℕ} (a : Fin n) (x : Fin m → Fin n) :
    (Fin.snocEquiv fun _ => Fin n) (a, x) = Fin.snoc x a := by
  rfl

/-! ### R12. `Fintype.sum_prod_type` · goal: a sum over pairs → a double sum, first component outside -/
example {α β : Type} [Fintype α] [Fintype β] (f : α × β → ℝ) (P : ℝ → Prop)
    (h : P (∑ a, ∑ b, f (a, b))) : P (∑ p, f p) := by
  rw [Fintype.sum_prod_type]
  exact h

/-! ## The induction and the double sums -/

/-! ### R13. `induction t generalizing j` · goal → a goal for 0, and one for `t + 1` with `ih : ∀ j, …`
In a real proof write `induction t generalizing j with`, then `| zero => …` and `| succ t ih => …`. -/
example {n : ℕ} (Q : ℕ → Fin n → Prop) (h0 : ∀ j, Q 0 j) (hs : ∀ t, (∀ i, Q t i) → ∀ j, Q (t + 1) j)
    (t : ℕ) (j : Fin n) : Q t j := by
  induction t generalizing j
  · exact h0 j
  · rename_i t ih
    exact hs t ih j

/-! ### R14. `Finset.sum_comm` · goal: the two sums of a double sum change places -/
example {m n : ℕ} (K : Fin m → Fin n → ℝ) (P : ℝ → Prop) (h : P (∑ i, ∑ j, K i j)) :
    P (∑ j, ∑ i, K i j) := by
  rw [Finset.sum_comm]
  exact h

/-! ### R15. `Finset.sum_ite_eq'`, `Finset.sum_ite_eq` · goal: only one term of the sum is not 0
With `'` the test is `i = a`, without it `a = i`. Both leave the test `a ∈ Finset.univ`, which is true. -/
example {n : ℕ} (f : Fin n → ℝ) (a : Fin n) (P : ℝ → Prop) (h : P (f a)) :
    P (∑ i, if i = a then f i else 0) := by
  simp only [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true]
  exact h
example {n : ℕ} (f : Fin n → ℝ) (a : Fin n) (P : ℝ → Prop) (h : P (f a)) :
    P (∑ i, if a = i then f i else 0) := by
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  exact h

/-! ### R16. `simp only [h]` with `h : ∀ i, f i = u i` · goal: rewrites every `f _`, also under `∑` -/
example {n : ℕ} (f u : Fin n → ℝ) (j : Fin n) (h : ∀ i, f i = u i) (P : ℝ → Prop)
    (g : P (u j / ∑ i, u i)) : P (f j / ∑ i, f i) := by
  simp only [h]
  exact g

/-! ### R17. `simp only [Finset.sum_mul, ite_mul, zero_mul]` · goal: a factor behind the sum goes into the `if` -/
example {ι : Type} [Fintype ι] (p : ι → Prop) [DecidablePred p] (f : ι → ℝ) (c : ℝ) (P : ℝ → Prop)
    (h : P (∑ i, if p i then f i * c else 0)) : P ((∑ i, if p i then f i else 0) * c) := by
  simp only [Finset.sum_mul]
  simp only [ite_mul, zero_mul]
  exact h

/-! ### R18. `Finset.mul_sum` · goal: a factor in front of the sum goes into it -/
example {ι : Type} [Fintype ι] (c : ℝ) (f : ι → ℝ) (P : ℝ → Prop) (h : P (∑ i, c * f i)) :
    P (c * ∑ i, f i) := by
  rw [Finset.mul_sum]
  exact h

/-! ### R19. `apply Finset.sum_congr rfl` · goal: two sums are equal → their terms are equal -/
example {ι : Type} [Fintype ι] (f k : ι → ℝ) (h : ∀ i, f i = k i) : ∑ i, f i = ∑ i, k i := by
  apply Finset.sum_congr rfl
  intro i _
  exact h i

/-! ## Signs -/

/-! ### R20. `mul_nonneg` · closes `0 ≤ x * y`; with `exact` also `0 ≤ d` if `d` is such a product by definition -/
example (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x * y := by
  exact mul_nonneg hx hy

/-! ### R21. `Finset.sum_nonneg` · closes `0 ≤ ∑ i, f i`. The `_` is the proof of `i ∈ univ` -/
example {n : ℕ} (f : Fin n → ℝ) (hf : ∀ i, 0 ≤ f i) : 0 ≤ ∑ i, f i := by
  exact Finset.sum_nonneg fun i _ => hf i

/-! ### R22. `by_contra hn` · context gains the negation of the goal; goal → `False` -/
example (s : ℝ) (h : ¬ 0 < s → False) : 0 < s := by
  by_contra hn
  exact h hn

/-! ### R23. `le_antisymm (not_lt.1 hn) hs` · closes `s = 0` from "not positive" and `0 ≤ s` -/
example (s : ℝ) (hn : ¬ 0 < s) (hs : 0 ≤ s) : s = 0 := by
  exact le_antisymm (not_lt.1 hn) hs

/-! ### R24. `Finset.sum_eq_zero_iff_of_nonneg` · context: a sum of numbers `≥ 0` is 0 → every term is 0 -/
example {n : ℕ} (f : Fin n → ℝ) (hf : ∀ i, 0 ≤ f i) (G : Prop)
    (g : (∀ i ∈ Finset.univ, f i = 0) → G) (hz : ∑ i, f i = 0) : G := by
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => hf i] at hz
  exact g hz

/-! ### R25. `simp [hz] at h` · closes the goal when `h` simplifies to `False` (here `0 < 0`) -/
example {n : ℕ} (f c : Fin n → ℝ) (hz : ∀ i ∈ Finset.univ, f i = 0) (h : 0 < ∑ i, f i * c i) :
    False := by
  simp [hz] at h

/-! ## Normalizing -/

/-! ### R26. `simp only [div_mul_eq_mul_div]` · goal: `a / s * c` → `a * c / s`, also under `∑` -/
example {n : ℕ} (f c : Fin n → ℝ) (s : ℝ) (P : ℝ → Prop) (h : P (∑ i, f i * c i / s)) :
    P (∑ i, f i / s * c i) := by
  simp only [div_mul_eq_mul_div]
  exact h

/-! ### R27. `rw [← Finset.sum_div]` · goal: a sum of fractions over `s` → one fraction -/
example {n : ℕ} (f : Fin n → ℝ) (s : ℝ) (P : ℝ → Prop) (h : P ((∑ i, f i) / s)) :
    P (∑ i, f i / s) := by
  rw [← Finset.sum_div]
  exact h

/-! ### R28. `mul_div_assoc` · goal: `a * b / c` → `a * (b / c)` -/
example (a b c : ℝ) (P : ℝ → Prop) (h : P (a * (b / c))) : P (a * b / c) := by
  rw [mul_div_assoc]
  exact h

/-! ### R29. `div_div_div_cancel_right₀` · goal: `(a / s) / (b / s)` → `a / b`, for `s ≠ 0`
For `hs : 0 < s`, `hs.ne'` is the proof of `s ≠ 0`. -/
example (a b s : ℝ) (hs : 0 < s) (P : ℝ → Prop) (h : P (a / b)) : P ((a / s) / (b / s)) := by
  rw [div_div_div_cancel_right₀ hs.ne']
  exact h

/-! ## Putting the two theorems together -/

/-! ### R30. `Finset.sum_fiberwise` · goal: group by the value of `k`, sum each group, add up → one sum -/
example {ι : Type} [Fintype ι] {n : ℕ} (k : ι → Fin n) (f : ι → ℝ) (P : ℝ → Prop)
    (h : P (∑ i, f i)) : P (∑ j, ∑ i with k i = j, f i) := by
  rw [Finset.sum_fiberwise]
  exact h

/-! ### R31. `rw [← hS] at hZ` · context: rewrites a hypothesis, here right to left -/
example (a b : ℝ) (hS : a = b) (G : Prop) (g : 0 < a → G) (hZ : 0 < b) : G := by
  rw [← hS] at hZ
  exact g hZ

/-! ### R32. `rw [thm c hc j]` · goal: rewrite with a proved theorem; its hypothesis is given on the spot -/
example (f u : ℝ → ℕ → ℝ) (thm : ∀ c, 0 < c → ∀ j, f c j = u c j) (c : ℝ) (hc : 0 < c) (j : ℕ)
    (P : ℝ → Prop) (h : P (u c j)) : P (f c j) := by
  rw [thm c hc j]
  exact h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. Append a number to a vector: one more square. R7 for sums (`Fin.sum_univ_castSucc`), R5 -/
example {m : ℕ} (x : Fin m → ℝ) (a : ℝ) :
    ∑ i, (Fin.snoc x a : Fin (m + 1) → ℝ) i ^ 2 = ∑ i, x i ^ 2 + a ^ 2 := by
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

/-! ### W2. Items `x` with a label `g x`, and a price `c` per label. Adding up label by label is the same as
adding up item by item: R1, R17, R14, R15 -/
example {ι : Type} [Fintype ι] {n : ℕ} (g : ι → Fin n) (w : ι → ℝ) (c : Fin n → ℝ) :
    ∑ i, (∑ x with g x = i, w x) * c i = ∑ x, w x * c (g x) := by
  simp only [Finset.sum_filter, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-! ### W3. The mirror image of milestone 3: split off the FIRST entry, with `Fin.cons`. R2, R12, R11 -/
example {m n : ℕ} (f : (Fin (m + 1) → Fin n) → ℝ) :
    ∑ y, f y = ∑ j, ∑ x : Fin m → Fin n, f (Fin.cons j x) := by
  rw [← (Fin.consEquiv fun _ => Fin n).sum_comp]
  rw [Fintype.sum_prod_type]
  rfl

/-! ### W4. Shares do not change when all weights are divided by the same `s`: R27, R29 -/
example {n : ℕ} (f : Fin n → ℝ) (s : ℝ) (hs : 0 < s) (j : Fin n) :
    (f j / s) / ∑ i, f i / s = f j / ∑ i, f i := by
  rw [← Finset.sum_div]
  rw [div_div_div_cancel_right₀ hs.ne']

/-! ### W5. Why the weights must be `≥ 0`: with mixed signs the total can be 0 although the weights are not.
Lean sets `a / 0 = 0`, so normalizing turns the weight 1 into 0, and the information is gone. -/
example : (![1, -1] : Fin 2 → ℝ) 0 / ∑ i, (![1, -1] : Fin 2 → ℝ) i = 0 := by
  rw [Fin.sum_univ_two]
  simp

end H222Guide
