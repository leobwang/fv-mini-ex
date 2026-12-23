/- Guide for H223 (Simulated rollouts: Monte-Carlo evaluation is unbiased for the truncated value).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. In entries
that change or add a hypothesis, `G` is the whole goal and `g` only finishes the example. A hypothesis `h`
is there for the same reason: it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (functions that grow at the end, a recursive
product, weights with no fixed total, a map on any metric space).
Assumed: Lean basics.
-/
import Mathlib

namespace H223Guide

/-! # Part R · Reference entries -/

/-! ## Sums over functions `Fin (n + 1) → α` -/

/-! ### R1. `rw [← Fintype.sum_prod_type']` · goal: a double sum → one sum over pairs
`Fintype.sum_prod_type' f : ∑ x, f x.1 x.2 = ∑ x, ∑ y, f x y`, used right to left. -/
example {α β : Type} [Fintype α] [Fintype β] (f : α → β → ℝ) (P : ℝ → Prop)
    (h : P (∑ x : α × β, f x.1 x.2)) : P (∑ a, ∑ b, f a b) := by
  rw [← Fintype.sum_prod_type']
  exact h

/-! ### R2. `symm` · goal: `a = b` → `b = a` -/
example {α : Type} (a b : α) (h : b = a) : a = b := by
  symm
  exact h

/-! ### R3. `Fintype.sum_equiv` · goal: two sums over different types → one equation per term
`e : α ≃ β` is an equivalence: a function with an inverse. -/
example {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β) (f : α → ℝ) (g : β → ℝ)
    (h : ∀ a, f a = g (e a)) : ∑ a, f a = ∑ b, g b := by
  refine Fintype.sum_equiv e _ _ fun a => ?_
  exact h a

/-! ### R4. `Fin.consEquiv` · pairs (first value, rest) ≃ functions; by definition it is `Fin.cons` -/
example {n : ℕ} {α : Type} (a : α) (y : Fin n → α) :
    (Fin.consEquiv fun _ => α) (a, y) = Fin.cons a y := by
  rfl

/-! ## Induction and recursive definitions -/

/-! ### R5. `induction n generalizing a` · goal → a goal for 0, and one for `n + 1` with `ih : ∀ a, …`
In a real proof write `induction n generalizing a with`, then `| zero => …` and `| succ n ih => …`. -/
example {α : Type} (Q : ℕ → α → Prop) (h0 : ∀ a, Q 0 a) (hs : ∀ n, (∀ b, Q n b) → ∀ a, Q (n + 1) a)
    (n : ℕ) (a : α) : Q n a := by
  induction n generalizing a
  · exact h0 a
  rename_i n ih
  exact hs n ih a

/-! ### R6. `refine mul_nonneg ?_ ?_` · goal: `0 ≤ a * b` → two goals -/
example (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  refine mul_nonneg ?_ ?_
  exacts [ha, hb]

/-! ### R7. `simp` on a sum over `Fin 0 → α` · goal: the sum has one term, for the empty function -/
example {α : Type} [Fintype α] (c : ℝ) (P : ℝ → Prop) (h : P c) : P (∑ _x : Fin 0 → α, c) := by
  simp
  exact h

/-! ### R8. `simp only [D]` · goal: one step of a recursive definition, at `0` or at `n + 1` -/
def D (c : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => c n * D c n
example (c : ℕ → ℝ) (n : ℕ) (P : ℝ → Prop) (h : P (c n * D c n)) : P (D c (n + 1)) := by
  simp only [D]
  exact h

/-! ### R9. `Fin.cons_zero`, `Fin.tail_cons` · goal: the first entry and the rest of `Fin.cons a y` -/
example {n : ℕ} {α : Type} (a : α) (y : Fin n → α) (P : α → (Fin n → α) → Prop) (h : P a y) :
    P ((Fin.cons a y : Fin (n + 1) → α) 0) (Fin.tail (Fin.cons a y : Fin (n + 1) → α)) := by
  simp only [Fin.cons_zero]
  simp only [Fin.tail_cons]
  exact h

/-! ## Algebra with sums -/

/-! ### R10. `Finset.mul_sum` · `c * ∑ i, f i = ∑ i, c * f i`; right to left pulls `c` out to the left -/
example {ι : Type} [Fintype ι] (f : ι → ℝ) (c : ℝ) (P : ℝ → Prop) (h : P (c * ∑ i, f i)) :
    P (∑ i, c * f i) := by
  rw [← Finset.mul_sum]
  exact h
example {ι : Type} [Fintype ι] (f : ι → ℝ) (c : ℝ) (P : ℝ → Prop) (h : P (∑ i, c * f i)) :
    P (c * ∑ i, f i) := by
  rw [Finset.mul_sum]
  exact h

/-! ### R11. `calc` with `?_` · goal: one equation or inequality → one goal per link of the chain -/
example (a b c : ℝ) (h1 : a = b) (h2 : b ≤ c) : a ≤ c := by
  calc a = b := ?_
    _ ≤ c := ?_
  exacts [h1, h2]

/-! ### R12. `Finset.sum_congr rfl` · goal: an equation of two sums → one equation per term -/
example {ι : Type} [Fintype ι] (f g : ι → ℝ) (h : ∀ i, f i = g i) : ∑ i, f i = ∑ i, g i := by
  refine Finset.sum_congr rfl fun i _ => ?_
  exact h i

/-! ### R13. `ring` · closes an identity of commutative rings; a `∑` counts as an unknown -/
example {ι : Type} [Fintype ι] (f : ι → ℝ) (a b : ℝ) :
    a * b * ∑ i, f i = b * (a * ∑ i, f i) := by
  ring

/-! ### R14. `Finset.sum_add_distrib` · goal: a sum of sums → two sums -/
example {ι : Type} [Fintype ι] (f g : ι → ℝ) (P : ℝ → Prop) (h : P (∑ i, f i + ∑ i, g i)) :
    P (∑ i, (f i + g i)) := by
  rw [Finset.sum_add_distrib]
  exact h

/-! ### R15. `rw [h.2]` · goal: rewrite with the second half of a proved `∧` -/
example (Q : Prop) (a b : ℝ) (h : Q ∧ a = b) (P : ℝ → Prop) (hb : P b) : P a := by
  rw [h.2]
  exact hb

/-! ### R16. `simp only [h]` with `h : ∀ i, …` · goal: rewrite every term under a `∑` -/
example {ι : Type} [Fintype ι] (f g : ι → ℝ) (h : ∀ i, f i = g i) (P : ℝ → Prop)
    (hg : P (∑ i, g i)) : P (∑ i, f i) := by
  simp only [h]
  exact hg

/-! ### R17. `Finset.sum_mul` · `(∑ i, w i) * c = ∑ i, w i * c`; right to left pulls `c` out to the right -/
example {ι : Type} [Fintype ι] (w : ι → ℝ) (c : ℝ) (P : ℝ → Prop) (h : P ((∑ i, w i) * c)) :
    P (∑ i, w i * c) := by
  rw [← Finset.sum_mul]
  exact h

/-! ## Functions and iteration -/

/-! ### R18. `funext i` · goal: equal functions → equal values at `i` -/
example {ι : Type} (f g : ι → ℝ) (h : ∀ i, f i = g i) : f = g := by
  funext i
  exact h i

/-! ### R19. `Function.iterate_succ_apply'` · goal: `f^[n + 1] x` → `f (f^[n] x)`: the last step comes outside
Without the prime you get `f^[n] (f x)`: the first step goes inside. -/
example {α : Type} (f : α → α) (n : ℕ) (x : α) (P : α → Prop) (h : P (f (f^[n] x))) :
    P (f^[n + 1] x) := by
  rw [Function.iterate_succ_apply']
  exact h
example {α : Type} (f : α → α) (n : ℕ) (x : α) (P : α → Prop) (h : P (f^[n] (f x))) :
    P (f^[n + 1] x) := by
  rw [Function.iterate_succ_apply]
  exact h

/-! ## Lipschitz maps and the sup norm on `ι → ℝ` -/

/-! ### R20. `LipschitzWith.of_dist_le_mul` · goal: `LipschitzWith` → one distance inequality -/
example {α : Type} [MetricSpace α] (K : NNReal) (f : α → α)
    (h : ∀ x y, dist (f x) (f y) ≤ K * dist x y) : LipschitzWith K f := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  exact h x y

/-! ### R21. `dist_eq_norm` · goal: `dist f g` → `‖f - g‖` -/
example {ι : Type} [Fintype ι] (f g : ι → ℝ) (P : ℝ → Prop) (h : P ‖f - g‖) : P (dist f g) := by
  rw [dist_eq_norm]
  exact h

/-! ### R22. `change` · goal or hypothesis: the same statement, without the packaged number
`pack c hc` is the number `c` together with the proof `0 ≤ c`. By definition its cast to `ℝ` is `c`, and the
cast of its power is `c ^ n`. -/
def pack (c : ℝ) (hc : 0 ≤ c) : NNReal := ⟨c, hc⟩
example (c x y : ℝ) (hc : 0 ≤ c) (h : y ≤ c * x) : y ≤ pack c hc * x := by
  change _ ≤ c * _
  exact h
example (c x y : ℝ) (hc : 0 ≤ c) (n : ℕ) (G : Prop) (g : y ≤ c ^ n * x → G)
    (h : y ≤ ↑(pack c hc ^ n) * x) : G := by
  change _ ≤ c ^ n * _ at h
  exact g h

/-! ### R23. `pi_norm_le_iff_of_nonneg`, then `intro i` · goal: a bound on `‖f‖` → a bound per coordinate -/
example {ι : Type} [Fintype ι] (f : ι → ℝ) (c : ℝ) (hc : 0 ≤ c) (h : ∀ i, ‖f i‖ ≤ c) : ‖f‖ ≤ c := by
  rw [pi_norm_le_iff_of_nonneg hc]
  intro i
  exact h i

/-! ### R24. `Pi.sub_apply` · goal: a coordinate of `f - g` → the difference of the coordinates -/
example {ι : Type} (f g : ι → ℝ) (i : ι) (P : ℝ → Prop) (h : P (f i - g i)) : P ((f - g) i) := by
  rw [Pi.sub_apply]
  exact h

/-! ### R25. `mul_sub`, `Finset.sum_sub_distrib` · goal: split a weighted sum of differences -/
example {ι : Type} [Fintype ι] (w f g : ι → ℝ) (P : ℝ → Prop)
    (h : P (∑ i, w i * f i - ∑ i, w i * g i)) : P (∑ i, w i * (f i - g i)) := by
  simp only [mul_sub]
  rw [Finset.sum_sub_distrib]
  exact h

/-! ### R26. `Real.norm_eq_abs` · goal: `‖x‖` → `|x|` for a real number `x` -/
example (x : ℝ) (P : ℝ → Prop) (h : P |x|) : P ‖x‖ := by
  rw [Real.norm_eq_abs]
  exact h

/-! ### R27. `abs_mul`, then `abs_of_nonneg` · goal: pull a nonnegative factor out of `|…|` -/
example (c x : ℝ) (hc : 0 ≤ c) (P : ℝ → Prop) (h : P (c * |x|)) : P |c * x| := by
  rw [abs_mul]
  rw [abs_of_nonneg hc]
  exact h

/-! ### R28. `mul_le_mul_of_nonneg_left` · goal: cancel a common nonnegative left factor -/
example (a b c : ℝ) (hc : 0 ≤ c) (h : a ≤ b) : c * a ≤ c * b := by
  refine mul_le_mul_of_nonneg_left ?_ hc
  exact h

/-! ### R29. `Finset.abs_sum_le_sum_abs` · goal: `|∑ …|` is replaced by the larger `∑ |…|` -/
example {ι : Type} [Fintype ι] (f : ι → ℝ) (c : ℝ) (h : ∑ i, |f i| ≤ c) : |∑ i, f i| ≤ c := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  exact h

/-! ### R30. `Finset.sum_le_sum` · goal: an inequality of sums → one inequality per term -/
example {ι : Type} [Fintype ι] (f g : ι → ℝ) (h : ∀ i, f i ≤ g i) : ∑ i, f i ≤ ∑ i, g i := by
  refine Finset.sum_le_sum fun i _ => ?_
  exact h i

/-! ### R31. `norm_le_pi_norm`, `.trans` · goal: a bound on one coordinate → a bound on the norm -/
example {ι : Type} [Fintype ι] (f : ι → ℝ) (i : ι) (c : ℝ) (h : ‖f‖ ≤ c) : ‖f i‖ ≤ c := by
  refine (norm_le_pi_norm f i).trans ?_
  exact h

/-! ## Iterating a Lipschitz map -/

/-! ### R32. `Function.IsFixedPt.iterate` · context gains: a fixed point of `f` is fixed by `f^[n]`
`Function.IsFixedPt f x` is by definition the equation `f x = x`, so `hx` is accepted as it is. -/
example {α : Type} (f : α → α) (x : α) (hx : f x = x) (n : ℕ) (G : Prop) (g : f^[n] x = x → G) : G := by
  have h : f^[n] x = x := Function.IsFixedPt.iterate hx n
  exact g h

/-! ### R33. `LipschitzWith.iterate`, `LipschitzWith.dist_le_mul` · context gains: `n` steps, factor `K ^ n` -/
example {α : Type} [MetricSpace α] (K : NNReal) (f : α → α) (hf : LipschitzWith K f) (n : ℕ) (x y : α)
    (G : Prop) (g : dist (f^[n] x) (f^[n] y) ≤ ↑(K ^ n) * dist x y → G) : G := by
  have hn := hf.iterate n
  have h := hn.dist_le_mul x y
  exact g h

/-! ### R34. `zero_sub`, `norm_neg` · goal: `‖0 - f‖` → `‖f‖` -/
example {ι : Type} [Fintype ι] (f : ι → ℝ) (P : ℝ → Prop) (h : P ‖f‖) : P ‖0 - f‖ := by
  rw [zero_sub]
  rw [norm_neg]
  exact h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A sum over functions with one more entry, split at the LAST entry: R1, R2, R3
`Fin.snoc y a` is `y` with `a` added at the end, and `Fin.snocEquiv` is its equivalence. -/
example {n : ℕ} (g : (Fin (n + 1) → Bool) → ℝ) :
    ∑ z, g z = ∑ a, ∑ y : Fin n → Bool, g (Fin.snoc y a) := by
  rw [← Fintype.sum_prod_type']
  symm
  refine Fintype.sum_equiv (Fin.snocEquiv fun _ => Bool) _ _ fun p => ?_
  rfl

/-! ### W2. Induction where the recursion changes an argument: R5, then R8 or `exact` by definition, R6
`grow n a` multiplies `a ^ 2`, `(a + 1) ^ 2`, … (`n` factors). The step needs `ih` at `a + 1`, not at `a`. -/
def grow : ℕ → ℝ → ℝ
  | 0, _ => 1
  | n + 1, a => a ^ 2 * grow n (a + 1)
example (n : ℕ) (a : ℝ) : 0 ≤ grow n a := by
  induction n generalizing a with
  | zero => exact zero_le_one
  | succ n ih =>
    refine mul_nonneg ?_ ?_
    · exact sq_nonneg a
    · exact ih (a + 1)

/-! ### W3. A weighted sum of `b + c * x i`: R12 → R13, then R14, R17, R10
The last `rw` closes the goal: `rw` tries `rfl` at the end. -/
example {ι : Type} [Fintype ι] (w x : ι → ℝ) (b c : ℝ) :
    ∑ i, w i * (b + c * x i) = (∑ i, w i) * b + c * ∑ i, w i * x i := by
  have h1 : ∑ i, w i * (b + c * x i) = ∑ i, (w i * b + c * (w i * x i)) :=
    Finset.sum_congr rfl fun i _ => by ring
  rw [h1]
  rw [Finset.sum_add_distrib]
  rw [← Finset.sum_mul]
  rw [← Finset.mul_sum]

/-! ### W4. Bounding a weighted sum: R29, R17, R30, R27, R28 (the weights here have no fixed total) -/
example {ι : Type} [Fintype ι] (w x : ι → ℝ) (b : ℝ) (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, |x i| ≤ b) :
    |∑ i, w i * x i| ≤ (∑ i, w i) * b := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul, abs_of_nonneg (hw i)]
  refine mul_le_mul_of_nonneg_left ?_ (hw i)
  exact hx i

/-! ### W5. How far `n` steps from `x` end up from a fixed point `p`: R33, R32 -/
example {α : Type} [MetricSpace α] (K : NNReal) (f : α → α) (hf : LipschitzWith K f) (x p : α)
    (hp : f p = p) (n : ℕ) : dist (f^[n] x) p ≤ ↑(K ^ n) * dist x p := by
  have h := (hf.iterate n).dist_le_mul x p
  rw [Function.IsFixedPt.iterate hp n] at h
  exact h

end H223Guide
