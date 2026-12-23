/- Guide for M378 (Log-odds occupancy updates commute and equal the batch posterior).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. In entries
that add a hypothesis, `G` is the whole goal and `g` only finishes the example. A hypothesis `h` is
there for the same reason: it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (another fraction, a fold that adds
doubled numbers, a running average).
Assumed: Lean basics.
-/
import Mathlib

namespace M378Guide

/-! # Part R · Reference entries -/

/-! ## Facts about signs -/

/-! ### R1. `have h : T := proof` · context gains `h : T`; goal unchanged -/
example (T G : Prop) (t : T) (g : T → G) : G := by
  have h : T := t
  exact g h

/-! ### R2. `Finset.prod_pos` · context: a product of positive factors is positive
`Finset.prod_pos : (∀ i ∈ s, 0 < f i) → 0 < ∏ i ∈ s, f i`. The `_` is the proof of `i ∈ univ`. -/
example {n : ℕ} (f : Fin n → ℝ) (hf : ∀ i, 0 < f i) (G : Prop) (g : 0 < ∏ i, f i → G) : G := by
  have hF : 0 < ∏ i, f i := Finset.prod_pos fun i _ => hf i
  exact g hF

/-! ### R3. `positivity` · closes `0 < e`, `0 ≤ e`, `e ≠ 0` from the signs of the parts of `e` -/
example (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : 0 < x * y + z := by
  positivity

-- a difference `c - x` needs the hypothesis `x < c` itself
example (x c : ℝ) (hx : x < c) : 0 < c - x := by
  positivity

/-! ## The odds -/

/-! ### R4. `Finset.prod_div_distrib` · goal: a product of quotients → a quotient of products -/
example {n : ℕ} (f k : Fin n → ℝ) (P : ℝ → Prop) (h : P ((∏ i, f i) / ∏ i, k i)) :
    P (∏ i, f i / k i) := by
  rw [Finset.prod_div_distrib]
  exact h

/-! ### R5. Unfold a definition: `simp only [D]` · goal: `D x y` → its body -/
noncomputable def D (x y : ℝ) : ℝ := x / (x + 3 * y)
example (x y : ℝ) (P : ℝ → Prop) (h : P (x / (x + 3 * y))) : P (D x y) := by
  simp only [D]
  exact h

/-! ### R6. `one_sub_div` · goal: `1 - x / s` → one fraction. `hs.ne'` turns `0 < s` into `s ≠ 0` -/
example (x s : ℝ) (hs : 0 < s) (P : ℝ → Prop) (h : P ((s - x) / s)) : P (1 - x / s) := by
  rw [one_sub_div hs.ne']
  exact h

/-! ### R7. `add_sub_cancel_left` · goal: `x + y - x` → `y` -/
example (x y : ℝ) (P : ℝ → Prop) (h : P y) : P (x + y - x) := by
  rw [add_sub_cancel_left]
  exact h

/-! ### R8. `field_simp` · goal: clears the denominators; closes the goal if both sides then agree -/
example (x s c : ℝ) (hs : s ≠ 0) (h : x = s * c) : x / s = c := by
  field_simp
  exact h

example (x y s : ℝ) (hy : 0 < y) (hs : 0 < s) : x / s / (y / s) = x / y := by
  field_simp

/-! ## Logarithms -/

/-! ### R9. `div_pos` · context: a quotient of positive numbers is positive -/
example {n : ℕ} (f k : Fin n → ℝ) (hf : ∀ i, 0 < f i) (hk : ∀ i, 0 < k i) (G : Prop)
    (g : (∀ i, 0 < f i / k i) → G) : G := by
  have hr : ∀ i, 0 < f i / k i := fun i => div_pos (hf i) (hk i)
  exact g hr

/-! ### R10. `Real.log_mul` · goal: log of a product → a sum of logs; both factors must be nonzero -/
example (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (P : ℝ → Prop) (h : P (Real.log x + Real.log y)) :
    P (Real.log (x * y)) := by
  rw [Real.log_mul hx.ne' hy.ne']
  exact h

/-! ### R11. `Real.log_prod` · goal: log of a `∏` → a `∑` of logs; every factor must be nonzero -/
example {n : ℕ} (f : Fin n → ℝ) (hf : ∀ i, 0 < f i) (P : ℝ → Prop)
    (h : P (∑ i, Real.log (f i))) : P (Real.log (∏ i, f i)) := by
  rw [Real.log_prod fun i _ => (hf i).ne']
  exact h

/-! ## Folds and order -/

/-! ### R12. `refine ⟨fun s x y => ?_⟩` · goal: `RightCommutative f` → the equation it stands for -/
example {α β : Type} (f : β → α → β) (h : ∀ s x y, f (f s x) y = f (f s y) x) :
    RightCommutative f := by
  refine ⟨fun s x y => ?_⟩
  exact h s x y

/-! ### R13. `ring` · closes an identity of commutative rings; a log or a `∑` counts as one unknown -/
example (s x y : ℝ) : s + x + y = s + (y + x) := by
  ring

/-! ### R14. `induction m with` · goal → the case `0` and, with `ih` in the context, the case `m + 1`
`∀ s` is still in the goal, so `ih` holds for EVERY `s`. Written with `?_`, both cases show up as goals;
in a proof you put the tactics after each `=>`. -/
example (Q : ℕ → ℝ → Prop) (h0 : ∀ s, Q 0 s) (h1 : ∀ m, (∀ s, Q m s) → ∀ s, Q (m + 1) s) (m : ℕ) :
    ∀ s, Q m s := by
  induction m with | zero => ?_ | succ m ih => ?_
  · exact h0
  · exact h1 m ih

/-! ### R15. `simp` · closes the empty case: `List.ofFn` and `∑` over `Fin 0` are `[]` and `0` -/
example (f : ℝ → ℝ → ℝ) (c : Fin 0 → ℝ) (s : ℝ) : (List.ofFn c).foldl f s = s + ∑ i, c i := by
  simp

/-! ### R16. `List.ofFn_succ` · goal: the list of `n + 1` values → first value `::` the others
`i.succ` is `i + 1`. -/
example {α : Type} {n : ℕ} (c : Fin (n + 1) → α) (P : List α → Prop)
    (h : P (c 0 :: List.ofFn fun i => c i.succ)) : P (List.ofFn c) := by
  rw [List.ofFn_succ]
  exact h

/-! ### R17. `List.foldl_cons` · goal: the first element is folded into the start value -/
example {α β : Type} (f : β → α → β) (s : β) (x : α) (t : List α) (P : β → Prop)
    (h : P (t.foldl f (f s x))) : P ((x :: t).foldl f s) := by
  rw [List.foldl_cons]
  exact h

/-! ### R18. `Fin.sum_univ_succ` · goal: a sum over `Fin (n + 1)` → first term + the others -/
example {n : ℕ} (c : Fin (n + 1) → ℝ) (P : ℝ → Prop) (h : P (c 0 + ∑ i : Fin n, c i.succ)) :
    P (∑ i, c i) := by
  rw [Fin.sum_univ_succ]
  exact h

/-! ### R19. `List.Perm.foldl_eq` · goal: a fold over `l` → the same fold over a reordering of `l`
`rw` finds `hc` in the context by itself, because `RightCommutative` is a type class. -/
example {α β : Type} (f : β → α → β) (hc : RightCommutative f) (l t : List α) (hl : l.Perm t) (s : β)
    (P : β → Prop) (h : P (t.foldl f s)) : P (l.foldl f s) := by
  rw [hl.foldl_eq]
  exact h

/-! ## Refuting a law -/

/-! ### R20. `intro h` on `¬ A` · context gains `h : A`; goal becomes `False` -/
example (A : Prop) (g : A → False) : ¬ A := by
  intro h
  exact g h

/-! ### R21. `h.right_comm s x y` · context: the law for three chosen values -/
example (f : ℝ → ℝ → ℝ) (h : RightCommutative f) (s x y : ℝ) (G : Prop)
    (g : f (f s x) y = f (f s y) x → G) : G := by
  have h1 := h.right_comm s x y
  exact g h1

/-! ### R22. `norm_num at h` · evaluates numbers, `max`, `min` in `h`; closes the goal if `h` is false -/
example (h : max (1 : ℝ) (min 4 (2 + 7)) = 3) : False := by
  norm_num at h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A fraction inside a fraction: R6, R7, R8 -/
example (x y : ℝ) (hx : 0 < x) (hy : 0 < y) : (1 - x / (x + y)) * (x + y) = y := by
  have hs : 0 < x + y := by positivity
  rw [one_sub_div hs.ne']
  rw [add_sub_cancel_left]
  field_simp

/-! ### W2. A fold over `List.ofFn` is a sum: R14–R18, on a fold that adds doubled numbers -/
def dbl (s x : ℝ) : ℝ := s + 2 * x

/-- The step `m → m + 1` on its own. `ih` is for every `c` and every start value `s`. -/
theorem dbl_step (m : ℕ)
    (ih : ∀ (c : Fin m → ℝ) (s : ℝ), (List.ofFn c).foldl dbl s = s + ∑ i, 2 * c i)
    (c : Fin (m + 1) → ℝ) (s : ℝ) : (List.ofFn c).foldl dbl s = s + ∑ i, 2 * c i := by
  rw [List.ofFn_succ]
  rw [List.foldl_cons]
  rw [ih]
  rw [Fin.sum_univ_succ]
  simp only [dbl]
  ring

example (m : ℕ) : ∀ (c : Fin m → ℝ) (s : ℝ), (List.ofFn c).foldl dbl s = s + ∑ i, 2 * c i := by
  induction m with
  | zero =>
    intro c s
    simp
  | succ m ih =>
    intro c s
    exact dbl_step m ih c s

/-! ### W3. A law fails on numbers: R20, R21, R5, R22, on a running average -/
noncomputable def avg (s x : ℝ) : ℝ := (s + x) / 2
example : ¬ RightCommutative avg := by
  intro h
  have h1 := h.right_comm 0 4 0
  simp only [avg] at h1
  norm_num at h1

end M378Guide
