/- Guide for M275 (An autoregressive model defines a distribution over sequences).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
`pw w k s` (defined below) plays the role of the exercise's recursive definition: it multiplies
weights along a list, but the weight depends on a position counter `k`, not on a context list.
Part W: worked combinations on objects that are NOT the exercise's (the counter `k + 1` instead of a
growing context, sums equal to 2 instead of 1, a constant factor `c` instead of `model ctx v`).
Assumed: Lean basics (E001–E033), induction on lists (E015), `induction … generalizing` (E085),
`norm_num` (E036), `∑` over a finite type (E042, E070).
-/
import Mathlib

open Finset

namespace M275Guide

/-- `pw w k s` multiplies position-dependent weights along `s`: for `s = [a₀, a₁, a₂]` it is
`w k a₀ * w (k + 1) a₁ * w (k + 2) a₂`, and `1` for the empty list. -/
def pw {α : Type} (w : ℕ → α → ℝ) : ℕ → List α → ℝ
  | _, [] => 1
  | k, a :: s => w k a * pw w (k + 1) s

/-! # Part R · Reference entries -/

/-! ## Induction on a list, with a parameter that changes -/

/-! ### R1. `induction s generalizing k with | nil => ?_ | cons a s ih => ?_` · goal list; `ih` holds for every `k`
`generalizing k` puts `∀ k` in front of the induction hypothesis, so `ih (k + 1)` is available.
The arms are `?_` here so both goals stay open; in a proof write the arm's tactics after `=>`. -/
example {α : Type} (P : ℕ → List α → Prop) (hnil : ∀ k, P k [])
    (hcons : ∀ k a s, (∀ k', P k' s) → P k (a :: s)) (k : ℕ) (s : List α) : P k s := by
  induction s generalizing k with | nil => ?_ | cons a s ih => ?_
  · exact hnil k
  · exact hcons k a s ih

/-! ### R2. `induction s with | nil => ?_ | cons a s ih => ?_` (no `generalizing`) · `ih` is about the fixed `k` only -/
example {α : Type} (P : ℕ → List α → Prop) (k : ℕ) (hnil : P k [])
    (hcons : ∀ a s, P k s → P k (a :: s)) (s : List α) : P k s := by
  induction s with | nil => ?_ | cons a s ih => ?_
  · exact hnil
  · exact hcons a s ih

/-! ### R3. `rw [pw]` · goal: `pw w k []` → `1`, `pw w k (a :: s)` → `w k a * pw w (k + 1) s`
`rw` with the name of a definition by pattern matching uses its equations; the list must be a
literal `[]` or `a :: s` for an equation to match. -/
example {α : Type} (w : ℕ → α → ℝ) (k : ℕ) (a : α) (s : List α) (P : ℝ → Prop)
    (h : P (w k a * pw w (k + 1) s)) : P (pw w k (a :: s)) := by
  rw [pw]
  exact h

/-- When the rewrite leaves `1 = 1`, `rw` closes the goal by itself (it tries `rfl` at the end). -/
example {α : Type} (w : ℕ → α → ℝ) (k : ℕ) : pw w k [] = 1 := by rw [pw]

/-! ### R4. `mul_nonneg` · `0 ≤ a → 0 ≤ b → 0 ≤ a * b` · closes the goal -/
example (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  exact mul_nonneg ha hb

/-! ## Sums over all sequences of a fixed length -/

/-! ### R5. `simp` · goal: a sum over the one function `Fin 0 → α` → that function's term
There is exactly one sequence of length 0, and its list `List.ofFn s` is `[]`. -/
example {α : Type} [Fintype α] (F : List α → ℝ) (P : ℝ → Prop) (h : P (F [])) :
    P (∑ s : Fin 0 → α, F (List.ofFn s)) := by
  simp
  exact h

/-! ### R6. `rw [← (Fin.consEquiv _).sum_comp]` · goal: a sum over `Fin (m + 1) → α` → a sum over pairs
`Fin.consEquiv _ : α × (Fin m → α) ≃ (Fin (m + 1) → α)` sends `(a, f)` to the sequence that starts
with `a` and continues with `f`. `Equiv.sum_comp e g : ∑ i, g (e i) = ∑ i, g i` re-indexes a sum
through a bijection `e`; `←` uses it right to left. -/
example {α : Type} [Fintype α] {m : ℕ} (F : List α → ℝ) (P : ℝ → Prop)
    (h : P (∑ p : α × (Fin m → α), F (List.ofFn ((Fin.consEquiv fun _ => α) p)))) :
    P (∑ s : Fin (m + 1) → α, F (List.ofFn s)) := by
  rw [← (Fin.consEquiv _).sum_comp]
  exact h

/-! ### R7. `rw [Fintype.sum_prod_type]` · goal: a sum over pairs → a double sum
`Fintype.sum_prod_type f : ∑ x, f x = ∑ x, ∑ y, f (x, y)` for `x` ranging over a product type. -/
example {β γ : Type} [Fintype β] [Fintype γ] (f : β × γ → ℝ) (P : ℝ → Prop)
    (h : P (∑ x, ∑ y, f (x, y))) : P (∑ p, f p) := by
  rw [Fintype.sum_prod_type]
  exact h

/-! ### R8. `simp only [List.ofFn_succ, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]` · goal: the list of `(a, f)` → `a :: List.ofFn f`
`List.ofFn_succ : List.ofFn f = f 0 :: List.ofFn fun i => f i.succ` splits off the first entry,
`Fin.consEquiv_apply` turns the equivalence into `Fin.cons a f`, and `Fin.cons_zero`,
`Fin.cons_succ` evaluate `Fin.cons a f` at `0` (giving `a`) and at `i.succ` (giving `f i`).
`simp only` works under the binder `fun i`, where `rw` cannot. -/
example {α : Type} {m : ℕ} (F : List α → ℝ) (a : α) (f : Fin m → α) (P : ℝ → Prop)
    (h : P (F (a :: List.ofFn fun i => f i))) :
    P (F (List.ofFn ((Fin.consEquiv fun _ => α) (a, f)))) := by
  simp only [List.ofFn_succ]
  simp only [Fin.consEquiv_apply]
  simp only [Fin.cons_zero, Fin.cons_succ]
  exact h

/-! ### R9. `simp only [pw]` · goal: the equations of `pw`, also under `∑`
Same equations as R3, but `simp only` rewrites under the binder `∑ x`, where `rw` cannot. -/
example {α : Type} [Fintype α] (w : ℕ → α → ℝ) (k : ℕ) (s : List α) (P : ℝ → Prop)
    (h : P (∑ x, w k x * pw w (k + 1) s)) : P (∑ x, pw w k (x :: s)) := by
  simp only [pw]
  exact h

/-! ### R10. `simp only [← Finset.mul_sum]` · goal: `∑ y, a * g y` → `a * ∑ y, g y`, also under `∑ x`
`Finset.mul_sum : a * ∑ i ∈ s, f i = ∑ i ∈ s, a * f i`; `←` pulls a common factor out of a sum.
When that sum sits inside another `∑ x` and the factor mentions `x`, only `simp only` reaches it. -/
example {β γ : Type} [Fintype β] [Fintype γ] (c : β → ℝ) (g : β → γ → ℝ) (P : ℝ → Prop)
    (h : P (∑ x, c x * ∑ y, g x y)) : P (∑ x, ∑ y, c x * g x y) := by
  simp only [← Finset.mul_sum]
  exact h

/-! ### R11. `simp only [ih]` with `ih : ∀ k, S k = 1` · goal: every `S (…)` → `1`, also under `∑ x`
`simp only` instantiates the `∀` at whatever argument it finds, even one that mentions the bound `x`;
`rw [ih]` cannot. `mul_one : a * 1 = a` then clears the `* 1`. -/
example {β : Type} [Fintype β] (c : β → ℝ) (S : β → ℝ) (ih : ∀ x, S x = 1) (P : ℝ → Prop)
    (h : P (∑ x, c x)) : P (∑ x, c x * S x) := by
  simp only [ih]
  simp only [mul_one]
  exact h

/-! ## Appending to a list -/

/-! ### R12. `exact h` up to unfolding · closes the goal
`exact` accepts `h` when the goal is `h`'s type after unfolding definitions: `[] ++ t` is `t`,
`pw w k []` is `1`, and `pw w k (a :: s)` is `w k a * pw w (k + 1) s`. No `rw` is needed first. -/
example {α : Type} [Fintype α] {m : ℕ} (F : List α → ℝ) (w : ℕ → α → ℝ) (k : ℕ)
    (h : ∑ s : Fin m → α, F (List.ofFn s) = 1) :
    ∑ s : Fin m → α, F ([] ++ List.ofFn s) = pw w k [] := by
  exact h

/-! ### R13. `simp only [List.cons_append]` · goal: `a :: s ++ t` → `a :: (s ++ t)`
`List.cons_append : a :: as ++ bs = a :: (as ++ bs)`. `a :: s ++ t` is read as `(a :: s) ++ t`.
Under `∑ x` with `t` mentioning `x`, `rw` cannot rewrite. -/
example {α : Type} [Fintype α] {m : ℕ} (F : List α → ℝ) (a : α) (s : List α) (P : ℝ → Prop)
    (h : P (∑ x : Fin m → α, F (a :: (s ++ List.ofFn x)))) :
    P (∑ x : Fin m → α, F (a :: s ++ List.ofFn x)) := by
  simp only [List.cons_append]
  exact h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. The `cons` step of a positivity proof for `pw`, with `ih` at `k + 1`: R3, then R4 -/
example {α : Type} (w : ℕ → α → ℝ) (hw : ∀ k a, 0 ≤ w k a) (k : ℕ) (a : α) (s : List α)
    (ih : ∀ k, 0 ≤ pw w k s) : 0 ≤ pw w k (a :: s) := by
  rw [pw]
  exact mul_nonneg (hw k a) (ih (k + 1))

/-! ### W1b. The same step with no `rw`: `exact` unfolds `pw w k (a :: s)` itself (R12) -/
example {α : Type} (w : ℕ → α → ℝ) (hw : ∀ k a, 0 ≤ w k a) (k : ℕ) (a : α) (s : List α)
    (ih : ∀ k, 0 ≤ pw w k s) : 0 ≤ pw w k (a :: s) := by
  exact mul_nonneg (hw k a) (ih (k + 1))

/-! ### W2. Splitting off the first token of every sequence: R6 → R7 → R8 -/
example {α : Type} [Fintype α] {m : ℕ} (F : List α → ℝ) :
    ∑ s : Fin (m + 1) → α, F (List.ofFn s) = ∑ a, ∑ f : Fin m → α, F (a :: List.ofFn f) := by
  rw [← (Fin.consEquiv _).sum_comp]
  rw [Fintype.sum_prod_type]
  simp only [List.ofFn_succ, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]

/-! ### W3. Inner sums equal to 2 (not 1): R9, R10, R11
The list is `List.ofFn fun i => f i`, the form R8 leaves; `simp only [hS]` still matches it. -/
example {α : Type} [Fintype α] {m : ℕ} (w : ℕ → α → ℝ) (k : ℕ)
    (hS : ∀ j, ∑ f : Fin m → α, pw w j (List.ofFn f) = 2) :
    ∑ a, ∑ f : Fin m → α, pw w k (a :: List.ofFn fun i => f i) = ∑ a, w k a * 2 := by
  simp only [pw]
  simp only [← Finset.mul_sum]
  simp only [hS]

/-! ### W4. At the top level `rw` works: no `∑ x` is in the way of the factor or of `ih` -/
example {α : Type} [Fintype α] {m : ℕ} (c : ℝ) (G : (Fin m → α) → ℝ) (r : ℝ)
    (ih : ∑ f, G f = r) : ∑ f, c * G f = c * r := by
  rw [← Finset.mul_sum]
  rw [ih]

end M275Guide
