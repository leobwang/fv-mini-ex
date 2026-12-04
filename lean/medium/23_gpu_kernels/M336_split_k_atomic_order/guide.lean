/- Guide for M336 (Split-K with atomics in any arrival order).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (a strided vector sum, a product
fold, a warp's values arriving in any order).
Assumed: Lean basics (E001–E033), E174 (`Matrix`, `Matrix.of`, `ext i j`, `Matrix.mul_apply`) and
M335 (`finProdFinEquiv`, `Equiv.sum_comp`, `Fintype.sum_prod_type`).
-/
import Mathlib

namespace M336Guide

/-! # Part R · Reference entries -/

/-! ## Part 1: unfolding under `∑` and reindexing a strided sum -/

/-! ### R1. `simp only [d]` · goal: a defined name `d x` → its body, also under `∑`
Here `sq (v t)` mentions the bound variable `t`, so `rw [sq]` fails with "Failed to rewrite using
equation theorems for `sq`"; `simp only` rewrites under binders. -/
def sq (x : ℤ) : ℤ := x * x
example {ι : Type} [Fintype ι] (v : ι → ℤ) (P : ℤ → Prop) (h : P (∑ t, v t * v t)) :
    P (∑ t, sq (v t)) := by
  simp only [sq]
  exact h

/-! ### R2. `Matrix.mul_apply` · goal: entry of a product → a sum over the middle index -/
example {l m n : Type} [Fintype m] (M : Matrix l m ℤ) (N : Matrix m n ℤ) (i : l) (k : n)
    (P : ℤ → Prop) (h : P (∑ j, M i j * N j k)) : P ((M * N) i k) := by
  rw [Matrix.mul_apply]
  exact h

/-! ### R3. `Equiv.sum_comp` · `∑ i, g (e i) = ∑ k, g k`; used right to left: `rw [← Equiv.sum_comp e]` -/
example {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (g : κ → ℤ) (P : ℤ → Prop)
    (h : P (∑ i, g (e i))) : P (∑ k, g k) := by
  rw [← Equiv.sum_comp e]
  exact h

/-! ### R4. `rw [← Equiv.sum_comp finProdFinEquiv]` · goal: which of two sums it reindexes
`finProdFinEquiv : Fin a × Fin b ≃ Fin (a * b)`, so the pattern is a sum over `Fin (_ * _)`. Of the two
sums below only `∑ p : Fin (c * S), …` has that shape (`Fin S` does not), so that one is rewritten. -/
example {c S : ℕ} (w : Fin S → ℤ) (v : Fin (c * S) → ℤ) (P : ℤ → ℤ → Prop)
    (h : P (∑ s, w s) (∑ i, v (finProdFinEquiv i))) : P (∑ s, w s) (∑ p, v p) := by
  rw [← Equiv.sum_comp finProdFinEquiv]
  exact h

/-! ### R5. `Fintype.sum_prod_type_right` · goal: a sum over pairs → a double sum, SECOND component outside
`Fintype.sum_prod_type` (M335) puts the first component outside instead. -/
example {α β : Type} [Fintype α] [Fintype β] (f : α × β → ℤ) (P : ℤ → Prop)
    (h : P (∑ y, ∑ x, f (x, y))) : P (∑ p, f p) := by
  rw [Fintype.sum_prod_type_right]
  exact h

/-! ## Part 2: a fold with a changing accumulator -/

/-! ### R6. `induction l generalizing c with | nil => … | cons a l ih => …` · goal list: one goal per list shape; `ih` holds for EVERY `c`
`generalizing c` takes `c` out of the context before the induction, so the hypothesis `ih` starts with
`∀ c`, and in the `a :: l` case the context gets a fresh `c`. -/
example (Q : List ℕ → ℤ → Prop) (hnil : ∀ c, Q [] c)
    (hcons : ∀ a l, (∀ c, Q l c) → ∀ c, Q (a :: l) c) (l : List ℕ) (c : ℤ) : Q l c := by
  induction l generalizing c with
    | nil => ?_
    | cons a l ih => ?_
  exact hnil c
  exact hcons a l ih c

/-! ### R7. `List.foldl_cons` · goal: one step of a left fold, `foldl f b (a :: l)` → `foldl f (f b a) l`
When `f` is a `fun`, `rw` also substitutes `b` and `a` into its body (W3). -/
example {α β : Type} (f : β → α → β) (b : β) (a : α) (l : List α) (P : β → Prop)
    (h : P (List.foldl f (f b a) l)) : P (List.foldl f b (a :: l)) := by
  rw [List.foldl_cons]
  exact h

/-! ### R8. `List.map_cons` · goal: `map f (a :: l)` → `f a :: map f l` -/
example {α β : Type} (f : α → β) (a : α) (l : List α) (P : List β → Prop)
    (h : P (f a :: List.map f l)) : P (List.map f (a :: l)) := by
  rw [List.map_cons]
  exact h

/-! ### R9. `List.sum_cons` · goal: `(a :: l).sum` → `a + l.sum` -/
example (a : ℤ) (l : List ℤ) (P : ℤ → Prop) (h : P (a + l.sum)) : P (a :: l).sum := by
  rw [List.sum_cons]
  exact h

/-! ### R10. `add_assoc` · goal: `a + b + c` (that is, `(a + b) + c`) → `a + (b + c)` -/
example (a b c : ℤ) (P : ℤ → Prop) (h : P (a + (b + c))) : P (a + b + c) := by
  rw [add_assoc]
  exact h

/-! ## Part 3: the launch, and any arrival order -/

/-! ### R11. `Matrix.of_apply` · goal: `Matrix.of f i j` → `f i j` (with `fun`, `i j` are substituted) -/
example {m n : Type} (g : m → n → ℤ) (i : m) (j : n) (P : ℤ → Prop) (h : P (g i j * 2)) :
    P (Matrix.of (fun r c => g r c * 2) i j) := by
  rw [Matrix.of_apply]
  exact h

/-! ### R12. `zero_add` · goal: `0 + a` → `a` -/
example (a : ℤ) (P : ℤ → Prop) (h : P a) : P (0 + a) := by
  rw [zero_add]
  exact h

/-! ### R13. `List.Perm.map` · context: from `hp : l₁.Perm l₂`, `hp.map f : (map f l₁).Perm (map f l₂)`
`l₁.Perm l₂` (also written `l₁ ~ l₂`) says `l₂` is a reordering of `l₁`: same entries, same counts. -/
example {α β : Type} (f : α → β) (l₁ l₂ : List α) (hp : l₁.Perm l₂) (G : Prop)
    (h : (List.map f l₁).Perm (List.map f l₂) → G) : G := by
  have hm := hp.map f
  exact h hm

/-! ### R14. `List.Perm.sum_eq` · goal: from `hp : l₁.Perm l₂`, `rw [hp.sum_eq]` turns `l₁.sum` into `l₂.sum` -/
example (l₁ l₂ : List ℤ) (hp : l₁.Perm l₂) (P : ℤ → Prop) (h : P l₂.sum) : P l₁.sum := by
  rw [hp.sum_eq]
  exact h

/-! ### R15. `Fin.sum_univ_def` · `∑ i, f i = (map f (finRange n)).sum`; backwards: `rw [← Fin.sum_univ_def]`
`List.finRange n` is the list `[0, 1, …, n - 1]` of all `i : Fin n`, in order. -/
example {n : ℕ} (f : Fin n → ℤ) (P : ℤ → Prop) (h : P (∑ i, f i)) :
    P (List.map f (List.finRange n)).sum := by
  rw [← Fin.sum_univ_def]
  exact h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. What the strided index computes: loop step 2 of CTA 3, S = 4 ↦ 3 + 4 · 2 = 11 -/
example : (finProdFinEquiv ((2 : Fin 5), (3 : Fin 4)) : ℕ) = 11 := by
  rw [finProdFinEquiv_apply_val]
  rfl

/-! ### W2. A grid-stride vector sum is the flat sum: R1, then R3/R4, then R5 closes the goal -/
def stridedSum {c S : ℕ} (v : Fin (c * S) → ℤ) : ℤ :=
  ∑ s : Fin S, ∑ kk : Fin c, v (finProdFinEquiv (kk, s))

example {c S : ℕ} (v : Fin (c * S) → ℤ) : stridedSum v = ∑ p, v p := by
  simp only [stridedSum]
  rw [← Equiv.sum_comp finProdFinEquiv]
  rw [Fintype.sum_prod_type_right]

/-! ### W3. A product fold: R6, then R7, `rw [ih]` at the new start value, and the `prod` versions of R9, R10 -/
example (l : List ℕ) (c : ℕ) : l.foldl (fun p a => p * a) c = c * l.prod := by
  induction l generalizing c with
    | nil => ?_
    | cons a l ih => ?_
  simp
  rw [List.foldl_cons]
  rw [ih]
  rw [List.prod_cons]
  rw [mul_assoc]

/-! ### W4. A warp's 4 values arrive in any order `l`: R13 with R14, then R15 -/
example (v : Fin 4 → ℤ) (l : List (Fin 4)) (hp : l.Perm (List.finRange 4)) :
    (List.map v l).sum = ∑ i, v i := by
  rw [(hp.map v).sum_eq]
  rw [← Fin.sum_univ_def]

end M336Guide
