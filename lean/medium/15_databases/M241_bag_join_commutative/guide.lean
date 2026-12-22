/- Guide for M241 (Bag join is commutative up to column order).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis such as `h` or `L` in an entry is only there to finish the example; it shows what the goal
became.
The entries on unfolding use a toy language of number sources (`Src`, with its bag of numbers `den`),
NOT the exercise's queries; every tactic behaves the same on both.
Part W: worked combinations on bags of numbers and on the toy language.
Assumed: Lean basics.
-/
import Mathlib

namespace M241Guide

/-! ## Toy objects used by the entries (not the exercise's) -/

/-- Sources of numbers: a stored bag, the numbers `≥ k` of a source, two sources together. -/
inductive Src : Type
  | base (A : Multiset ℕ) : Src
  | drop (k : ℕ) (s : Src) : Src
  | both (s t : Src) : Src

/-- The bag of numbers that a source produces. -/
def den : Src → Multiset ℕ
  | .base A => A
  | .drop k s => (den s).filter (fun x => k ≤ x)
  | .both s t => den s + den t

/-! # Part R · Reference entries -/

/-! ## One row: functions on `Fin (m + n)` -/

/-! ### R1. `funext i` · goal `f = g` → context gains `i`, goal is `f i = g i` -/
example {α β : Type} (f g : α → β) (h : ∀ i, f i = g i) : f = g := by
  funext i
  exact h i

/-! ### R2. `induction i using Fin.addCases with | left j => … | right j => …` · goal list: two goals
`i : Fin (m + n)` is either `Fin.castAdd n j` (one of the first `m`) or `Fin.natAdd m j` (one of the
last `n`). There is no induction hypothesis: this is a case split. -/
example {m n : ℕ} (P : Fin (m + n) → Prop) (hl : ∀ j : Fin m, P (Fin.castAdd n j))
    (hr : ∀ j : Fin n, P (Fin.natAdd m j)) (i : Fin (m + n)) : P i := by
  induction i using Fin.addCases with
    | left j => ?_
    | right j => ?_
  exact hl j
  exact hr j

/-! ### R3. `Function.comp_apply` · `(g ∘ f) x = g (f x)` · goal: apply a composed function
Second example: in the function given to `Multiset.map` (or the condition of `Multiset.filter`),
`simp only` uses it although no argument is written; `rw` does not. -/
example {α β γ : Type} (g : β → γ) (f : α → β) (x : α) (P : γ → Prop) (h : P (g (f x))) :
    P ((g ∘ f) x) := by
  rw [Function.comp_apply]
  exact h

example {α β γ : Type} (g : β → γ) (f : α → β) (A : Multiset α) (P : Multiset γ → Prop)
    (h : P (A.map fun x => g (f x))) : P (A.map (g ∘ f)) := by
  simp only [Function.comp_apply]
  exact h

/-! ### R4. `finAddFlip_apply_castAdd`, `finAddFlip_apply_natAdd` · goal: where the swap sends a column
First block → last block, last block → first block. -/
example {m n : ℕ} (j : Fin m) (P : Fin (n + m) → Prop) (h : P (Fin.natAdd n j)) :
    P (finAddFlip (Fin.castAdd n j)) := by
  rw [finAddFlip_apply_castAdd]
  exact h

example {m n : ℕ} (j : Fin n) (P : Fin (n + m) → Prop) (h : P (Fin.castAdd m j)) :
    P (finAddFlip (Fin.natAdd m j)) := by
  rw [finAddFlip_apply_natAdd]
  exact h

/-! ### R5. `Fin.append_left`, `Fin.append_right` · goal: read one entry of `Fin.append a b` -/
example {α : Type} {m n : ℕ} (a : Fin m → α) (b : Fin n → α) (j : Fin m) (P : α → Prop)
    (h : P (a j)) : P (Fin.append a b (Fin.castAdd n j)) := by
  rw [Fin.append_left]
  exact h

example {α : Type} {m n : ℕ} (a : Fin m → α) (b : Fin n → α) (j : Fin n) (P : α → Prop)
    (h : P (b j)) : P (Fin.append a b (Fin.natAdd m j)) := by
  rw [Fin.append_right]
  exact h

/-! ## Bags: `map` and `bind` -/

/-! ### R6. `simp only [f]` · goal: unfold a recursive function at EVERY constructor it meets -/
example (k : ℕ) (s t : Src) (P : Multiset ℕ → Prop)
    (h : P ((den s + den t).filter fun x => k ≤ x)) : P (den (.drop k (.both s t))) := by
  simp only [den]
  exact h

/-! ### R7. `Multiset.map_bind` · goal: a `map` after a `bind` moves inside the `bind` -/
example {α β γ : Type} (A : Multiset α) (F : α → Multiset β) (g : β → γ) (P : Multiset γ → Prop)
    (h : P (A.bind fun a => (F a).map g)) : P ((A.bind F).map g) := by
  rw [Multiset.map_bind]
  exact h

/-! ### R8. `Multiset.map_map` · goal: two `map`s in a row → one, with a composed function
Second example: under a `fun a => …` use `simp only`. `rw` cannot rewrite a term that mentions `a`. -/
example {α β γ : Type} (g : β → γ) (f : α → β) (A : Multiset α) (P : Multiset γ → Prop)
    (h : P (A.map (g ∘ f))) : P ((A.map f).map g) := by
  rw [Multiset.map_map]
  exact h

example {α β γ δ : Type} (g : β → γ) (f : δ → α → β) (A : Multiset α) (B : Multiset δ)
    (P : Multiset γ → Prop) (h : P (B.bind fun a => A.map (g ∘ f a))) :
    P (B.bind fun a => (A.map (f a)).map g) := by
  simp only [Multiset.map_map]
  exact h

/-! ### R9. `simp only [L]` with your own lemma `L : ∀ x, …` · goal: rewrites under a `fun` -/
example {α β : Type} (f g : α → β) (L : ∀ x, f x = g x) (A : Multiset α) (P : Multiset β → Prop)
    (h : P (A.map fun x => g x)) : P (A.map fun x => f x) := by
  simp only [L]
  exact h

/-! ### R10. `Multiset.bind_map_comm` · goal: swap two nested loops over bags
Use `rw`, never `simp`: the result matches the lemma again. -/
example {α β γ : Type} (A : Multiset α) (B : Multiset β) (f : α → β → γ) (P : Multiset γ → Prop)
    (h : P (B.bind fun b => A.map fun a => f a b)) : P (A.bind fun a => B.map fun b => f a b) := by
  rw [Multiset.bind_map_comm]
  exact h

/-! ## Rewriting inside a query -/

/-! ### R11. `rw [f]` · goal: unfold ONE node, the first that `rw` meets; its subterm stays folded -/
example (k : ℕ) (s t : Src) (P : Multiset ℕ → Prop)
    (h : P ((den (.both s t)).filter fun x => k ≤ x)) : P (den (.drop k (.both s t))) := by
  rw [den]
  exact h

/-! ### R12. `Multiset.filter_map` · goal: "map, then filter" → "filter, then map"
The new condition is the old one composed with the mapped function. (`Multiset.filterMap` is something else.) -/
example {α β : Type} (p : β → Prop) [DecidablePred p] (f : α → β) (A : Multiset α)
    (P : Multiset β → Prop) (h : P ((A.filter (p ∘ f)).map f)) : P ((A.map f).filter p) := by
  rw [Multiset.filter_map]
  exact h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. Applying `f` to every entry of an `append`: R1, R2, then R3 and R5 -/
example {α β : Type} {m n : ℕ} (f : α → β) (a : Fin m → α) (b : Fin n → α) :
    f ∘ Fin.append a b = Fin.append (f ∘ a) (f ∘ b) := by
  funext i
  induction i using Fin.addCases with
  | left j => rw [Function.comp_apply, Fin.append_left, Fin.append_left, Function.comp_apply]
  | right j => rw [Function.comp_apply, Fin.append_right, Fin.append_right, Function.comp_apply]

/-! ### W2. Doubling all sums `a + b`: R7, then R8, R3 and R9 with `Nat.mul_add` -/
example (A B : Multiset ℕ) :
    (A.bind fun a => B.map fun b => a + b).map (fun x => 2 * x) =
      A.bind fun a => B.map fun b => 2 * a + 2 * b := by
  rw [Multiset.map_bind]
  simp only [Multiset.map_map]
  simp only [Function.comp_apply]
  simp only [Nat.mul_add]

/-! ### W3. Two nested loops in opposite orders, on literal bags too: R10 -/
example (A B : Multiset ℕ) :
    (A.bind fun a => B.map fun b => 10 * a + b) = B.bind fun b => A.map fun a => 10 * a + b := by
  rw [Multiset.bind_map_comm]

example : (({1, 1} : Multiset ℕ).bind fun a => ({2, 3} : Multiset ℕ).map fun b => 10 * a + b) =
    {12, 12, 13, 13} := by
  decide

/-! ### W4. A theorem about `both`, used below a `drop`: R6, then R11 -/
theorem den_both_comm (s t : Src) : den (.both s t) = den (.both t s) := by
  simp only [den]
  rw [add_comm]

example (k : ℕ) (s t : Src) : den (.drop k (.both s t)) = den (.drop k (.both t s)) := by
  rw [den]
  rw [den_both_comm]
  rw [den]

/-! ### W5. A condition moves in front of a `map`: R12, then R3 -/
example (A : Multiset ℕ) :
    (A.map fun x => x + 1).filter (fun y => y < 5) =
      (A.filter fun x => x + 1 < 5).map fun x => x + 1 := by
  rw [Multiset.filter_map]
  simp only [Function.comp_apply]

end M241Guide
