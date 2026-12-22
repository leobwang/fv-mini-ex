/- Guide for E129 (A regular expression matches a word).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (other words and languages).
Assumed: Lean basics (E001–E033).
-/
import Mathlib

open Computability

namespace E129Guide

/-! # Part R · Reference entries -/

/-! ## From a regular expression to its language -/

/-! ### R1. `rw [RegularExpression.matches'_mul]` · goal: the language of `R * S` → a product of two
languages -/
example {α : Type} (R S : RegularExpression α) (P : Language α → Prop)
    (h : P (R.matches' * S.matches')) : P (R * S).matches' := by
  rw [RegularExpression.matches'_mul]
  exact h

/-! ### R2. `rw [RegularExpression.matches'_star]` · goal: the language of `R.star` → the star of a
language -/
example {α : Type} (R : RegularExpression α) (P : Language α → Prop) (h : P R.matches'∗) :
    P R.star.matches' := by
  rw [RegularExpression.matches'_star]
  exact h

/-! ### R3. `rw [RegularExpression.matches'_char]` · goal: the language of `char c` → `{[c]}`
One `rw` does one letter. For a second letter, name the lemma a second time. -/
example {α : Type} (c : α) (P : Language α → Prop) (h : P {[c]}) :
    P (RegularExpression.char c).matches' := by
  rw [RegularExpression.matches'_char]
  exact h

/-! ## Membership in a product and in a star -/

/-! ### R4. `show w' ∈ _` · goal: the word `w` → the same word written as `w'`
Lean checks that `w'` computes to `w`. The `_` keeps the language as it is. -/
example {α : Type} (c d e : α) (L : Language α) (h : [c, d] ++ [e] ∈ L) : [c, d, e] ∈ L := by
  show [c, d] ++ [e] ∈ _
  exact h

/-! ### R5. `apply Language.append_mem_mul` · goal → two goals, one per part of the word
The lemma: `u ∈ L → v ∈ M → u ++ v ∈ L * M`. -/
example {α : Type} (L M : Language α) (u v : List α) (hu : u ∈ L) (hv : v ∈ M) :
    u ++ v ∈ L * M := by
  apply Language.append_mem_mul
  · exact hu
  · exact hv

/-! ### R6. `rfl` · closes `w ∈ {w}`: a one-word language contains its word -/
example {α : Type} (w : List α) : w ∈ ({w} : Language α) := by
  rfl

/-! ### R7. `apply Language.join_mem_kstar` · goal: `ws.flatten ∈ L∗` → every piece in `ws` is in `L`
`ws` is a list of words, and `ws.flatten` appends them all. -/
example {α : Type} (L : Language α) (ws : List (List α)) (h : ∀ y ∈ ws, y ∈ L) :
    ws.flatten ∈ L∗ := by
  apply Language.join_mem_kstar
  exact h

/-! ### R8. `simp` · goal: "every member of a list literal is in `L`" → the members themselves -/
example {α : Type} (L : Language α) (u : List α) (h : u ∈ L) : ∀ y ∈ [u, u, u], y ∈ L := by
  simp
  exact h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A product of two one-word languages: R4 → R5, then R6 for each part -/
example : [1, 2, 3] ∈ ({[1, 2]} * {[3]} : Language ℕ) := by
  show [1, 2] ++ [3] ∈ _
  apply Language.append_mem_mul
  · rfl
  · rfl

/-! ### W2. Three rounds of a star whose word has two letters: R4 → R7, R8 → R6 -/
example {α : Type} (c d : α) : [c, d, c, d, c, d] ∈ ({[c, d]} : Language α)∗ := by
  show [[c, d], [c, d], [c, d]].flatten ∈ _
  apply Language.join_mem_kstar
  simp
  rfl

end E129Guide
