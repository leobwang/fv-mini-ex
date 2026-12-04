/- Guide for E170 (Collectives as functions: all-gather after reduce-scatter is all-reduce).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (an all-to-all, a broadcast).
Assumed: Lean basics (E001–E033).
-/
import Mathlib

namespace E170Guide

/-- All-to-all (a transpose of the node × chunk layout): node `i` receives from every node `c`
that node's chunk `i`. -/
def allToAll {n : ℕ} (x : Fin n → Fin n → ℝ) (i c : Fin n) : ℝ :=
  x c i

/-- Broadcast from `root`: every node `_i` ends with the root's chunk `c`. -/
def broadcast {n : ℕ} (root : Fin n) (x : Fin n → Fin n → ℝ) (_i c : Fin n) : ℝ :=
  x root c

/-! # Part R · Reference entries -/

/-! ## An equation of states → one node, one chunk -/

/-! ### R1. `funext i c` · goal `f = g` → context gains `i c`, goal `f i c = g i c`
A state `Fin n → Fin n → ℝ` takes two arguments, so name two variables. A node's data
`Fin n → ℝ` takes one: `funext c`. -/
example {n : ℕ} (f g : Fin n → Fin n → ℝ) (h : ∀ i c, f i c = g i c) : f = g := by
  funext i c
  exact h i c

example {n : ℕ} (u v : Fin n → ℝ) (h : ∀ c, u c = v c) : u = v := by
  funext c
  exact h c

/-! ## Unfolding a collective -/

/-! ### R2. `rw [D]` · goal: the defined name `D`, applied to all its arguments → its body
`rw [allToAll]` uses the equation `allToAll x i c = x c i`. It needs `allToAll` with both its
node and chunk arguments; on a bare `allToAll x` it fails. -/
example {n : ℕ} (x : Fin n → Fin n → ℝ) (i c : Fin n) (P : ℝ → Prop) (h : P (x c i)) :
    P (allToAll x i c) := by
  rw [allToAll]
  exact h

/-! ### R3. `rw [D, D]` · goal: two applications of `D` at different nodes → one rewrite each
The first `rw [broadcast]` fixes its arguments at the first match (node `i`) and rewrites only that
copy; the copy at node `i'` needs a second rewrite. -/
example {n : ℕ} (r : Fin n) (x : Fin n → Fin n → ℝ) (i i' c : Fin n) (P : ℝ → ℝ → Prop)
    (h : P (x r c) (x r c)) : P (broadcast r x i c) (broadcast r x i' c) := by
  rw [broadcast]
  rw [broadcast]
  exact h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. All-to-all twice gives the state back: R1, then R2 on the outer `allToAll`, then on
the inner one, which has its two arguments only after the first rewrite. The last rewrite leaves
`s i c = s i c`, which `rw` closes by itself. -/
example {n : ℕ} (s : Fin n → Fin n → ℝ) : allToAll (allToAll s) = s := by
  funext i c
  rw [allToAll]
  rw [allToAll]

/-! ### W2. The same fact by `rfl`: both sides unfold to the same function, and `rfl` checks that
in one step without showing the intermediate states. -/
example {n : ℕ} (s : Fin n → Fin n → ℝ) : allToAll (allToAll s) = s := rfl

end E170Guide
