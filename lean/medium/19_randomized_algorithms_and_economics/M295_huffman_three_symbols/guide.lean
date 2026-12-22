/- Guide for M295 (Huffman is optimal for three symbols).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. `G` is a
goal that the step does not touch. A hypothesis `h` or `g` in an entry is only there to finish the
example; it shows what the goal or the context became.
Part W: worked combinations on objects that are NOT the exercise's (arithmetic expressions `Ex`).
Assumed: Lean basics.
-/
import Mathlib

namespace M295Guide

/-! ## The placeholder type: arithmetic expressions
`num n` is a number, `neg e` is `-e`, `add e f` is `e + f`. `nums` lists the numbers in an expression, and
`ops` counts its operations (`neg` and `add`). -/
inductive Ex where
  | num (n : ℕ)
  | neg (e : Ex)
  | add (e f : Ex)

def nums : Ex → List ℕ
  | .num n => [n]
  | .neg e => nums e
  | .add e f => nums e ++ nums f

def ops : Ex → ℕ
  | .num _ => 0
  | .neg e => ops e + 1
  | .add e f => ops e + ops f + 1

/-! # Part R · Reference entries -/

/-! ## What a rearrangement preserves -/

/-! ### R1. `List.Perm.length_eq` · context gains: the lengths are equal -/
example {α : Type} (l₁ l₂ : List α) (G : Prop) (h : l₁.Perm l₂) (g : l₁.length = l₂.length → G) :
    G := by
  have hlen := h.length_eq
  exact g hlen

/-! ### R2. `List.Perm.sum_eq` · context gains: the sums are equal -/
example (l₁ l₂ : List ℕ) (G : Prop) (h : l₁.Perm l₂) (g : l₁.sum = l₂.sum → G) : G := by
  have hsum := h.sum_eq
  exact g hsum

/-! ## Case analysis on the shape -/

/-! ### R3. `rcases e with …` · goal → one goal per constructor; `⟨…⟩` names the arguments
A pattern inside `⟨…⟩` splits that argument too (second example). -/
example (Q : Ex → Prop) (h : ∀ e, Q e) (e : Ex) : Q e := by
  rcases e with n | e1 | ⟨e1, e2⟩
  · exact h (.num n)
  · exact h (.neg e1)
  · exact h (.add e1 e2)

example (Q : Ex → Prop) (h : ∀ e, Q e) (e : Ex) : Q (.neg e) := by
  rcases e with n | (n | e2 | ⟨e2, e3⟩) | ⟨e1, e2⟩
  all_goals exact h _

/-! ### R4. `simp [f] at h` · context: evaluates `h`; a false `h` closes the goal -/
example (e : Ex) (n : ℕ) (G : Prop) (h : (nums (.add (.num n) e)).length = [n, n, n].length)
    (g : (nums e).length = 2 → G) : G := by
  simp [nums] at h
  exact g h

example (n : ℕ) (G : Prop) (h : (nums (.num n)).length = [n, n, n].length) : G := by
  simp [nums] at h

/-! ## The weight at depth 1 -/

/-! ### R5. `List.Perm.mem_iff` · context gains: a member of `l₁` is a member of `l₂` -/
example {α : Type} (l₁ l₂ : List α) (x : α) (G : Prop) (h : l₁.Perm l₂) (hx : x ∈ l₁)
    (g : x ∈ l₂ → G) : G := by
  have hw := h.mem_iff.mp hx
  exact g hw

/-! ### R6. `simp at hw` · context: membership in an explicit list → `∨` of equations -/
example (x m n : ℕ) (G : Prop) (hw : x ∈ [m, n]) (g : x = m ∨ x = n → G) : G := by
  simp at hw
  exact g hw

/-! ## Evaluating the goal and finishing -/

/-! ### R7. `simp [f]` · goal: unfolds `f`, then evaluates `++`, `sum` and `length` of explicit lists -/
example (e : Ex) (x : ℕ) (P : ℕ → Prop) (h : P (x + (nums e).sum)) :
    P (nums (.add (.num x) e)).sum := by
  simp [nums]
  exact h

/-! ### R8. `omega` · closes a linear goal over `ℕ` or `ℤ`, using the hypotheses
Any other term, here `l.sum`, counts as an unknown number; over `ℕ` it is at least 0. `omega` splits `∨` in
hypotheses by itself. -/
example (l : List ℕ) (x m n : ℕ) (h1 : x = m ∨ x = n) (h2 : m ≤ n) : x ≤ l.sum + n := by
  omega

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A bound from a rearrangement of two numbers: R2, R5, R6, R8
The first number is at most the larger one, so the second is at least the smaller one. -/
example (x y m n : ℕ) (hmn : m ≤ n) (h : [x, y].Perm [m, n]) : m ≤ y := by
  have hsum := h.sum_eq
  have hw : x ∈ [m, n] := h.mem_iff.mp (by simp)
  simp at hsum hw
  omega

/-! ### W2. A bound by shape: R1, R3, R4, R7
An expression with two numbers has at least one operation. A single number is impossible (`hlen`); in the
other two shapes the bound holds whatever the parts are, so they stay unsplit. -/
example (e : Ex) (m n : ℕ) (h : (nums e).Perm [m, n]) : 1 ≤ ops e := by
  have hlen := h.length_eq
  rcases e with k | e1 | ⟨e1, e2⟩
  · simp [nums] at hlen
  · simp [ops]
  · simp [ops]

end M295Guide
