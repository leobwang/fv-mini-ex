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
`size` counts its constructors. -/
inductive Ex where
  | num (n : ℕ)
  | neg (e : Ex)
  | add (e f : Ex)

def nums : Ex → List ℕ
  | .num n => [n]
  | .neg e => nums e
  | .add e f => nums e ++ nums f

def size : Ex → ℕ
  | .num _ => 1
  | .neg e => size e + 1
  | .add e f => size e + size f + 1

/-! # Part R · Reference entries -/

/-! ## Evaluating and finishing -/

/-! ### R1. `simp only [f]` for a recursive `f` · goal: `f (constructor …)` → the matching equation of `f` -/
example (e f : Ex) (P : List ℕ → Prop) (h : P (nums e ++ nums f)) : P (nums (.add e f)) := by
  simp only [nums]
  exact h

/-! ### R2. `simp [f]` · goal: unfolds `f`, then evaluates `++`, `sum` and `length` of explicit lists -/
example (x y : ℕ) (P : ℕ → Prop) (h : P (x + y)) : P (nums (.add (.num x) (.num y))).sum := by
  simp [nums]
  exact h

/-! ### R3. `omega` · closes a linear goal over `ℕ` or `ℤ`, using the hypotheses
Any other term, here `l.length`, counts as an unknown number. It splits `∨` in hypotheses by itself. -/
example (l : List ℕ) (x m n : ℕ) (h1 : x = m ∨ x = n) (h2 : m ≤ n) (h3 : l.length + x = 7) :
    7 ≤ l.length + n := by
  omega

/-! ## A fact about every tree -/

/-! ### R4. `intro e` · goal `∀ e, Q e` → context gains `e`, goal `Q e` -/
example (Q : Ex → Prop) (h : ∀ e, Q e) : ∀ e, Q e := by
  intro e
  exact h e

/-! ### R5. `induction e` · goal list: one goal per constructor, with a hypothesis per subtree
Lean's own names end in `✝` and cannot be typed. `case neg e ih => …` names them for one goal;
`induction e with | num n => … | neg e ih => … | add e f ihe ihf => …` names them all at once. -/
example (Q : Ex → Prop) (hn : ∀ n, Q (.num n)) (hneg : ∀ e, Q e → Q (.neg e))
    (hadd : ∀ e f, Q e → Q f → Q (.add e f)) (e : Ex) : Q e := by
  induction e
  case num n => exact hn n
  case neg e ih => exact hneg e ih
  case add e f ihe ihf => exact hadd e f ihe ihf

/-! ### R6. `List.length_append` · goal: length of `l₁ ++ l₂` → sum of the lengths -/
example {α : Type} (l₁ l₂ : List α) (P : ℕ → Prop) (h : P (l₁.length + l₂.length)) :
    P (l₁ ++ l₂).length := by
  rw [List.length_append]
  exact h

/-! ## What a rearrangement preserves -/

/-! ### R7. `List.Perm.length_eq` · context gains: the lengths are equal -/
example {α : Type} (l₁ l₂ : List α) (G : Prop) (h : l₁.Perm l₂) (g : l₁.length = l₂.length → G) :
    G := by
  have hlen := h.length_eq
  exact g hlen

/-! ### R8. `List.Perm.sum_eq` · context gains: the sums are equal -/
example (l₁ l₂ : List ℕ) (G : Prop) (h : l₁.Perm l₂) (g : l₁.sum = l₂.sum → G) : G := by
  have hsum := h.sum_eq
  exact g hsum

/-! ## Case analysis on the shape -/

/-! ### R9. `rcases e with …` · goal → one goal per constructor; `⟨…⟩` names the arguments
A pattern inside `⟨…⟩` splits that argument too (second example). -/
example (Q : Ex → Prop) (h : ∀ e, Q e) (e : Ex) : Q e := by
  rcases e with n | e1 | ⟨e1, e2⟩
  · exact h (.num n)
  · exact h (.neg e1)
  · exact h (.add e1 e2)

example (Q : Ex → Prop) (h : ∀ e, Q e) (e : Ex) : Q (.neg e) := by
  rcases e with n | (n | e2 | ⟨e2, e3⟩) | ⟨e1, e2⟩
  all_goals exact h _

/-! ### R10. `simp [f] at h` · context: evaluates `h`; a false `h` closes the goal -/
example (e : Ex) (n : ℕ) (G : Prop) (h : (nums (.add (.num n) e)).length = [n, n, n].length)
    (g : (nums e).length = 2 → G) : G := by
  simp [nums] at h
  exact g h

example (n : ℕ) (G : Prop) (h : (nums (.num n)).length = [n, n, n].length) : G := by
  simp [nums] at h

/-! ### R11. `have h1 := H e` · context gains the instance of `H : ∀ e, Q e` at `e` -/
example (Q : Ex → Prop) (G : Prop) (H : ∀ e, Q e) (e : Ex) (g : Q e → G) : G := by
  have h1 := H e
  exact g h1

/-! ### R12. `List.Perm.mem_iff` · context gains: a member of `l₁` is a member of `l₂` -/
example {α : Type} (l₁ l₂ : List α) (x : α) (G : Prop) (h : l₁.Perm l₂) (hx : x ∈ l₁)
    (g : x ∈ l₂ → G) : G := by
  have hw := h.mem_iff.mp hx
  exact g hw

/-! ### R13. `simp at hw` · context: membership in an explicit list → `∨` of equations -/
example (x m n : ℕ) (G : Prop) (hw : x ∈ [m, n]) (g : x = m ∨ x = n → G) : G := by
  simp at hw
  exact g hw

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A lower bound for every expression, by induction: R4, R5, R1, R3 -/
example : ∀ e : Ex, 1 ≤ size e := by
  intro e
  induction e
  case num n => simp [size]
  case neg e ih =>
    simp only [size]
    omega
  case add e f ihe ihf =>
    simp only [size]
    omega

/-! ### W2. An impossible shape: R11, R10, R3
`H` says that every expression contains a number, so this sum has at least three, not two. -/
example (H : ∀ e : Ex, 1 ≤ (nums e).length) (e f : Ex) (n : ℕ) (G : Prop)
    (hlen : (nums (.add (.neg e) (.add (.num n) f))).length = [n, n].length) : G := by
  have h1 := H e
  have h2 := H f
  simp [nums] at hlen
  omega

/-! ### W3. A bound from a rearrangement of two numbers: R8, R12, R13, R3
The first number is at most the larger one, so the second is at least the smaller one. -/
example (x y m n : ℕ) (hmn : m ≤ n) (h : [x, y].Perm [m, n]) : m ≤ y := by
  have hsum := h.sum_eq
  have hw : x ∈ [m, n] := h.mem_iff.mp (by simp)
  simp at hsum hw
  omega

end M295Guide
