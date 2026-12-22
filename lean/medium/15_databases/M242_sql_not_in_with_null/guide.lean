/- Guide for M242 (NOT IN with a NULL in the subquery returns no rows).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis such as `k` or `hP` in an entry is only there to finish the example; it shows what the
goal became.
The entries on datatypes use lamps with three states and a sum of a list, NOT the exercise's truth
values and NOT IN; every tactic behaves the same on both.
Part W: worked combinations on the same toy objects.
Assumed: Lean basics.
-/
import Mathlib

namespace M242Guide

/-! ## Toy objects used by the entries (not the exercise's) -/

/-- The three states of a lamp. `deriving DecidableEq` lets Lean compute whether two states are equal. -/
inductive Lamp | on | off | broken
  deriving DecidableEq

/-- Repairing a broken lamp leaves it switched off. -/
def repair : Lamp → Lamp
  | .broken => .off
  | l => l

/-- Two lamps on one wire: broken if one of them is, on if both are. -/
def wire : Lamp → Lamp → Lamp
  | .broken, _ => .broken
  | _, .broken => .broken
  | .on, .on => .on
  | _, _ => .off

/-- A lamp driven by a `Bool`. -/
def light : Bool → Lamp
  | true => .on
  | false => .off

/-- A lamp fed by an optional power value: it is never on. -/
def power : Option ℕ → Lamp
  | none => .broken
  | some _ => .off

/-- The sum of a list. -/
def total : List ℕ → ℕ
  | [] => 0
  | n :: l => n + total l

/-! # Part R · Reference entries -/

/-! ## A table of truth values -/

/-! ### R1. `simp only [f]` · goal: `f` applied to a constructor → the matching line of its definition
`total` splits on its list, so `total (n :: l)` unfolds and `total l`, with `l` a variable, stays. -/
example (n : ℕ) (l : List ℕ) (P : ℕ → Prop) (k : P (n + total l)) : P (total (n :: l)) := by
  simp only [total]
  exact k

/-! ### R2. `cases f x` (a compound term of an inductive type) · goal list: one goal per constructor
Every copy of `f x` in the goal is replaced. The context does not change. -/
example {α : Type} (f : α → Lamp) (x : α) (P : Lamp → Prop) (h1 : P .on) (h2 : P .off)
    (h3 : P .broken) : P (f x) := by
  cases f x
  exact h1
  exact h2
  exact h3

/-! ### R3. `decide` · closes a decidable goal that contains no variables, by evaluating it -/
example : repair (wire .off .broken) = .on ↔ Lamp.off = .on ∧ Lamp.broken = .on := by
  decide

/-! ## Induction on a list, with a membership fact in the context -/

/-! ### R4. `induction l with | nil => … | cons b l ih => …` · goal list and context
The hypothesis `h : a ∈ l` mentions `l`, so Lean carries it along: it appears in both goals, and
`ih` is an implication that asks for `a ∈ l`. In your proof, put tactics where the entry has `?_`. -/
example {α : Type} (a : α) (P : List α → Prop) (h0 : a ∈ [] → P [])
    (h1 : ∀ b l, (a ∈ l → P l) → a ∈ b :: l → P (b :: l)) (l : List α) (h : a ∈ l) : P l := by
  induction l with
    | nil => ?_
    | cons b l ih => ?_
  exact h0 h
  exact h1 b l ih h

/-! ### R5. `cases h` with `h : a ∈ []` · closes the goal: nothing is a member of the empty list -/
example {α : Type} (a : α) (G : Prop) (h : a ∈ []) : G := by
  cases h

/-! ### R6. `intro h` on `a ≠ b` · goal `a ≠ b` → context gains `h : a = b`, goal `False`
`a ≠ b` is short for `a = b → False`. -/
example {α : Type} (a b : α) (k : a = b → False) : a ≠ b := by
  intro h
  exact k h

/-! ### R7. `rw [e] at h`, then `obtain ⟨h1, h2⟩ := h` · context: `h : A` → `h1 : B` and `h2 : C`
`e : A ↔ B ∧ C` may be a lemma you proved. `rw` works with `↔` as it does with `=`. -/
example (A B C G : Prop) (e : A ↔ B ∧ C) (h : A) (k : B → C → G) : G := by
  rw [e] at h
  obtain ⟨h1, h2⟩ := h
  exact k h1 h2

/-! ### R8. `rcases List.mem_cons.mp h with rfl | h'` · goal list: `a` is the head, or it is in the tail
The lemma is `a ∈ b :: l ↔ a = b ∨ a ∈ l`, and `.mp` is its left-to-right direction. `rfl` uses the
equation `a = b` at once: one of the two names disappears. -/
example {α : Type} (a b : α) (l : List α) (P : α → Prop) (k1 : P a) (k2 : a ∈ l → P b)
    (h : a ∈ b :: l) : P b := by
  rcases List.mem_cons.mp h with rfl | h'
  exact k1
  exact k2 h'

/-! ### R9. `cases h` with `h` an equation between two different constructors · closes the goal
Lean computes both sides first. `power o` computes only after `cases o` shows it a constructor. -/
example (o : Option ℕ) (h : power o = .on) : False := by
  cases o
  cases h
  cases h

/-! ## An empty filter -/

/-! ### R10. `List.filter_eq_nil_iff` · `l.filter p = [] ↔ ∀ a ∈ l, ¬p a = true` · goal: `… = []` → a `∀` -/
example {α : Type} (l : List α) (p : α → Bool) (k : ∀ a ∈ l, ¬p a = true) : l.filter p = [] := by
  rw [List.filter_eq_nil_iff]
  exact k

/-! ### R11. `intro x hx` · goal `∀ a ∈ l, Q a` → context gains `x` and `hx : x ∈ l`, goal `Q x` -/
example {α : Type} (l : List α) (Q : α → Prop) (k : ∀ a, Q a) : ∀ a ∈ l, Q a := by
  intro x hx
  exact k x

/-! ### R12. `decide_eq_true_eq` · `(decide p = true) = p` · goal: the `Bool` test → the proposition
A filter's test returns a `Bool`. If you write a proposition there, Lean wraps it in `decide (…)`. -/
example (p : Prop) [Decidable p] (P : Prop → Prop) (k : P p) : P (decide p = true) := by
  rw [decide_eq_true_eq]
  exact k

/-! ## Rewriting to the same statement on both sides -/

/-! ### R13. `cases h : e` · goal list and context: like R2, and `h` records which value `e` had
Without the `h :`, the goals forget that `false` was the value of `m == n`. -/
example (m n : ℤ) (P : Bool → Prop) (k0 : (m == n) = false → P false)
    (k1 : (m == n) = true → P true) : P (m == n) := by
  cases h : m == n
  exact k0 h
  exact k1 h

/-! ### R14. `simp at h`, `simp [f, h]`, or both at once with `simp_all [f]`
`simp at h` turns the `Bool` fact into a statement about `m` and `n`. `simp [f, h]` computes `f`
and uses `h`. `simp_all [f]` simplifies all hypotheses and the goal, using each in the others. -/
example (m n : ℤ) (h : (m == n) = false) : light false = .on ↔ m = n := by
  simp at h
  simp [light, h]

example (m n : ℤ) (h : (m == n) = false) : light false = .on ↔ m = n := by
  simp_all [light]

/-! ### R15. `List.map_cons` · `(a :: l).map f = f a :: l.map f` · goal: `map` moves inside, `::` out -/
example {α β : Type} (f : α → β) (a : α) (l : List α) (P : List β → Prop)
    (k : P (f a :: l.map f)) : P ((a :: l).map f) := by
  rw [List.map_cons]
  exact k

/-! ### R16. `rw` with `↔` facts on a goal `A ↔ B` · goal: one side at a time, until both agree
`rw` tries `rfl` after its last step, so the goal closes as soon as the two sides are the same. The
last lemma is `not_or : ¬(p ∨ q) ↔ ¬p ∧ ¬q`, and it also applies to `a ∉ …`, which is `¬(a ∈ …)`. -/
example {α : Type} (a b : α) (l : List α) (A B : Prop) (e : A ↔ a ≠ b ∧ B) (ih : B ↔ a ∉ l) :
    A ↔ a ∉ b :: l := by
  rw [e]
  rw [ih]
  rw [List.mem_cons]
  rw [not_or]

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A fact about a table, for lamps that are not variables: R2 twice, then R3 -/
example (f g : ℕ → Lamp) (n : ℕ) : repair (wire (f n) (g n)) ≠ .broken := by
  cases f n <;> cases g n <;> decide

/-! ### W2. Induction with a membership fact: R4, R5, R8, R1
In the last goal `ih h'` is the fact about the tail. `omega` does the arithmetic. -/
example (n : ℕ) (l : List ℕ) (h : n ∈ l) : n ≤ total l := by
  induction l with
  | nil => cases h
  | cons m l ih =>
    simp only [total]
    rcases List.mem_cons.mp h with rfl | h'
    · omega
    · have := ih h'
      omega

/-! ### W3. An equivalence by induction, closed by `rw` alone: R4, R14, R1, R16
`List.forall_mem_cons` says `(∀ x ∈ a :: l, p x) ↔ p a ∧ ∀ x ∈ l, p x`. -/
example (l : List ℕ) : total l = 0 ↔ ∀ n ∈ l, n = 0 := by
  induction l with
  | nil => simp [total]
  | cons m l ih => rw [total, Nat.add_eq_zero_iff, ih, List.forall_mem_cons]

/-! ### W4. An empty filter: R10, R11, R12, then a library fact -/
example (l : List ℕ) : l.filter (fun n => n < 0) = [] := by
  rw [List.filter_eq_nil_iff]
  intro n hn
  rw [decide_eq_true_eq]
  exact Nat.not_lt_zero n

/-! ### W5. A test on two integers: R13, then R14 in both goals -/
example (m n : ℤ) : light (m == n) = .on ↔ m = n := by
  cases h : m == n <;> simp_all [light]

end M242Guide
