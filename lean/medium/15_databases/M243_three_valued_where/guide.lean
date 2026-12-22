/- Guide for M243 (Three-valued logic collapses to Boolean logic without NULLs).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis such as `k` or `h0` in an entry is only there to finish the example; it shows what the goal
became.
Some entries use a toy syntax `Src` (expressions for sets of integers) with its meaning `den`, and toy
lamps (`Lamp`, `relay`, `wire`), NOT the exercise's conditions and truth values; every tactic behaves
the same on both.
Part W: worked combinations on the toy objects and on numbers.
Assumed: Lean basics.
-/
import Mathlib

namespace M243Guide

/-! ## Toy objects used by the entries (not the exercise's) -/

/-- Toy expressions for sets of integers: a given set, "remove what `p` accepts", "common elements". -/
inductive Src
  | base (A : Set ℤ)
  | drop (p : ℤ → Bool) (e : Src)
  | both (e₁ e₂ : Src)

/-- The set of integers an expression stands for: one arm per constructor. -/
def den : Src → Set ℤ
  | .base A => A
  | .drop p e => {x | x ∈ den e ∧ p x = false}
  | .both e₁ e₂ => den e₁ ∩ den e₂

/-- The number of nodes of an expression, not counting `both`. -/
def size : Src → ℕ
  | .base _ => 1
  | .drop _ e => size e + 1
  | .both e₁ e₂ => size e₁ + size e₂

/-- The same expression with the two sides of every `both` exchanged. -/
def mirror : Src → Src
  | .base A => .base A
  | .drop p e => .drop p (mirror e)
  | .both e₁ e₂ => .both (mirror e₂) (mirror e₁)

/-- The three states of a lamp. `deriving DecidableEq` lets Lean compute whether two states are equal. -/
inductive Lamp | on | off | broken
  deriving DecidableEq

/-- A relay with an optional delay passes the lamp's state on, with or without the delay. -/
def relay : Option ℕ → Lamp → Lamp
  | none, l => l
  | some _, l => l

/-- Two lamps on one wire: broken if one of them is, on if both are. -/
def wire : Lamp → Lamp → Lamp
  | .broken, _ => .broken
  | _, .broken => .broken
  | .on, .on => .on
  | _, _ => .off

/-! # Part R · Reference entries -/

/-! ## Induction on syntax -/

/-! ### R1. `induction e with | base A => … | drop p e ih => … | both e₁ e₂ ih₁ ih₂ => …` · goal list:
one goal per constructor; the context gains one IH per argument that is itself a `Src` -/
example (P : Src → Prop) (hb : ∀ A, P (.base A)) (hd : ∀ p e, P e → P (.drop p e))
    (hc : ∀ e₁ e₂, P e₁ → P e₂ → P (.both e₁ e₂)) (e : Src) : P e := by
  induction e with
    | base A => ?_
    | drop p e ih => ?_
    | both e₁ e₂ ih₁ ih₂ => ?_
  exact hb A
  exact hd p e ih
  exact hc e₁ e₂ ih₁ ih₂

/-! ### R2. `simp only [f]` · goal: `f` of a constructor → the right side of that arm
`den e₁` stays as it is when `e₁` is a variable: no arm applies yet. -/
example (e₁ e₂ : Src) (P : Set ℤ → Prop) (k : P (den e₁ ∩ den e₂)) : P (den (.both e₁ e₂)) := by
  simp only [den]
  exact k

/-! ## Case splits -/

/-! ### R3. `cases hx : f i with | none => … | some a => …` · goal list: `f i` → `none`, `f i` → `some a`
The context gains `hx`, the equation that says which case you are in. -/
example {ι α : Type} (f : ι → Option α) (i : ι) (P : Option α → Prop) (h0 : f i = none → P none)
    (h1 : ∀ a, f i = some a → P (some a)) : P (f i) := by
  cases hx : f i with
    | none => ?_
    | some a => ?_
  exact h0 hx
  exact h1 a hx

/-! ### R4. `exact absurd hx (h i)` · closes ANY goal when `hx : A` and `h i : ¬A`
`f i ≠ none` is `¬(f i = none)`. -/
example {ι α : Type} (f : ι → Option α) (h : ∀ i, f i ≠ none) (i : ι) (hx : f i = none) (G : Prop) :
    G := by
  exact absurd hx (h i)

/-! ### R5. `rfl` · closes an equation whose two sides compute to the same term
A function defined by cases computes once it sees a constructor. `o.getD d` is the value inside `o`, or
`d` if `o` is `none`. The variables `n`, `l`, `d` do not matter. -/
example (n d : ℕ) (l : Lamp) : relay (some n) l = relay (some ((some n).getD d)) l := by
  rfl

/-! ### R6. `cases f x` (no name) · goal list: one goal per value; EVERY copy of `f x` is replaced
`f x` can be any term whose type has finitely many constructors, here `Bool`. -/
example {α : Type} (f : α → Bool) (x : α) (P : Bool → Bool → Prop) (h0 : P false false)
    (h1 : P true true) : P (f x) (f x) := by
  cases f x
  exact h0
  exact h1

/-! ## Rewriting with an induction hypothesis and with your own lemma -/

/-! ### R7. `rw [ih₁, ih₂]` · goal: the left side of each hypothesis → its right side -/
example {α β : Type} (f g : α → β) (op : β → β → β) (s t : α) (P : β → Prop) (ih₁ : f s = g s)
    (ih₂ : f t = g t) (k : P (op (g s) (g t))) : P (op (f s) (f t)) := by
  rw [ih₁, ih₂]
  exact k

/-! ### R8. `rw [L]` with `L : ∀ a b, …` · goal: `rw` finds `a` and `b` by itself, whatever they are
Here `L` says that `j` carries the operation `m` on `α` to the operation `op` on `β`. -/
example {α β : Type} (j : α → β) (m : α → α → α) (op : β → β → β)
    (L : ∀ a b, op (j a) (j b) = j (m a b)) (s t : α) (P : β → Prop) (k : P (j (m s t))) :
    P (op (j s) (j t)) := by
  rw [L]
  exact k

/-! ## Two filters of the same list -/

/-! ### R9. `List.filter_congr` · `(∀ x ∈ l, p x = q x) → l.filter p = l.filter q` · goal: → a `∀` -/
example {α : Type} (l : List α) (p q : α → Bool) (k : ∀ x ∈ l, p x = q x) :
    l.filter p = l.filter q := by
  apply List.filter_congr
  exact k

/-! ### R10. `intro x hx` · goal `∀ x ∈ l, Q x` → context gains `x` and `hx : x ∈ l`, goal `Q x` -/
example {α : Type} (l : List α) (Q : α → Prop) (k : ∀ x, Q x) : ∀ x ∈ l, Q x := by
  intro x hx
  exact k x

/-! ### R11. `rw [L x (h x hx)]` · goal: rewrite with an equation that has a hypothesis
`L x` needs a proof of `A x`. `h` gives one for every element of `l`, so `h x hx` is that proof. -/
example {α β : Type} (l : List α) (A : α → Prop) (f g : α → β) (L : ∀ x, A x → f x = g x)
    (h : ∀ x ∈ l, A x) (x : α) (hx : x ∈ l) (P : β → Prop) (k : P (g x)) : P (f x) := by
  rw [L x (h x hx)]
  exact k

/-! ## An existence statement -/

/-! ### R12. `refine ⟨a, b, ?_⟩` · goal: `∃ x y, Q x y` → `Q a b`, for the two witnesses you choose -/
example {α β : Type} (Q : α → β → Prop) (a : α) (b : β) (k : Q a b) : ∃ x y, Q x y := by
  refine ⟨a, b, ?_⟩
  exact k

/-! ### R13. `decide` · closes a decidable goal that contains no variables, by evaluating it -/
example : wire .on .broken ≠ .on := by
  decide

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A law about a finite table: R6 for each variable, then R5 in all 3 × 3 goals
In one line: `cases l <;> cases m <;> rfl` -/
example (l m : Lamp) : wire l m = wire m l := by
  cases l
  all_goals cases m
  all_goals rfl

/-! ### W2. Induction on syntax: R1, then R2 → R7 → R8 with the library's `Nat.add_comm` as the lemma
`rw` closes a goal by itself when the two sides have become the same. -/
example (e : Src) : size (mirror e) = size e := by
  induction e with
  | base A => rfl
  | drop p e ih =>
    simp only [mirror, size]
    rw [ih]
  | both e₁ e₂ ih₁ ih₂ =>
    simp only [mirror, size]
    rw [ih₁, ih₂]
    rw [Nat.add_comm]

/-! ### W3. A value that is never `none`: R3, then R4 and R5 -/
example (f : ℕ → Option ℕ) (h : ∀ i, f i ≠ none) (i : ℕ) : some ((f i).getD 7) = f i := by
  cases hx : f i with
    | none => ?_
    | some a => ?_
  exact absurd hx (h i)
  rfl

/-! ### W4. Two filters that agree on this list only: R9, R10, R11
The library's `Nat.sub_one_add_one : n ≠ 0 → n - 1 + 1 = n` needs a proof of `n ≠ 0`. -/
example (l : List ℕ) (h : ∀ n ∈ l, n ≠ 0) :
    l.filter (fun n => n - 1 + 1 = 5) = l.filter (fun n => n = 5) := by
  apply List.filter_congr
  intro n hn
  rw [Nat.sub_one_add_one (h n hn)]

/-! ### W5. A counterexample with a function as one of the witnesses: R12, R13 -/
example : ∃ (f : ℕ → Lamp) (n : ℕ), wire (f n) (f (n + 1)) ≠ f n := by
  refine ⟨fun n => if n = 0 then .on else .off, 0, ?_⟩
  decide

end M243Guide
