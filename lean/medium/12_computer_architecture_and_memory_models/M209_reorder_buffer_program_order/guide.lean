/- Guide for M209 (A reorder buffer commits in program order).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `g` in an entry is only there to finish the example; it shows what the goal became.
The entries that need a machine use the guide's own toy, NOT the exercise's buffer: a printer that counts
its jobs. `Print` is its step relation and `start` its start state.
Part W: worked combinations on the printer and on plain lists of numbers.
Assumed: Lean basics up to E033, in particular `structure`, `inductive` and `induction … with`.
-/
import Mathlib.Logic.Relation

namespace M209Guide

/-- Toy state: how many jobs were ever added, how many are printed, and the page counts of the others. -/
structure Printer where
  added : Nat
  printed : Nat
  jobs : List Nat

/-- Toy start: nothing added, nothing printed. -/
def start : Printer := { added := 0, printed := 0, jobs := [] }

/-- A job with fewer than 5 pages gets 2 blank pages. -/
def pad (n : Nat) : Nat := if n < 5 then n + 2 else n

/-- Toy steps: add a job of `n` pages, pad all waiting jobs, or print the first waiting job. -/
inductive Print (d : Printer) : Printer → Prop
  | add (n : Nat) : Print d { d with added := d.added + 1, jobs := d.jobs ++ [n] }
  | blank (h : 0 < d.added) : Print d { d with jobs := d.jobs.map pad }
  | take (n : Nat) (more : List Nat) (h : d.jobs = n :: more) :
      Print d { d with printed := d.printed + 1, jobs := more }

/-! # Part R · Reference entries -/

/-! ## Induction over a run -/

/-! ### R1. `induction h with | refl => … | tail _ hs ih => …` · goal list: one goal per rule of the run
`Relation.ReflTransGen r a c`: zero or more `r`-steps lead from `a` to `c`. `refl` is zero steps. `tail`
is a run from `a` to some `b✝`, then one step `hs : r b✝ c✝`. `ih` is the goal, stated for `b✝`. -/
example {α : Type} (r : α → α → Prop) (P : α → Prop) (a c : α) (g₀ : P a)
    (g : ∀ x y, r x y → P x → P y) (h : Relation.ReflTransGen r a c) : P c := by
  induction h with
  | refl => ?_
  | tail _ hs ih => ?_
  · exact g₀
  · exact g _ _ hs ih

/-! ### R2. `cases hs with | add n => … | …` · goal list: one goal per rule of the step relation
The new state `d'` is replaced by the state that the rule builds, and the rule's guard `h` enters the
context. -/
example (P : Printer → Prop) (d d' : Printer) (hs : Print d d')
    (g₁ : ∀ n, P { d with added := d.added + 1, jobs := d.jobs ++ [n] })
    (g₂ : P { d with jobs := d.jobs.map pad })
    (g₃ : ∀ more, P { d with printed := d.printed + 1, jobs := more }) : P d' := by
  cases hs with
  | add n => ?_
  | blank h => ?_
  | take n more h => ?_
  · exact g₁ n
  · exact g₂
  · exact g₃ more

/-! ### R3. `dsimp only` · goal: each field of a written-out state is evaluated -/
example (P : List Nat → Prop) (a b : Nat) (l : List Nat) (g : P l) :
    P { added := a, printed := b, jobs := l : Printer }.jobs := by
  dsimp only
  exact g

/-! With a name in brackets, `dsimp only [d]` also unfolds the definition `d`. -/
example (P : List Nat → Prop) (g : P []) : P start.jobs := by
  dsimp only [start]
  exact g

/-! ## Lists: `map`, `++`, `range` -/

/-! ### R4. `List.map_append` · goal: `map` of `xs ++ ys` → two `map`s -/
example {α β : Type} (f : α → β) (xs ys : List α) (P : List β → Prop)
    (g : P (List.map f xs ++ List.map f ys)) : P (List.map f (xs ++ ys)) := by
  rw [List.map_append]
  exact g

/-! ### R5. `List.map_cons`, `List.map_nil` · goal: `map` of a written-out list → the list of values
`[a]` is short for `a :: []`, so a one-element list needs both. -/
example {α β : Type} (f : α → β) (a : α) (P : List β → Prop) (g : P [f a]) : P (List.map f [a]) := by
  rw [List.map_cons]
  rw [List.map_nil]
  exact g

/-! ### R6. `List.append_assoc` · `xs ++ ys ++ zs = xs ++ (ys ++ zs)` · goal: regroup a `++` -/
example {α : Type} (xs ys zs : List α) (P : List α → Prop) (g : P (xs ++ (ys ++ zs))) :
    P (xs ++ ys ++ zs) := by
  rw [List.append_assoc]
  exact g

/-! Right to left, it brings the first two lists together. -/
example {α : Type} (xs ys zs : List α) (P : List α → Prop) (g : P (xs ++ ys ++ zs)) :
    P (xs ++ (ys ++ zs)) := by
  rw [← List.append_assoc]
  exact g

/-! ### R7. `List.range_succ` · goal: `List.range (n + 1)` → `List.range n ++ [n]` -/
example (n : Nat) (P : List Nat → Prop) (g : P (List.range n ++ [n])) : P (List.range (n + 1)) := by
  rw [List.range_succ]
  exact g

/-! ### R8. `List.map_map` · goal: two `map`s in a row → one `map` of the composition
`g ∘ f` is the function "first `f`, then `g`". -/
example {α β γ : Type} (f : α → β) (k : β → γ) (xs : List α) (P : List γ → Prop)
    (g : P (List.map (k ∘ f) xs)) : P (List.map k (List.map f xs)) := by
  rw [List.map_map]
  exact g

/-! ## Equality of two functions -/

/-! ### R9. `funext x` · goal: `f = k` → `f x = k x`; context gains `x` -/
example {α β : Type} (f k : α → β) (g : ∀ x, f x = k x) : f = k := by
  funext x
  exact g x

/-! ### R10. `Function.comp_apply` · goal: `(k ∘ f) x` → `k (f x)` -/
example {α β γ : Type} (f : α → β) (k : β → γ) (x : α) (P : γ → Prop) (g : P (k (f x))) :
    P ((k ∘ f) x) := by
  rw [Function.comp_apply]
  exact g

/-! ### R11. `unfold f`, then `split` · goal: a definition by `if` → one goal per branch
Each goal has the branch's condition in its context, as `h✝`. -/
example (n : Nat) (P : Nat → Prop) (g₁ : P (n + 2)) (g₂ : P n) : P (pad n) := by
  unfold pad
  split
  · exact g₁
  · exact g₂

/-! ## Using a guard -/

/-! ### R12. `rw [h] at ih` · context: `h`'s left side is replaced inside `ih`; goal unchanged -/
example {α : Type} (xs ys : List α) (P : List α → Prop) (G : Prop) (h : xs = ys) (ih : P xs)
    (g : P ys → G) : G := by
  rw [h] at ih
  exact g ih

/-! ### R13. `List.singleton_append` · goal: `[a] ++ xs` → `a :: xs`
Only for readability: the two sides are equal by computation, so `exact` accepts either form. -/
example {α : Type} (a : α) (xs : List α) (P : List α → Prop) (g : P (a :: xs)) : P ([a] ++ xs) := by
  rw [List.singleton_append]
  exact g

/-! ## Ranges that need not start at 0 -/

/-! ### R14. `List.range_eq_range'` · `List.range n` → `List.range' 0 n`
`List.range' s n` is the list `s, s + 1, …` of `n` numbers. -/
example (n : Nat) (P : List Nat → Prop) (g : P (List.range' 0 n)) : P (List.range n) := by
  rw [List.range_eq_range']
  exact g

/-! ### R15. `obtain ⟨k, hk, h1, h2⟩ := List.range'_eq_append_iff.mp h` · context: a range that is
`xs ++ ys` → `xs` and `ys` are ranges themselves. If `h` has the range on the right, use `h.symm`. -/
example (s n : Nat) (xs ys : List Nat) (G : Prop) (h : List.range' s n = xs ++ ys)
    (g : ∀ k, k ≤ n → xs = List.range' s k → G) : G := by
  obtain ⟨k, hk, h1, h2⟩ := List.range'_eq_append_iff.mp h
  exact g k hk h1

/-! ### R16. `List.length_range'` · goal: the length of `List.range' s n` → `n` -/
example (s n : Nat) (P : Nat → Prop) (g : P n) : P (List.range' s n).length := by
  rw [List.length_range']
  exact g

/-! ## Building a run -/

/-! ### R17. `refine ⟨w, ?_, by simp, by simp⟩` · goal: `∃ d, R d ∧ …memberships…` → `R w`
`w` is the witness. Each `by simp` finds an element in a written-out list; `?_` is what is left. -/
example (R : Printer → Prop) (g : R { added := 3, printed := 1, jobs := [8, 6] }) :
    ∃ d, R d ∧ 6 ∈ d.jobs ∧ 8 ∈ d.jobs := by
  refine ⟨{ added := 3, printed := 1, jobs := [8, 6] }, ?_, by simp, by simp⟩
  exact g

/-! ### R18. `refine .head h ?_` · goal: a run from `a` → a run from `b`, where `h : r a b` is a step -/
example {α : Type} (r : α → α → Prop) (a b c : α) (h : r a b) (g : Relation.ReflTransGen r b c) :
    Relation.ReflTransGen r a c := by
  refine .head h ?_
  exact g

/-! ### R19. `refine .blank ?_` · goal: a step → the guard of the rule you chose
In one go: `.blank (by simp)`. A rule with a number as argument gets it first: `.add 3`. -/
example (l : List Nat) : Print { added := 1, printed := 0, jobs := l }
    { added := 1, printed := 0, jobs := l.map pad } := by
  refine .blank ?_
  simp

/-! ### R20. `exact .refl` · closes a run from a state to itself (zero steps) -/
example {α : Type} (r : α → α → Prop) (a : α) : Relation.ReflTransGen r a a := by
  exact .refl

/-! # Part W · Worked combinations (the printer and plain numbers, not the exercise's buffer) -/

/-! ### W1. An invariant of every run: printed jobs plus waiting jobs = added jobs. R1, R2, R3, then
`add` and `blank` rewrite the goal, and `take` uses its guard in `ih` (R12). -/
example (d : Printer) (h : Relation.ReflTransGen Print start d) :
    d.printed + d.jobs.length = d.added := by
  induction h with
  | refl => rfl
  | tail _ hs ih =>
    cases hs with
    | add n =>
      dsimp only
      rw [List.length_append, ← Nat.add_assoc, ih, List.length_singleton]
    | blank h =>
      dsimp only
      rw [List.length_map]
      exact ih
    | take n more h =>
      dsimp only
      rw [h, List.length_cons] at ih
      omega

/-! The goal of case `add`, one rewrite at a time (`x`, `l`, `m` for the three fields). -/
example (x m n : Nat) (l : List Nat) (ih : x + l.length = m) : x + (l ++ [n]).length = m + 1 := by
  rw [List.length_append]
  rw [← Nat.add_assoc]
  rw [ih]
  rw [List.length_singleton]

/-! ### W2. Padding does not change whether a page count is even: R8, then an equation of functions
proved with R9, R10, R11. `rem2 n` is the remainder of `n` by 2. -/
def rem2 (n : Nat) : Nat := n % 2
example (xs : List Nat) : List.map rem2 (List.map pad xs) = List.map rem2 xs := by
  have hr : rem2 ∘ pad = rem2 := by
    funext n
    rw [Function.comp_apply]
    unfold pad
    split
    · exact Nat.add_mod_right n 2
    · rfl
  rw [List.map_map]
  rw [hr]

/-! The proof of `hr` alone, so that its states show. -/
example : rem2 ∘ pad = rem2 := by
  funext n
  rw [Function.comp_apply]
  unfold pad
  split
  · exact Nat.add_mod_right n 2
  · rfl

/-! ### W3. The front part of `5, 6, 7, …` is not longer than the whole: R15, R16 -/
example (n : Nat) (xs ys : List Nat) (h : xs ++ ys = List.range' 5 n) : xs.length ≤ n := by
  obtain ⟨k, hk, h1, h2⟩ := List.range'_eq_append_iff.mp h.symm
  rw [h1]
  rw [List.length_range']
  exact hk

/-! ### W4. Some run leaves a padded job waiting: R17, then R18 with R19 and R3 for each step, R20 -/
example : ∃ d, Relation.ReflTransGen Print start d ∧ 5 ∈ d.jobs := by
  refine ⟨{ added := 1, printed := 0, jobs := [5] }, ?_, by simp⟩
  refine .head (.add 3) ?_
  dsimp only [start]
  refine .head (.blank (by simp)) ?_
  dsimp only
  exact .refl

end M209Guide
