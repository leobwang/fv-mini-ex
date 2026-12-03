/- Guide for M257 (Jailed path resolution cannot escape).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
The entries work on a toy operation type `Op` (`push n`, `nop`, `pop`) and on lists of numbers,
NOT on the exercise's `Comp`, `stepJ`, `stepN`, `jailResolve` and `normalize`; every tactic behaves
the same way on both.
Part W: worked combinations on the toy objects.
Assumed: Lean basics (E001–E033). Core Lean only.
-/

namespace M257Guide

/-! ## Toy objects used by the entries (not the exercise's) -/

/-- Three stack operations: push a number, do nothing, pop. -/
inductive Op where
  | push (n : Nat)
  | nop
  | pop

/-- A list doubled and read backwards. -/
def dbl (l : List Nat) : List Nat := (l ++ l).reverse

/-! # Part R · Reference entries -/

/-! ## Induction over a fold -/

/-! ### R1. `induction l generalizing b with` · goal list: `nil` and `cons`; the IH holds for EVERY `b`
Without `generalizing b`, the IH is about the one `b` in the context (second example). -/
example {α β : Type} (P : List α → β → Prop) (hnil : ∀ b, P [] b)
    (hcons : ∀ x xs, (∀ b, P xs b) → ∀ b, P (x :: xs) b) (l : List α) (b : β) : P l b := by
  induction l generalizing b with
  | nil => ?_
  | cons x xs ih => ?_
  exact hnil b
  exact hcons x xs ih b

example {α β : Type} (P : List α → β → Prop) (hnil : ∀ b, P [] b)
    (hcons : ∀ x xs b, P xs b → P (x :: xs) b) (l : List α) (b : β) : P l b := by
  induction l with
  | nil => ?_
  | cons x xs ih => ?_
  exact hnil b
  exact hcons x xs b ih

/-! ### R2. `simp only [List.foldl]` · goal: `foldl` over `x :: xs` → one step, then `foldl` over `xs`
On `[]` it gives the start value: `List.foldl f b [] = b`. -/
example {α β : Type} (f : β → α → β) (b : β) (x : α) (xs : List α) (P : β → Prop)
    (h : P (List.foldl f (f b x) xs)) : P (List.foldl f b (x :: xs)) := by
  simp only [List.foldl]
  exact h

/-! ## Case splits -/

/-! ### R3. `cases o with` · goal list: one goal per constructor of an inductive type -/
example (Q : Op → Prop) (h1 : ∀ n, Q (.push n)) (h2 : Q .nop) (h3 : Q .pop) (o : Op) : Q o := by
  cases o with
  | push n => ?_
  | nop => ?_
  | pop => ?_
  exact h1 n
  exact h2
  exact h3

/-! ### R4. `cases l with` · goal list: the empty list and `x :: xs` -/
example {α : Type} (Q : List α → Prop) (h1 : Q []) (h2 : ∀ x xs, Q (x :: xs)) (l : List α) :
    Q l := by
  cases l with
  | nil => ?_
  | cons x xs => ?_
  exact h1
  exact h2 x xs

/-! ## Lengths and arithmetic -/

/-! ### R5. `simp` · goal: `length` of `::`, `++`, `reverse` → a sum of lengths
`List.length_cons`, `List.length_append`, `List.length_reverse` are simp lemmas. -/
example (x : Nat) (t r : List Nat) (P : Nat → Prop) (h : P (t.length + r.length + 1)) :
    P (x :: t ++ r.reverse).length := by
  simp
  exact h

/-! ### R6. `omega` · closes a linear (in)equality over `Nat` or `Int`; lengths count as unknowns -/
example (a b : Nat) : a < b + a + 1 := by
  omega

/-! ## Instantiating and cleaning up a fact -/

/-! ### R7. `have h := hall 0 []` · context gains the fact at those arguments -/
example (Q : Nat → List Nat → Prop) (hall : ∀ n l, Q n l) : Q 0 [] := by
  have h := hall 0 []
  exact h

/-! ### R8. `simp only [List.nil_append] at h` · context: `[] ++ l` → `l` inside `h` -/
example (l : List Nat) (P : List Nat → Prop) (h : P ([] ++ l)) : P l := by
  simp only [List.nil_append] at h
  exact h

/-! ### R9. `simp only [dbl]` · goal: a defined name → its body -/
example (l : List Nat) (P : List Nat → Prop) (h : P (l ++ l).reverse) : P (dbl l) := by
  simp only [dbl]
  exact h

/-! ## Reversing appended lists -/

/-! ### R10. `List.reverse_append` · `(as ++ bs).reverse = bs.reverse ++ as.reverse` -/
example (as bs : List Nat) (P : List Nat → Prop) (h : P (bs.reverse ++ as.reverse)) :
    P (as ++ bs).reverse := by
  rw [List.reverse_append]
  exact h

/-! ### R11. `List.reverse_reverse` · `as.reverse.reverse = as` -/
example (as : List Nat) (P : List Nat → Prop) (h : P as) : P as.reverse.reverse := by
  rw [List.reverse_reverse]
  exact h

/-! ## Prefixes -/

/-! ### R12. `List.prefix_append` · closes `l₁ <+: l₁ ++ l₂` (`<+:` is "is a prefix of") -/
example (l₁ l₂ : List Nat) : l₁ <+: l₁ ++ l₂ := by
  exact List.prefix_append l₁ l₂

/-! ## Counterexamples -/

/-! ### R13. `refine ⟨a, b, ?_⟩` · goal: `∃ x y, Q x y` → `Q a b` (two witnesses at once) -/
example (Q : Nat → List Nat → Prop) (h : Q 3 [1]) : ∃ n l, Q n l := by
  refine ⟨3, [1], ?_⟩
  exact h

/-! ### R14. `decide` · closes a statement about concrete lists, strings included
It evaluates every definition, `<+:` and `¬` too. It fails on an `∃` and on free variables. -/
example : ¬ ["usr"] <+: ["bin", "usr"] := by
  decide

/-! # Part W · Worked combinations on the toy objects (not the exercise's) -/

/-! ### W1. A fold that pushes onto an accumulator, for EVERY start `s`: R1, R2, then the IH
After one step the start is `x :: (s ++ base)`, which is `(x :: s) ++ base` by computation, so
the IH at `x :: s` closes it with `exact`. -/
example (base : List Nat) (l s : List Nat) :
    l.foldl (fun acc x => x :: acc) (s ++ base) = l.foldl (fun acc x => x :: acc) s ++ base := by
  induction l generalizing s with
  | nil => ?_
  | cons x xs ih => ?_
  rfl
  simp only [List.foldl]
  exact ih (x :: s)

/-! ### W2. An `if` on a length: R4 splits the list, R5 turns the condition into arithmetic, R6
For `[]` the condition is `r.length > r.length`, and `simp` alone settles it. -/
example (r l : List Nat) :
    (if (l ++ r.reverse).length > r.length then l.length else 0) = l.length := by
  cases l with
  | nil => ?_
  | cons x t => ?_
  simp
  simp
  omega

/-! ### W3. A counterexample: R13 picks the witnesses, R14 checks them -/
example : ∃ (a b : List String), ¬ a <+: (b ++ a).tail := by
  refine ⟨["x"], [], ?_⟩
  decide

end M257Guide
