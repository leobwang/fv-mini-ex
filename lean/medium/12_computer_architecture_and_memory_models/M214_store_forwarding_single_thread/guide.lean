/- Guide for M214 (Store-to-load forwarding is invisible to one thread).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis named `g`, `g₁`, `g₂`, … in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on the guide's own toys, NOT the exercise's machines:
  * a running total (`total`) and the last even number of a list (`lastEven`), for the first theorem;
  * a hand crank whose turns are counted (`Crank`, `Turn`, `Count`, `Inc`), for the second.
Assumed: Lean basics up to E033, in particular `structure`, `inductive`, `induction` and `cases`.
-/
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Relation

namespace M214Guide

/-- Toy: add the numbers of `xs` to `start`, one after the other. -/
def total (start : Nat) (xs : List Nat) : Nat := xs.foldl (fun t x => t + x) start

/-- Toy: the last even number in `xs`; if there is none, `d`. -/
def lastEven (d : Nat) (xs : List Nat) : Nat :=
  match xs.reverse.find? (fun n => n % 2 == 0) with
  | some n => n
  | none => d

/-- Toy machine: a crank. `turns` counts full turns; `down` says that the handle is at the bottom. -/
structure Crank where
  turns : Nat
  down : Bool

/-- Toy steps: push the handle down, or pull it up, which completes a turn. -/
inductive Turn (c : Crank) : Crank → Prop
  | push (h : c.down = false) : Turn c { c with down := true }
  | pull (h : c.down = true) : Turn c { turns := c.turns + 1, down := false }

/-- Toy: the simpler machine, a counter whose only step adds 1. -/
structure Count where
  n : Nat

inductive Inc (k : Count) : Count → Prop
  | one : Inc k { n := k.n + 1 }

/-- Toy: the counter that a crank stands for. -/
def shown (c : Crank) : Count := { n := c.turns }

/-! # Part R · Reference entries -/

/-! ## Induction on a list, when another value changes too -/

/-! ### R1. `induction xs generalizing a with | nil => … | cons x xs ih => …` · goal list: two goals
Because of `generalizing a`, `ih` holds for EVERY `a`. Without it, `ih` holds only for the `a` of the goal. -/
example {α β : Type} (Q : α → List β → Prop) (a : α) (xs : List β) (g₁ : ∀ a, Q a [])
    (g₂ : ∀ a x xs, (∀ a, Q a xs) → Q a (x :: xs)) : Q a xs := by
  induction xs generalizing a with
  | nil => ?_
  | cons x xs ih => ?_
  · exact g₁ a
  · exact g₂ a x xs ih

/-! ### R2. `change T` · goal → `T`, if the two are equal by computation
A `foldl` over `x :: xs` takes `x` in first and goes on with `xs`: that is computation. -/
example (a x : Nat) (xs : List Nat) (P : Nat → Prop) (g : P (total (a + x) xs)) :
    P (total a (x :: xs)) := by
  change P (total (a + x) xs)
  exact g

/-! ### R3. `rw [← ih]` with `ih : ∀ a, f a = k a` · goal: `k` of something → `f` of the same thing
Lean finds out from the goal which `a` to use. -/
example {α β : Type} (f k : α → β) (b : α) (P : β → Prop) (ih : ∀ a, f a = k a) (g : P (f b)) :
    P (k b) := by
  rw [← ih]
  exact g

/-! ## A search in a reversed list -/

/-! ### R4. `unfold f` · goal: every `f …` → its body -/
example (d : Nat) (xs : List Nat) (P : Nat → Prop)
    (g : P (match xs.reverse.find? (fun n => n % 2 == 0) with | some n => n | none => d)) :
    P (lastEven d xs) := by
  unfold lastEven
  exact g

/-! ### R5. `List.reverse_cons` · goal: `(x :: xs).reverse` → `xs.reverse ++ [x]` -/
example {α : Type} (x : α) (xs : List α) (P : List α → Prop) (g : P (xs.reverse ++ [x])) :
    P (x :: xs).reverse := by
  rw [List.reverse_cons]
  exact g

/-! ### R6. `List.find?_append` · goal: search in `xs ++ ys` → search in `xs`, or else in `ys`
`o.or o'` is `o` if `o` is `some …`, and `o'` if `o` is `none`. -/
example {α : Type} (p : α → Bool) (xs ys : List α) (P : Option α → Prop)
    (g : P ((xs.find? p).or (ys.find? p))) : P ((xs ++ ys).find? p) := by
  rw [List.find?_append]
  exact g

/-! ### R7. `cases t with | some x => … | none => …` · goal → two goals, for a term `t : Option α`
Every copy of `t` in the goal is replaced: by `some x` in the first goal, by `none` in the second. -/
example {α : Type} (p : α → Bool) (xs : List α) (P : Option α → Prop) (g₁ : ∀ x, P (some x))
    (g₂ : P none) : P (xs.find? p) := by
  cases xs.find? p with
  | some x => ?_
  | none => ?_
  · exact g₁ x
  · exact g₂

/-! ### R8. `rfl` · closes `a = b` if both sides compute to the same thing
Here `(some x).or o` computes to `some x`, and each `match` then takes its `some` line. -/
example (x a b : Nat) (o : Option Nat) :
    (match (some x).or o with | some n => n | none => a) =
      (match some x with | some n => n | none => b) := by
  rfl

/-! ### R9. `by_cases h : p` · goal → the same goal twice, with `h : p`, then with `h : ¬p` -/
example (p G : Prop) (g₁ : p → G) (g₂ : ¬p → G) : G := by
  by_cases h : p
  · exact g₁ h
  · exact g₂ h

/-! ### R10. `simp [h]` on a search in a one-element list · goal: → `some x` or `none`, as `h` says -/
example (x k : Nat) (P : Option Nat → Prop) (h : x = k) (g : P (some k)) :
    P (List.find? (fun n => n == k) [x]) := by
  simp [h]
  exact g
example (x k : Nat) (P : Option Nat → Prop) (h : ¬x = k) (g : P none) :
    P (List.find? (fun n => n == k) [x]) := by
  simp [h]
  exact g

/-! ### R11. `simp [h]` on an updated function · goal: `f` updated at `a` to `v`, read at `b`
Read at `a` itself it is `v`. Read elsewhere it is `f b`, but `simp` wants the fact as `b ≠ a`: turn an
`h : ¬a = b` around with `Ne.symm h`. -/
example (f : Nat → Nat) (a v : Nat) (P : Nat → Prop) (g : P v) : P (Function.update f a v a) := by
  simp
  exact g
example (f : Nat → Nat) (a b v : Nat) (P : Nat → Prop) (h : ¬a = b) (g : P (f b)) :
    P (Function.update f a v b) := by
  simp [Ne.symm h]
  exact g

/-! ## A run of one machine from a run of another -/

/-! ### R12. `induction hrun with | refl => … | tail _ hs ih => …` · goal list: one goal per rule of the run
`Relation.ReflTransGen r a c`: zero or more `r`-steps lead from `a` to `c`. `refl` is zero steps. `tail`
is a run from `a` to some `b✝`, then one step `hs : r b✝ c✝`. `ih` is the goal, stated for `b✝`. -/
example {α : Type} (r : α → α → Prop) (Q : α → Prop) (a c : α) (g₁ : Q a)
    (g₂ : ∀ x y, r x y → Q x → Q y) (hrun : Relation.ReflTransGen r a c) : Q c := by
  induction hrun with
  | refl => ?_
  | tail _ hs ih => ?_
  · exact g₁
  · exact g₂ _ _ hs ih

/-! ### R13. `exact .refl` · closes a run from a state to itself (zero steps)
The two states only have to be equal by computation. -/
example : Relation.ReflTransGen Inc { n := 0 } (shown { turns := 0, down := false }) := by
  exact .refl

/-! ### R14. `cases hs with | push h => … | pull h => …` · goal list: one goal per rule of the step
The new state `c'` is replaced by the state that the rule builds, and the rule's guard `h` enters the
context. A rule's own arguments are named before `h`. -/
example (Q : Crank → Prop) (c c' : Crank) (hs : Turn c c') (g₁ : Q { c with down := true })
    (g₂ : Q { turns := c.turns + 1, down := false }) : Q c' := by
  cases hs with
  | push h => ?_
  | pull h => ?_
  · exact g₁
  · exact g₂

/-! ### R15. `refine ih.tail ?_` · goal: a run from `a` to `c` → one step from `b` to `c`
`ih` is a run from `a` to `b`. The lemma is
`Relation.ReflTransGen.tail : ReflTransGen r a b → r b c → ReflTransGen r a c`. -/
example {α : Type} (r : α → α → Prop) (a b c : α) (ih : Relation.ReflTransGen r a b) (g : r b c) :
    Relation.ReflTransGen r a c := by
  refine ih.tail ?_
  exact g

/-! ### R16. `dsimp only [d]` · goal: `d` is unfolded, and the fields of a written-out state are evaluated -/
example (P : Count → Prop) (t : Nat) (g : P { n := t }) : P (shown { turns := t, down := true }) := by
  dsimp only [shown]
  exact g

/-! With `at ih ⊢` it does this in the hypothesis `ih` and in the goal. -/
example (P Q : Count → Prop) (c : Crank) (ih : P (shown c)) (g : P { n := c.turns } → Q { n := c.turns }) :
    Q (shown c) := by
  dsimp only [shown] at ih ⊢
  exact g ih

/-! ### R17. `List.foldl_append` · goal: `foldl` over `xs ++ ys` → over `xs`, then from there over `ys` -/
example {α β : Type} (f : β → α → β) (b : β) (xs ys : List α) (P : β → Prop)
    (g : P (ys.foldl f (xs.foldl f b))) : P ((xs ++ ys).foldl f b) := by
  rw [List.foldl_append]
  exact g

/-! ### R18. `List.foldl_cons`, `List.foldl_nil` · goal: `foldl` over a written-out list → its value
`[x]` is short for `x :: []`, so a one-element list needs both. -/
example {α β : Type} (f : β → α → β) (b : β) (x : α) (P : β → Prop) (g : P (f b x)) :
    P ([x].foldl f b) := by
  rw [List.foldl_cons]
  rw [List.foldl_nil]
  exact g

/-! ### R19. `exact .pull h` · closes a step: name the rule, give its arguments, then its guard -/
example (c : Crank) (h : c.down = true) : Turn c { turns := c.turns + 1, down := false } := by
  exact .pull h

/-! ### R20. `rw [h] at ih` · context: `h`'s left side is replaced inside `ih`; goal unchanged -/
example {α : Type} (xs ys : List α) (P : List α → Prop) (G : Prop) (h : xs = ys) (ih : P xs)
    (g : P ys → G) : G := by
  rw [h] at ih
  exact g ih

/-! # Part W · Worked combinations (the toys, not the exercise's machines) -/

/-! ### W1. A running total is the start plus the sum: R1, R2, R3 -/
example (a : Nat) (xs : List Nat) : a + xs.sum = total a xs := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    change a + (x :: xs).sum = total (a + x) xs
    rw [← ih]
    rw [List.sum_cons]
    rw [Nat.add_assoc]

/-! Case `cons` alone, one step at a time. -/
example (a x : Nat) (xs : List Nat) (ih : ∀ a, a + xs.sum = total a xs) :
    a + (x :: xs).sum = total a (x :: xs) := by
  change a + (x :: xs).sum = total (a + x) xs
  rw [← ih]
  rw [List.sum_cons]
  rw [Nat.add_assoc]

/-! ### W2. The first number matters only if no later one is even: R4, R5, R6, R7, then R8 or R9, R10 -/
example (d x : Nat) (xs : List Nat) :
    lastEven d (x :: xs) = lastEven (if x % 2 = 0 then x else d) xs := by
  unfold lastEven
  rw [List.reverse_cons]
  rw [List.find?_append]
  cases xs.reverse.find? (fun n => n % 2 == 0) with
  | some y => rfl
  | none =>
    by_cases h : x % 2 = 0
    · simp [h]
    · simp [h]

/-! Case `none` alone. `simp` needs `h` to decide whether `x` is found, so the split comes first. -/
example (d x : Nat) :
    (match (none : Option Nat).or (List.find? (fun n => n % 2 == 0) [x]) with | some n => n | none => d) =
      (match (none : Option Nat) with | some n => n | none => if x % 2 = 0 then x else d) := by
  by_cases h : x % 2 = 0
  · simp [h]
  · simp [h]

/-! ### W3. Every run of the crank is a run of the counter: R12, R13, R14; `pull` uses R15, R16, R19
`push` changes nothing that the counter shows, so the counter does not move, and `ih` is the goal. -/
example (c : Crank) (hrun : Relation.ReflTransGen Turn { turns := 0, down := false } c) :
    Relation.ReflTransGen Inc { n := 0 } (shown c) := by
  induction hrun with
  | refl => exact .refl
  | tail _ hs ih =>
    cases hs with
    | push h =>
      dsimp only [shown] at ih ⊢
      exact ih
    | pull h =>
      refine ih.tail ?_
      dsimp only [shown]
      exact .one

/-! Case `push` alone (`b` is the crank before the step), then case `pull` alone. -/
example (b : Crank) (ih : Relation.ReflTransGen Inc { n := 0 } (shown b)) :
    Relation.ReflTransGen Inc { n := 0 } (shown { b with down := true }) := by
  dsimp only [shown] at ih ⊢
  exact ih
example (b : Crank) (ih : Relation.ReflTransGen Inc { n := 0 } (shown b)) :
    Relation.ReflTransGen Inc { n := 0 } (shown { turns := b.turns + 1, down := false }) := by
  refine ih.tail ?_
  dsimp only [shown]
  exact .one

end M214Guide
