/- Guide for M392 (Behavior-tree algebra: flattening, De Morgan, and a fallback that cannot fail).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
The entries use the alarm rules `Rule` and the traffic light `Light` below, NOT the exercise's trees.
Rules are built the same way: a type whose constructors hold lists of itself, and an evaluator made of
mutually recursive functions.
Part W: worked combinations on objects that are NOT the exercise's.
Assumed: Lean basics.
-/

namespace M392Guide

/-- An alarm rule: one sensor, "all of these rules", or "any of these rules". -/
inductive Rule where
  | sensor (i : Nat)
  | all (rules : List Rule)
  | any (rules : List Rule)

mutual
/-- Does the rule hold for the readings `r` (`r i` is the reading of sensor `i`)? -/
def holds : Rule → (Nat → Bool) → Bool
  | .sensor i, r => r i
  | .all rs, r => holdsAll rs r
  | .any rs, r => holdsAny rs r
def holdsAll : List Rule → (Nat → Bool) → Bool
  | [], _ => true
  | a :: rs, r =>
    match holds a r with
    | true => holdsAll rs r
    | false => false
def holdsAny : List Rule → (Nat → Bool) → Bool
  | [], _ => false
  | a :: rs, r =>
    match holds a r with
    | false => holdsAny rs r
    | true => true
end

/-- A traffic light, and the colour that comes after each colour. -/
inductive Light where
  | red | amber | green

def Light.next : Light → Light
  | .red => .green
  | .green => .amber
  | .amber => .red

/-! # Part R · Reference entries -/

/-! ## Induction on a list -/

/-! ### R1. `induction l with …` · goal → two goals; the second one gains `ih`
`?_` leaves a branch open, so that both goals show up in the infoview. Usually you write the branch's
proof there, as in W1. -/
example {α : Type} (P : List α → Prop) (h0 : P []) (h1 : ∀ a l, P l → P (a :: l)) (l : List α) :
    P l := by
  induction l with
  | nil => ?_
  | cons a l ih => ?_
  · exact h0
  · exact h1 a l ih

/-! ## Computing -/

/-! ### R2. `List.nil_append` · goal: `[] ++ m` → `m` -/
example {α : Type} (m : List α) (P : List α → Prop) (h : P m) : P ([] ++ m) := by
  simp only [List.nil_append]
  exact h

/-! ### R3. `List.cons_append` · goal: `a :: l ++ m` → `a :: (l ++ m)`, so the first element is visible -/
example {α : Type} (a : α) (l m : List α) (P : List α → Prop) (h : P (a :: (l ++ m))) :
    P (a :: l ++ m) := by
  simp only [List.cons_append]
  exact h

/-! ### R4. `List.map_cons` · goal: `List.map f (a :: l)` → `f a :: List.map f l` -/
example {α β : Type} (f : α → β) (a : α) (l : List α) (P : List β → Prop)
    (h : P (f a :: List.map f l)) : P (List.map f (a :: l)) := by
  simp only [List.map_cons]
  exact h

/-! ### R5. `simp only [holds]` · goal: a call on a known constructor → the right side of its equation -/
example (rs : List Rule) (r : Nat → Bool) (P : Bool → Prop) (h : P (holdsAll rs r)) :
    P (holds (.all rs) r) := by
  simp only [holds]
  exact h

/-! ### R6. `simp only [holdsAll]` · goal: a call on `a :: rs` → a `match` on the first element -/
example (a : Rule) (rs : List Rule) (r : Nat → Bool) (P : Bool → Prop)
    (h : P (match holds a r with | true => holdsAll rs r | false => false)) :
    P (holdsAll (a :: rs) r) := by
  simp only [holdsAll]
  exact h

/-! ### R7. `simp only [f] at ih ⊢` · context and goal: the same computation in `ih` and in the goal
Optional before `exact ih` (R11), which computes by itself; it lets you see that the two match. -/
example (rs qs : List Rule) (r : Nat → Bool) (P Q : Bool → Prop) (ih : P (holds (.all rs) r))
    (g : P (holdsAll rs r) → Q (holdsAny qs r)) : Q (holds (.any qs) r) := by
  simp only [holds] at ih ⊢
  exact g ih

/-! ## Splitting on a computed value -/

/-! ### R8. `cases h : e with …` · goal → one goal per constructor; each gains the equation `h`
In the goal, `e` is replaced by the constructor. `cases e` does the same without `h`. -/
example (e : Nat → Light) (n : Nat) (P : Light → Prop) (h1 : P .red) (h2 : P .amber) (h3 : P .green) :
    P (e n) := by
  cases h : e n with
  | red => ?_
  | amber => ?_
  | green => ?_
  · exact h1
  · exact h2
  · exact h3

/-! ### R9. `rfl` · closes `a = b` when both sides compute to the same value; it decides a `match` -/
example (x : Light) :
    (match Light.red.next with | .red => x | s => s) = Light.green := by
  rfl

/-! ### R10. `simp` · closes `c ≠ d` for two different constructors; it decides a `match` first -/
example (x : Light) : (match Light.red with | .green => x | s => s) ≠ Light.green := by
  simp

/-! ### R11. `exact ih` · closes a goal that computes to the statement of `ih`
`dsimp only [Light.next]` is optional: it shows what the goal computes to. -/
example (x y : Light) (ih : x = y) :
    (match Light.green with | .green => x | s => s) =
      (match Light.red.next with | .green => y | s => s) := by
  dsimp only [Light.next]
  exact ih

example (x y : Light) (ih : x = y) :
    (match Light.green with | .green => x | s => s) =
      (match Light.red.next with | .green => y | s => s) := by
  exact ih

/-! ### R12. `exact absurd h hn` · closes any goal, from `h : A` and `hn : ¬A`
`e n ≠ c` means `¬(e n = c)`. A hypothesis `∀ n, …` is applied to the value you need: `hall n`. -/
example (e : Nat → Light) (n : Nat) (G : Prop) (h : e n = .red) (hall : ∀ k, e k ≠ .red) : G := by
  exact absurd h (hall n)

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A law about `holdsAll` by induction: R1, R6 with R7, R8, then R11 and R9
`twice` repeats every rule, so each rule is evaluated two times in a row. -/
def twice : List Rule → List Rule
  | [] => []
  | a :: rs => a :: a :: twice rs

example (rs : List Rule) (r : Nat → Bool) : holdsAll (twice rs) r = holdsAll rs r := by
  induction rs with
  | nil => rfl
  | cons a rs ih =>
    simp only [twice, holdsAll]
    cases h : holds a r with
    | true => exact ih
    | false => rfl

/-! ### W2. A `match` that returns what it matched: R8, then R9 in every case -/
example (e : Nat → Light) (n : Nat) : e n = (match e n with | .red => .red | s => s) := by
  cases e n <;> rfl

/-! ### W3. A `≠` goal: R5 and R6, R8 with `h`, then R12 in one case and R10 in the other -/
example (a b : Rule) (r : Nat → Bool) (ha : ∀ q, holds a q ≠ false) :
    holds (.any [a, b]) r ≠ false := by
  simp only [holds, holdsAny]
  cases h : holds a r with
  | false => exact absurd h (ha r)
  | true => simp

end M392Guide
