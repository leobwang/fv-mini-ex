/- Guide for H212 (The unwinding theorem for noninterference).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `k` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (running totals, room volumes).
Assumed: Lean basics.
-/
import Mathlib.Data.Int.Notation
import Mathlib.Data.Nat.Notation
import Mathlib.Logic.Function.Basic

namespace H212Guide

/-- A running total: start at `a` and add the numbers of the list, first number first. -/
def total (a : ℕ) (ns : List ℕ) : ℕ := ns.foldl (fun b n => b + n) a

/-- The numbers of the list that are at least `m`. -/
def big (m : ℕ) (ns : List ℕ) : List ℕ := ns.filter fun n => m ≤ n

/-- `f` never decreases. -/
def Mono (f : ℕ → ℕ) : Prop := ∀ a b, a ≤ b → f a ≤ f b

/-- Two facts about a relation `R` on numbers, collected in a structure. -/
structure Tidy (R : ℕ → ℕ → Prop) : Prop where
  same : ∀ a, R a a
  up : ∀ a b, R a b → R (a + 1) (b + 1)

/-- A key of a calculator: set the display to `n`, or add `a` and then `b` to it. -/
inductive Key
  | set (n : ℕ)
  | add (a b : ℕ)

/-- Set the volume of room `r` to 0. -/
def mute (f : ℕ → ℤ) (r : ℕ) : ℕ → ℤ := Function.update f r 0

/-! # Part R · Reference entries -/

/-! ## Lists: filter, fold, induction -/

/-! ### R1. `simp [D, h]` · closes a goal that is true by the definition `D` and the fact `h`
For a `filter`, `h` says whether the first element passes the test. -/
example (m n : ℕ) (ns : List ℕ) (h : m ≤ n) : big m (n :: ns) = n :: big m ns := by
  simp [big, h]
example (m n : ℕ) (ns : List ℕ) (h : ¬ m ≤ n) : big m (n :: ns) = big m ns := by
  simp [big, h]

/-! ### R2. `induction ns generalizing a b with` · goal → `nil` and `cons`; `ih` holds for all `a`, `b`
A hypothesis about `a` and `b` (here `h`) becomes a premise of `ih`. -/
example (R : ℕ → ℕ → Prop) (Q : List ℕ → ℕ → ℕ → Prop) (ns : List ℕ) (a b : ℕ) (h : R a b)
    (k1 : ∀ a b, R a b → Q [] a b)
    (k2 : ∀ n ns a b, R a b → (∀ a b, R a b → Q ns a b) → Q (n :: ns) a b) : Q ns a b := by
  induction ns generalizing a b with
  | nil => ?_
  | cons n ns ih => ?_
  · exact k1 a b h
  · exact k2 n ns a b h ih

/-! ### R3. `by_cases h : q` · one goal → two goals: context gains `h : q`, or `h : ¬q` -/
example (q G : Prop) (k1 : q → G) (k2 : ¬ q → G) : G := by
  by_cases h : q
  · exact k1 h
  · exact k2 h

/-! ### R4. `rw [e h]` for a lemma `e : q → x = y` · goal (or `k`, with `at k`): `x` → `y` -/
example {α : Type} (q : Prop) (x y : α) (P : α → Prop) (e : q → x = y) (h : q) (k : P y) : P x := by
  rw [e h]
  exact k
example {α : Type} (q G : Prop) (x y : α) (P : α → Prop) (e : q → x = y) (h : q) (g : P y → G)
    (k : P x) : G := by
  rw [e h] at k
  exact g k

/-! ### R5. `change T` · goal → `T`, if both are the same after computing
A fold over `n :: ns` is, by computation, the fold over `ns` from the next value. -/
example (a n : ℕ) (ns : List ℕ) (P : ℕ → Prop) (k : P (total (a + n) ns)) : P (total a (n :: ns)) := by
  change P (total (a + n) ns)
  exact k

/-! ## Statements packed in definitions, implications and structures -/

/-! ### R6. `intro a b h` · goal: a definition that stands for `∀ a b, … → G` → `G`
`intro` looks inside the definition; no unfolding is needed. -/
example (f : ℕ → ℕ) (k : ∀ a b, a ≤ b → f a ≤ f b) : Mono f := by
  intro a b h
  exact k a b h

/-! ### R7. `refine e _ _ ?_` · goal: the conclusion of `e` → its premise; Lean finds the `_` -/
example (R Q : ℕ → ℕ → Prop) (a b : ℕ) (e : ∀ x y, R x y → Q x y) (k : R a b) : Q a b := by
  refine e _ _ ?_
  exact k

/-! ### R8. `have h1 := e t` · context gains `h1`: the `∀` statement `e` at the value `t` you choose -/
example (Q : List ℕ → Prop) (G : Prop) (n : ℕ) (ns : List ℕ) (e : ∀ l, Q l) (g : Q (n :: ns) → G) :
    G := by
  have h1 := e (n :: ns)
  exact g h1

/-! ### R9. `refine ⟨?_, ?_⟩` on a structure · goal → one goal per field, in order -/
example (R : ℕ → ℕ → Prop) (k1 : ∀ a, R a a) (k2 : ∀ a b, R a b → R (a + 1) (b + 1)) : Tidy R := by
  refine ⟨?_, ?_⟩
  · exact k1
  · exact k2

/-! ### R10. `h.up` · reads one field of a structure `h`; here it is used as the `e` of R7 -/
example (R : ℕ → ℕ → Prop) (a b : ℕ) (h : Tidy R) (k : R a b) : R (a + 1) (b + 1) := by
  refine h.up _ _ ?_
  exact k

/-! ### R11. `refine ⟨w, ?_⟩` where the witness is a relation: `w` is `fun a b => …` -/
example (Q : (ℕ → ℕ → Prop) → Prop) (k : Q fun a b => a % 2 = b % 2) : ∃ R, Q R := by
  refine ⟨fun a b => a % 2 = b % 2, ?_⟩
  exact k

/-! ## Equivalence relations -/

/-! ### R12. `hE.refl a`, `hE.symm h`, `hE.trans h h'` · the three facts in `hE : Equivalence R`
`h.symm` and `h.trans h'` also exist for equations, and `h.symm` for `≠`. -/
example {α : Type} (R : α → α → Prop) (hE : Equivalence R) (a : α) : R a a := by
  exact hE.refl a
example {α : Type} (R : α → α → Prop) (G : Prop) (hE : Equivalence R) (a b c : α) (h : R a b)
    (h' : R b c) (g : R b a → R a c → G) : G := by
  have h1 := hE.symm h
  have h2 := hE.trans h h'
  exact g h1 h2

/-! ### R13. `refine ⟨?_, ?_, ?_⟩` on `Equivalence R` · goal → reflexive, symmetric, transitive -/
example {α : Type} (R : α → α → Prop) (k1 : ∀ x, R x x) (k2 : ∀ {x y}, R x y → R y x)
    (k3 : ∀ {x y z}, R x y → R y z → R x z) : Equivalence R := by
  refine ⟨?_, ?_, ?_⟩
  · exact k1
  · exact k2
  · exact k3

/-! ## Cases -/

/-! ### R14. `cases c <;> cases d` · goal → one goal per pair of constructors -/
example (P : Bool → Bool → Prop) (k : ∀ c d, P c d) (c d : Bool) : P c d := by
  cases c <;> cases d
  · exact k false false
  · exact k false true
  · exact k true false
  · exact k true true

/-! ### R15. `cases i with` · goal → one goal per constructor, with names for its arguments -/
example (P : Key → Prop) (k1 : ∀ n, P (.set n)) (k2 : ∀ a b, P (.add a b)) (i : Key) : P i := by
  cases i with
  | set n => ?_
  | add a b => ?_
  · exact k1 n
  · exact k2 a b

/-! ### R16. `intro ⟨c, i⟩` · goal `∀ a : α × β, P a` → context gains the two parts `c` and `i` -/
example {α β : Type} (P : α × β → Prop) (k : ∀ c i, P (c, i)) : ∀ a, P a := by
  intro ⟨c, i⟩
  exact k c i

/-! ### R17. `subst h` for `h : a = b` · `b` disappears; `a` takes its place everywhere -/
example {α : Type} (R : α → α → Prop) (a b : α) (h : a = b) (k : R a a) : R a b := by
  subst h
  exact k

/-! ### R18. `exact absurd h h'` · closes any goal when `h : q` and `h' : ¬q` are both in the context -/
example (q G : Prop) (h : q) (h' : ¬ q) : G := by
  exact absurd h h'

/-! ## Functions and updates -/

/-! ### R19. `funext v` · goal: `f = g` → `f v = g v` for a new `v` -/
example (f g : Fin 3 → ℤ) (k : ∀ v, f v = g v) : f = g := by
  funext v
  exact k v

/-! ### R20. `simp only [D]` · goal: the defined name `D`, applied to its arguments → its body -/
example (f : ℕ → ℤ) (r : ℕ) (P : (ℕ → ℤ) → Prop) (k : P (Function.update f r 0)) : P (mute f r) := by
  simp only [mute]
  exact k

/-! ### R21. `rw [Function.update_of_ne h]` · goal: the updated function at another input → the old value
In `h : b ≠ a`, the input being read (`b`) comes first and the updated input (`a`) second. -/
example (f : ℕ → ℤ) (a b : ℕ) (x : ℤ) (P : ℤ → Prop) (h : b ≠ a) (k : P (f b)) :
    P (Function.update f a x b) := by
  rw [Function.update_of_ne h]
  exact k

/-! ### R22. `simp only [Function.update_apply]` · goal: every read of an update → an `if` -/
example (f : ℕ → ℤ) (a b : ℕ) (x : ℤ) (P : ℤ → Prop) (k : P (if b = a then x else f b)) :
    P (Function.update f a x b) := by
  simp only [Function.update_apply]
  exact k

/-! ### R23. `split` · goal with an `if` → two goals; `rename_i h` names the condition of the first
or write `next h => …` for the whole first goal (W4). Two `if`s with the same condition are decided together. -/
example (q : Prop) [Decidable q] (x y x' y' : ℤ) (k1 : q → x = x') (k2 : ¬ q → y = y') :
    (if q then x else y) = (if q then x' else y') := by
  split
  rename_i h
  exact k1 h
  rename_i h
  exact k2 h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. Two folds from two related starts: R2, R5, R7
The relation `a ≤ b` holds at the start, and every step keeps it. -/
example (ns : List ℕ) (a b : ℕ) (h : a ≤ b) : total a ns ≤ total b ns := by
  induction ns generalizing a b with
  | nil => ?_
  | cons n ns ih => ?_
  · exact h
  change total (a + n) ns ≤ total (b + n) ns
  refine ih _ _ ?_
  exact Nat.add_le_add_right h n

/-! ### W2. Go round a triangle: from `R a b` and `R a c` to `R b c`, with R12 -/
example {α : Type} (R : α → α → Prop) (hE : Equivalence R) (a b c : α) (h : R a b) (h' : R a c) :
    R b c := by
  have h1 := hE.symm h
  exact hE.trans h1 h'

/-! ### W3. A relation made from what you can measure: R11, R13
Two numbers are related if `f` gives the same value on both. -/
example (f : ℕ → ℕ) : ∃ R : ℕ → ℕ → Prop, Equivalence R ∧ ∀ a b, R a b → f a = f b := by
  refine ⟨fun a b => f a = f b, ?_, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  intro a
  rfl
  intro a b h
  exact h.symm
  intro a b c h h'
  exact h.trans h'
  intro a b h
  exact h

/-! ### W4. The same update on two functions: R20, R22, R23
`f` and `g` agree at `b`, and room `r` is muted in both. -/
example (f g : ℕ → ℤ) (r b : ℕ) (h : f b = g b) : mute f r b = mute g r b := by
  simp only [mute, Function.update_apply]
  split
  next hb => rfl
  next hb => exact h

end H212Guide
