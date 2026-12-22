/- Guide for M361 (Disjoint page tables isolate processes).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `k` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (room volumes, a running total).
Assumed: Lean basics.
-/
import Mathlib.Data.Int.Notation
import Mathlib.Data.Nat.Notation
import Mathlib.Logic.Function.Basic

namespace M361Guide

/-- A key of a calculator: set the display to `n`, or add `a` and then `b` to it. -/
inductive Key
  | set (n : ℕ)
  | add (a b : ℕ)

/-- Set the volume of room `r` to 0. -/
def mute (f : ℕ → ℤ) (r : ℕ) : ℕ → ℤ := Function.update f r 0

/-- A running total: add twice each number of the list to `acc`, first number first. -/
def addTwice : List ℕ → ℕ → ℕ
  | [], acc => acc
  | n :: ns, acc => addTwice ns (acc + 2 * n)

/-! # Part R · Reference entries -/

/-! ## Cases and definitions -/

/-! ### R1. `cases i with` · goal → one goal per constructor of the type of `i`
`?_` leaves a case open for later. In your proof, write the tactics of the case there instead. -/
example (P : Key → Prop) (k1 : ∀ n, P (.set n)) (k2 : ∀ a b, P (.add a b)) (i : Key) : P i := by
  cases i with
  | set n => ?_
  | add a b => ?_
  · exact k1 n
  · exact k2 a b

/-! ### R2. `simp only [D]` · goal: the defined name `D`, applied to its arguments → its body
For a function defined by cases, it uses the case that fits: here `n :: ns`. -/
example (f : ℕ → ℤ) (r : ℕ) (P : (ℕ → ℤ) → Prop) (k : P (Function.update f r 0)) : P (mute f r) := by
  simp only [mute]
  exact k
example (n acc : ℕ) (ns : List ℕ) (P : ℕ → Prop) (k : P (addTwice ns (acc + 2 * n))) :
    P (addTwice (n :: ns) acc) := by
  simp only [addTwice]
  exact k

/-! ## Functions and updates -/

/-! ### R3. `rw [Function.update_of_ne h]` · goal: the updated function at another input → the old value
In `h : b ≠ a`, the input being read (`b`) comes first and the updated input (`a`) second.
If `h` is a `∀`, give it its argument in place: `(h i)`. -/
example (f : ℕ → ℤ) (a b : ℕ) (x : ℤ) (P : ℤ → Prop) (h : b ≠ a) (k : P (f b)) :
    P (Function.update f a x b) := by
  rw [Function.update_of_ne h]
  exact k

/-! ### R4. `funext v` · goal: `f = g` → `f v = g v` for a new `v` -/
example (f g : Fin 3 → ℤ) (k : ∀ v, f v = g v) : f = g := by
  funext v
  exact k v

/-! ## Induction on a list -/

/-! ### R5. `induction ns with` · goal → `nil` and `cons`; context of `cons` gains `ih`
The other variable `a` stays fixed: `ih` speaks about the same `a` as the goal. -/
example (Q : List ℕ → ℕ → Prop) (ns : List ℕ) (a : ℕ) (k1 : ∀ a, Q [] a)
    (k2 : ∀ n ns a, Q ns a → Q (n :: ns) a) : Q ns a := by
  induction ns with
  | nil => ?_
  | cons n ns ih => ?_
  · exact k1 a
  · exact k2 n ns a ih

/-! ### R6. `induction ns generalizing a with` · as R5, but `ih` holds for EVERY `a`
Needed when the recursive call gets another value of `a` (here `a + n`) than the goal has. -/
example (Q : List ℕ → ℕ → Prop) (ns : List ℕ) (a : ℕ) (k1 : ∀ a, Q [] a)
    (k2 : ∀ n ns a, Q ns (a + n) → Q (n :: ns) a) : Q ns a := by
  induction ns generalizing a with
  | nil => ?_
  | cons n ns ih => ?_
  · exact k1 a
  · exact k2 n ns a (ih (a + n))

/-! ### R7. `rw [ih]` for `ih : ∀ a, F a = G a` · goal: `F e` → `G e`; Lean finds `e` in the goal -/
example (F G : ℕ → ℕ) (n acc : ℕ) (P : ℕ → Prop) (ih : ∀ a, F a = G a) (k : P (G (acc + n))) :
    P (F (acc + n)) := by
  rw [ih]
  exact k

/-! ## Existence -/

/-! ### R8. `refine ⟨t, ?_⟩` · goal: `∃ x, Q x` → `Q t`
The witness `t` may use everything in the context. -/
example (Q : List Key → Prop) (n : ℕ) (k : Q [.set n]) : ∃ l, Q l := by
  refine ⟨[.set n], ?_⟩
  exact k

/-! ### R9. `rw [Function.update_self]` · goal: the updated function at the updated input → the new value -/
example (f : ℕ → ℤ) (a : ℕ) (x : ℤ) (P : ℤ → Prop) (k : P x) : P (Function.update f a x a) := by
  rw [Function.update_self]
  exact k

/-! ### R10. `omega` · closes linear facts about `ℕ` and `ℤ`; it treats `f a` as an unknown number -/
example (f : ℕ → ℤ) (a b : ℕ) (h : f a = f b + 3) : f b < f a := by
  omega

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A read that misses the update, with a `∀` hypothesis: R2, then R3 -/
example (f : ℕ → ℤ) (r : ℕ) (loud : Fin 3 → ℕ) (h : ∀ i, r ≠ loud i) : mute f (loud 2) r = f r := by
  simp only [mute]
  rw [Function.update_of_ne (h 2)]

/-! ### W2. Something that no step changes: R6, then R2, R7, R10
The total starts at `acc`, and the recursive call starts at `acc + 2 * n`. -/
example (ns : List ℕ) (acc : ℕ) : addTwice ns acc % 2 = acc % 2 := by
  induction ns generalizing acc with
  | nil => ?_
  | cons n ns ih => ?_
  · rfl
  simp only [addTwice]
  rw [ih]
  omega

/-! ### W3. A witness computed from the data, and one place with two names: R8, `rw [h]`, R9 -/
example (f : ℕ → ℤ) (a b : ℕ) (h : a = b) : ∃ x, Function.update f b x a = 2 * f a := by
  refine ⟨2 * f b, ?_⟩
  rw [h]
  rw [Function.update_self]

end M361Guide
