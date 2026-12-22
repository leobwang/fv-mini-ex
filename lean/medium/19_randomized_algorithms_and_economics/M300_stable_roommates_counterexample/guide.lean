/- Guide for M300 (Stable roommates can have no stable matching).
Part R: one reference entry per tactic the exercise needs, stated with typed placeholders. Put the
cursor before and after the step to see the proof state change in the infoview. `G` stands for a goal
the step does not touch, and a hypothesis `g` or `k…` is only there to finish the example.
Part W: worked combinations on objects that are NOT the exercise's (three people receive three items).
Assumed: Lean basics (E001–E033).
-/
import Mathlib

namespace M300Guide

/-! # Part R · Reference entries -/

/-- `value i x`: what item `x` is worth to person `i`, higher = better. Row = person, column = item. -/
def value : Fin 3 → Fin 3 → ℕ := ![![5, 2, 0], ![2, 3, 1], ![1, 1, 6]]

/-- `a` gives person `i` the item `a i`. Person `i` envies `j`: `j`'s item is worth more to `i`. -/
def Envies (a : Fin 3 → Fin 3) (i j : Fin 3) : Prop :=
  value i (a i) < value i (a j)

/-- A law with two parts, under a name. -/
def Law (f : Fin 3 → Fin 3) : Prop :=
  ∀ i, f i ≠ 2 ∧ f (f i) = f i

/-! ## Using a law about all indices -/

/-! ### R1. `obtain ⟨p, q⟩ := h i` · context gains the two parts of the law `h` at the index `i`
`h` may be stated by a defined name such as `Law f`: Lean looks inside it. -/
example (f : Fin 3 → Fin 3) (i : Fin 3) (h : Law f) (G : Prop)
    (g : f i ≠ 2 → f (f i) = f i → G) : G := by
  obtain ⟨p, q⟩ := h i
  exact g p q

/-! ### R2. `rw [← e]` with `e : f i = j` · goal: the variable `j` → `f i` -/
example {α : Type} (f : α → α) (P : α → Prop) (i j : α) (e : f i = j) (k : P (f (f i))) :
    P (f j) := by
  rw [← e]
  exact k

/-! ## Finite case analysis -/

/-! ### R3. `omega` on `Fin n` · goal list: closes "one of the values that are left"
`omega` knows that `x : Fin 3` is one of `0, 1, 2`. -/
example (x : Fin 3) (p : x ≠ 1) : x = 0 ∨ x = 2 := by
  omega

/-! ### R4. `rcases h with h | h | h` · goal list: one goal per alternative of `∨` -/
example (A B C G : Prop) (h : A ∨ B ∨ C) (ka : A → G) (kb : B → G) (kc : C → G) : G := by
  rcases h with h | h | h
  · exact ka h
  · exact kb h
  · exact kc h

/-! ### R5. `have b := s i j` · context gains the general fact `s` at the indices `i`, `j`
With a proof `e` of its premise as a last argument, `s i j e`, you get the conclusion itself. -/
example (f : Fin 3 → Fin 3) (R : Fin 3 → Fin 3 → Prop) (i j : Fin 3) (s : ∀ i j, f i = j → R i j)
    (e : f i = j) (G : Prop) (g : (f i = j → R i j) → R i j → G) : G := by
  have b := s i j
  have c := s i j e
  exact g b c

/-! ### R6. `omega` with implications · goal list: closes `x = 2` by excluding the other values
If `x` were 0, then `y` would be 1 by `b`, but `y` is 2. So `x` is not 0, and not 1 by `p`. -/
example (x y : Fin 3) (p : x ≠ 1) (hy : y = 2) (b : x = 0 → y = 1) : x = 2 := by
  omega

/-! ## Giving and checking a witness -/

/-! ### R7. `refine ⟨a, b, ?_⟩` · goal: `∃ i j, P i j` → `P a b` -/
example {α : Type} (P : α → α → Prop) (a b : α) (k : P a b) : ∃ i j, P i j := by
  refine ⟨a, b, ?_⟩
  exact k

/-! ### R8. `unfold D` · goal: the defined name `D` → its body, with the arguments filled in -/
example (a : Fin 3 → Fin 3) (i j : Fin 3) (k : value i (a i) < value i (a j)) : Envies a i j := by
  unfold Envies
  exact k

/-! ### R9. `simp [table, h₁, h₂]` · goal list: closes a comparison of table entries
It replaces `a 0` and `a 1` by their known values, looks the entries up, and compares the numbers. -/
example (a : Fin 3 → Fin 3) (h0 : a 0 = 1) (h1 : a 1 = 0) : value 0 (a 0) < value 0 (a 1) := by
  simp [value, h0, h1]

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A general fact from a law: R1 → R2 -/
example (f : Fin 3 → Fin 3) (h : Law f) : ∀ i j, f i = j → f j = j := by
  intro i j e
  obtain ⟨_, q⟩ := h i
  rw [← e]
  exact q

/-! ### W2. Which item is left for person 1? No two people have the same item: R5 → R6 -/
example (a : Fin 3 → Fin 3) (inj : ∀ i j, a i = a j → i = j) (h0 : a 0 = 2) (p : a 1 ≠ 1) :
    a 1 = 0 := by
  have b := inj 0 1
  omega

/-! ### W3. Name an envious pair and check it: R7 → R8 → R9 -/
example (a : Fin 3 → Fin 3) (h0 : a 0 = 1) (h1 : a 1 = 0) : ∃ i j, Envies a i j := by
  refine ⟨0, 1, ?_⟩
  unfold Envies
  simp [value, h0, h1]

end M300Guide
