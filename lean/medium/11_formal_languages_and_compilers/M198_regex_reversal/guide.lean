/- Guide for M198 (Reversing a regular expression).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`G` stands for "the rest of your goal": the step changes only the part shown inside `G (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
`P` and `Q` are regular expressions, `L` and `M` are languages.
Part W: worked combinations on objects that are NOT the exercise's (a function that flips every
letter of a `Bool` alphabet, a count of stars, languages that do not come from a regular expression).
Assumed: Lean basics.
-/
import Mathlib.Computability.RegularExpressions
import Mathlib.Tactic

open Computability

namespace M198Guide

/-- How many times `star` occurs in a regular expression. -/
def stars {α : Type} : RegularExpression α → ℕ
  | .zero => 0
  | .epsilon => 0
  | .char _ => 0
  | .plus P Q => stars P + stars Q
  | .comp P Q => stars P + stars Q
  | .star P => stars P + 1

/-- Over the alphabet `Bool`: every letter `true` becomes `false`, and the other way round. -/
def flipBits : RegularExpression Bool → RegularExpression Bool
  | .zero => .zero
  | .epsilon => .epsilon
  | .char c => .char (!c)
  | .plus P Q => .plus (flipBits P) (flipBits Q)
  | .comp P Q => .comp (flipBits P) (flipBits Q)
  | .star P => .star (flipBits P)

/-! # Part R · Reference entries -/

/-! ## Induction on a regular expression -/

/-! ### R1. `induction P with | zero … | star P ih` · goal list: one goal → six goals, one per constructor
A constructor with parts gives one induction hypothesis per part. The entry writes `=> ?_` so that all
six cases show up as goals; in the exercise you may put the tactics right after each `=>` instead. -/
example {α : Type} (T : RegularExpression α → Prop) (h0 : T .zero) (h1 : T .epsilon)
    (hc : ∀ a, T (.char a)) (hp : ∀ P Q, T P → T Q → T (.plus P Q))
    (hm : ∀ P Q, T P → T Q → T (.comp P Q)) (hs : ∀ P, T P → T (.star P))
    (P : RegularExpression α) : T P := by
  induction P with | zero => ?_ | epsilon => ?_ | char a => ?_ | plus P Q ihP ihQ => ?_ | comp P Q ihP ihQ => ?_ | star P ih => ?_
  · exact h0
  · exact h1
  · exact hc a
  · exact hp P Q ihP ihQ
  · exact hm P Q ihP ihQ
  · exact hs P ih

/-! ## Computing one layer -/

/-! ### R2. `simp only [f]` · goal: a recursive function on a constructor → its defining equation
`f` is any function defined by cases, here `stars`. It stops at `stars P`: `P` is a variable. -/
example {α : Type} (P : RegularExpression α) (G : ℕ → Prop) (h : G (stars P + 1)) :
    G (stars P.star) := by
  simp only [stars]
  exact h

/-! ### R3. `simp only [RegularExpression.matches']` · goal: the language of a constructor → an
operation on languages. `plus` becomes `+`, `comp` becomes `*`, `star` becomes `∗`. -/
example {α : Type} (P Q : RegularExpression α) (G : Language α → Prop)
    (h : G (P.matches' + Q.matches')) : G (P.plus Q).matches' := by
  simp only [RegularExpression.matches']
  exact h

example {α : Type} (P Q : RegularExpression α) (G : Language α → Prop)
    (h : G (P.matches' * Q.matches')) : G (P.comp Q).matches' := by
  simp only [RegularExpression.matches']
  exact h

example {α : Type} (P : RegularExpression α) (G : Language α → Prop) (h : G P.matches'∗) :
    G P.star.matches' := by
  simp only [RegularExpression.matches']
  exact h

example {α : Type} (a : α) (G : Language α → Prop) (h : G {[a]}) :
    G (RegularExpression.char a).matches' := by
  simp only [RegularExpression.matches']
  exact h

example {α : Type} (G : Language α → Prop) (h : G 0) :
    G (RegularExpression.zero : RegularExpression α).matches' := by
  simp only [RegularExpression.matches']
  exact h

example {α : Type} (G : Language α → Prop) (h : G 1) :
    G (RegularExpression.epsilon : RegularExpression α).matches' := by
  simp only [RegularExpression.matches']
  exact h

/-! ## Pushing `reverse` through an operation on languages -/

/-! ### R4. `Language.reverse_zero`, `Language.reverse_one` · goal: these two languages are their own
reverse -/
example {α : Type} (G : Language α → Prop) (h : G 0) : G (Language.reverse 0) := by
  rw [Language.reverse_zero]
  exact h

example {α : Type} (G : Language α → Prop) (h : G 1) : G (Language.reverse 1) := by
  rw [Language.reverse_one]
  exact h

/-! ### R5. `Language.reverse_add` · goal: reverse of a union → union of the reverses -/
example {α : Type} (L M : Language α) (G : Language α → Prop) (h : G (L.reverse + M.reverse)) :
    G (L + M).reverse := by
  rw [Language.reverse_add]
  exact h

/-! ### R6. `Language.reverse_mul` · goal: reverse of a product → product of the reverses, in the
other order -/
example {α : Type} (L M : Language α) (G : Language α → Prop) (h : G (M.reverse * L.reverse)) :
    G (L * M).reverse := by
  rw [Language.reverse_mul]
  exact h

/-! ### R7. `Language.reverse_kstar` · goal: reverse of a star → star of the reverse -/
example {α : Type} (L : Language α) (G : Language α → Prop) (h : G L.reverse∗) :
    G L∗.reverse := by
  rw [Language.reverse_kstar]
  exact h

/-! ## From languages to words -/

/-! ### R8. `ext w` · goal `L = M` (languages) → context gains the word `w`, goal is an `↔` -/
example {α : Type} (L M : Language α) (h : ∀ w, w ∈ L ↔ w ∈ M) : L = M := by
  ext w
  exact h w

/-! ### R9. `Language.mem_reverse` · goal: `w` is in the reversed language → `w` backwards is in the
language -/
example {α : Type} (L : Language α) (w : List α) (G : Prop → Prop) (h : G (w.reverse ∈ L)) :
    G (w ∈ L.reverse) := by
  rw [Language.mem_reverse]
  exact h

/-! ### R10. `change T` · goal → `T`, if the two are equal by unfolding definitions
Membership in the one-word language `{v}` unfolds to `= v`. -/
example {α : Type} (u v : List α) (B : Prop) (h : u = v ↔ B) : u ∈ ({v} : Language α) ↔ B := by
  change u = v ↔ B
  exact h

/-! ### R11. `List.reverse_eq_iff`, then `List.reverse_singleton` · goal: `reverse` moves to the other
side of `=`; a one-letter word is its own reverse -/
example {α : Type} (u v : List α) (G : Prop → Prop) (h : G (u = v.reverse)) :
    G (u.reverse = v) := by
  rw [List.reverse_eq_iff]
  exact h

example {α : Type} (a : α) (G : List α → Prop) (h : G [a]) : G [a].reverse := by
  rw [List.reverse_singleton]
  exact h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. Induction on a tree, for a function that changes the tree: R1, R2, then `rw` with the
induction hypotheses. The statement is about numbers, so no language appears.
`rw` closes each goal by itself once both sides are the same. -/
example (P : RegularExpression Bool) : stars (flipBits P) = stars P := by
  induction P with | zero => rfl | epsilon => rfl | char c => rfl | plus P Q ihP ihQ => ?_ | comp P Q ihP ihQ => ?_ | star P ih => ?_
  · simp only [flipBits, stars]
    rw [ihP, ihQ]
  · simp only [flipBits, stars]
    rw [ihP, ihQ]
  simp only [flipBits, stars]
  rw [ih]

/-! ### W2. `reverse` goes inside one operation at a time: R6, R5, R7 -/
example {α : Type} (K L M : Language α) :
    ((K + L) * M∗).reverse = M.reverse∗ * (K.reverse + L.reverse) := by
  rw [Language.reverse_mul]
  rw [Language.reverse_add]
  rw [Language.reverse_kstar]

/-! ### W3. A language equation proved word by word: R8, then R9 twice -/
example {α : Type} (L : Language α) : L.reverse.reverse = L := by
  ext w
  rw [Language.mem_reverse]
  rw [Language.mem_reverse]
  rw [List.reverse_reverse]

end M198Guide
