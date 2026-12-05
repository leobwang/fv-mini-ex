/- Guide for M350 (Call-auction volume peaks at the crossing tick or the next one).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
The entries use `induction l with | nil => ?_ | cons x xs ih => ?_` so that both cases show up as
goals in the infoview; in a proof you put the tactics right after each `=>`.
The guide's own objects, which are NOT the exercise's:
  `Parcel`, `nearKg`    parcels with a zone and a weight, and the weight within a radius (Part W);
  `cap`                 a number capped at a ceiling (`min`), for unfolding before `omega`.
Part W: worked combinations on these objects.
Assumed: Lean basics (E001–E033), structures and `List`.
-/
import Mathlib

namespace M350Guide

/-- `n` capped at the ceiling `c`. -/
def cap (n c : ℕ) : ℕ := min n c

/-! # Part R · Reference entries -/

/-! ## Falling and rising curves -/

/-! ### R1. `intro a b hab` on `Antitone f` · goal: the definition, opened
`Antitone f` means `∀ ⦃a b⦄, a ≤ b → f b ≤ f a` (a falling curve). `intro` names the two points and
their order; the goal is then the inequality at those points, larger point on the LEFT. -/
example (f : ℤ → ℕ) (h : ∀ a b, a ≤ b → f b ≤ f a) : Antitone f := by
  intro a b hab
  exact h a b hab

/-! ### R2. `intro a b hab` on `Monotone f` · goal: the definition, opened
`Monotone f` means `∀ ⦃a b⦄, a ≤ b → f a ≤ f b` (a rising curve). Same move, smaller point on the left. -/
example (f : ℤ → ℕ) (h : ∀ a b, a ≤ b → f a ≤ f b) : Monotone f := by
  intro a b hab
  exact h a b hab

/-! ## Induction over a list, through `filter`, `map` and `sum` -/

/-! ### R3. `induction l with | nil => ?_ | cons x xs ih => ?_` · goal list, context
The other variables (`a`, `b`, `hab`) stay fixed, so `ih` is the same claim for the tail `xs`. -/
example {α : Type} (G : List α → Prop) (h0 : G []) (h1 : ∀ x xs, G xs → G (x :: xs))
    (l : List α) : G l := by
  induction l with | nil => ?_ | cons x xs ih => ?_
  · exact h0
  · exact h1 x xs ih

/-! ### R4. `simp` · closes the `nil` case: `List.filter_nil`, `List.map_nil`, `List.sum_nil`
Filtering, mapping and summing the empty list gives `0`, and `0 ≤ 0` holds. In the exercise, also
name your definitions: `simp [defs]`. (`t₁ t₂` are Bool tests, not ticks.) -/
example {α : Type} (t₁ t₂ : α → Bool) (w : α → ℕ) :
    ((([] : List α).filter t₁).map w).sum ≤ ((([] : List α).filter t₂).map w).sum := by
  simp

/-! ### R5. `List.filter_cons` · `(x :: xs).filter t = if t x = true then x :: xs.filter t else xs.filter t`
One step of a filter: keep the head when it passes the test `t : α → Bool`. With a test
`fun y => decide (…)` the condition reads `decide (…) = true`. Unfold your definitions in the same
`simp only`, in `ih` and in the goal (`at ih ⊢`), so that both speak about the same sums. -/
example {α : Type} (t : α → Bool) (x : α) (xs : List α) (P : List α → Prop)
    (h : P (if t x = true then x :: xs.filter t else xs.filter t)) : P ((x :: xs).filter t) := by
  simp only [List.filter_cons]
  exact h

/-! ### R6. `by_cases h : A` · goal list, context: one goal with `h : A`, one with `h : ¬A` -/
example (a b : ℤ) (G : Prop) (h1 : a ≤ b → G) (h2 : ¬a ≤ b → G) : G := by
  by_cases h : a ≤ b
  · exact h1 h
  · exact h2 h

/-! ### R7. `simp [h]` · goal: `if decide A = true then u else v` becomes `u` when `h : A`, `v` when `h : ¬A`
`simp` also evaluates `map` and `sum` on a cons, `List.map_cons` and `List.sum_cons`:
`((x :: xs).map w).sum = w x + (xs.map w).sum`. -/
example (a b : ℤ) (u v : List ℕ) (h : a ≤ b) (P : ℕ → Prop) (hp : P (7 + u.sum)) :
    P (((if decide (a ≤ b) = true then 7 :: u else v).map id).sum) := by
  simp [h]
  exact hp

example (a b : ℤ) (u v : List ℕ) (h : ¬a ≤ b) (P : ℕ → Prop) (hp : P v.sum) :
    P (((if decide (a ≤ b) = true then 7 :: u else v).map id).sum) := by
  simp [h]
  exact hp

/-! ### R8. `simp` cancels a common summand · goal: `c + s ≤ c + t` becomes `s ≤ t`
(`add_le_add_iff_left`). So after R7, a goal where both sides kept the head may already be `ih`. -/
example (c s t : ℕ) (h : s ≤ t) : c + s ≤ c + t := by
  simp
  exact h

/-! ### R9. `omega` · closes linear goals over `ℤ` and `ℕ` from the hypotheses
Anything that is not `+`, `-`, a numeral, a constant factor, `min` or `max` is one unknown (an
*atom*), such as a sum `(xs.map w).sum`; two atoms are the same only if written the same. `omega` also
finds a contradiction between hypotheses: here `a ≤ b ≤ L` and `¬a ≤ L` cannot all hold. -/
example (s t c : ℕ) (a b L : ℤ) (hab : a ≤ b) (hb : b ≤ L) (ha : ¬a ≤ L) : c + s ≤ t := by
  omega

example (s t c : ℕ) (h : s ≤ t) : s ≤ c + t := by
  omega

/-! ## Comparing two points of a curve -/

/-! ### R10. `rcases le_or_gt a b with h | h` · goal list, context: `h : a ≤ b`, then `h : b < a`
`le_or_gt a b : a ≤ b ∨ b < a`. Over `ℤ`, `b < a` is the same as `b + 1 ≤ a` (`omega` knows). -/
example (a b : ℤ) (G : Prop) (h1 : a ≤ b → G) (h2 : b < a → G) : G := by
  rcases le_or_gt a b with h | h
  · exact h1 h
  · exact h2 h

/-! ### R11. `hf hab` · a `Monotone`/`Antitone` fact applied to an order fact gives the inequality
`hf : Monotone f` and `hab : a ≤ b` give `hf hab : f a ≤ f b`; `hg : Antitone g` gives
`hg hab : g b ≤ g a`. A theorem `T x : Monotone (F x)` is applied the same way: `T x hab`. When the
order fact needs a small argument, write it in place: `hg (by omega)`. -/
example (f g : ℤ → ℕ) (hf : Monotone f) (hg : Antitone g) (a b : ℤ) (hab : a ≤ b)
    (hlt : a < b) : f a + g b ≤ f b + g (a + 1) := by
  have h1 : f a ≤ f b := hf hab
  have h2 : g b ≤ g (a + 1) := hg (by omega)
  omega

/-! ### R12. `simp only [g]` · goal: a definition unfolded, so that `omega` sees the `min` in it
`omega` treats `cap n c` as an atom until `cap` is unfolded. -/
example (n c : ℕ) (P : ℕ → Prop) (h : P (min n c)) : P (cap n c) := by
  simp only [cap]
  exact h

/-! ### R13. `omega` with `min` and `max` · closes goals such as `min a c ≤ max e d`
It splits each `min`/`max` into its cases by itself. -/
example (a b c d : ℕ) (h1 : c ≤ d) : min a c ≤ max (min a b) d := by
  omega

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-- A parcel: the zone it goes to (an integer distance from the depot) and its weight in kg. -/
structure Parcel where
  zone : ℤ
  kg : ℕ

/-- Total weight of the parcels going no further than zone `r`. -/
def nearKg (ps : List Parcel) (r : ℤ) : ℕ :=
  ((ps.filter (fun x => decide (x.zone ≤ r))).map Parcel.kg).sum

/-! ### W1. A filtered sum is at most the full sum: R3, R4; then in `cons` R5, R6 with R7 and R8, R9 -/
example (ps : List Parcel) (r : ℤ) : nearKg ps r ≤ (ps.map Parcel.kg).sum := by
  induction ps with | nil => ?_ | cons x xs ih => ?_
  · simp [nearKg]
  simp only [nearKg, List.filter_cons] at ih ⊢
  by_cases hx : x.zone ≤ r <;> simp [hx]
  all_goals omega

/-! ### W2. Below a rising curve on the left, below a falling curve on the right: R10, R11, R12, R13 -/
example (f g : ℤ → ℕ) (hf : Monotone f) (hg : Antitone g) (a : ℤ) :
    ∀ x, cap (f x) (g x) ≤ f a + g a := by
  intro x
  rcases le_or_gt x a with h | h
  · have h1 : f x ≤ f a := hf h
    simp only [cap]
    omega
  have h1 : g x ≤ g a := hg (by omega)
  simp only [cap]
  omega

end M350Guide
