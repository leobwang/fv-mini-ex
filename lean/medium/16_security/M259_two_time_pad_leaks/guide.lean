/- Guide for M259 (Reusing a pad leaks the message difference).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (a fair coin `Bool`, `ZMod 3`).
Assumed: Lean basics (E001–E033); E150 (`unfold`, one `rw` per occurrence of an earlier theorem);
M258 (`PMF`, `PMF.uniformOfFintype`, `PMF.map`).
-/
import Mathlib

namespace M259Guide

/-! # Part R · Reference entries -/

/-! ## Opening a definition and composing maps -/

/-! ### R1. `unfold D` · goal: the name `D` → its body, arguments filled in
`PMF α` is a probability distribution on `α`; `PMF.uniformOfFintype α` gives every element of a
finite `α` the same mass. -/
noncomputable def coinPair : PMF (Bool × Bool) :=
  (PMF.uniformOfFintype Bool).map fun b => (b, !b)
example (P : PMF (Bool × Bool) → Prop)
    (h : P ((PMF.uniformOfFintype Bool).map fun b => (b, !b))) : P coinPair := by
  unfold coinPair
  exact h

/-! ### R2. `PMF.map_comp` · `map g (map f p) = map (g ∘ f) p` · goal: two maps → one map
`PMF.map f p` is the distribution of `f a` when `a` is drawn from `p`. -/
example {α β γ : Type} (p : PMF α) (f : α → β) (g : β → γ) (P : PMF γ → Prop)
    (h : P (PMF.map (g ∘ f) p)) : P (PMF.map g (PMF.map f p)) := by
  rw [PMF.map_comp]
  exact h

/-! ## Showing a function is constant -/

/-! ### R3. `funext x` · goal `f = g` (functions) → context gains `x`, goal `f x = g x` -/
example {α β : Type} (f g : α → β) (h : ∀ x, f x = g x) : f = g := by
  funext x
  exact h x

/-! ### R4. `Function.comp_apply`, `Function.const_apply` · goal: `(g ∘ f) x` → `g (f x)`,
`Function.const α b x` → `b` (`simp` applies both by itself) -/
example {α β γ : Type} (f : α → β) (g : β → γ) (b : γ) (x : α) (h : g (f x) = b) :
    (g ∘ f) x = Function.const α b x := by
  simp only [Function.comp_apply, Function.const_apply]
  exact h

/-! ### R5. `add_sub_add_right_eq_sub` · `a + c - (b + c) = a - b` · goal: a common summand cancels
`simp` applies it by itself once the definitions that hide the `+ c` are named: `simp [D]`. -/
example {A : Type} [AddGroup A] (a b c : A) (P : A → Prop) (h : P (a - b)) :
    P (a + c - (b + c)) := by
  rw [add_sub_add_right_eq_sub]
  exact h

/-! ### R6. `PMF.map_const` · `map (Function.const α b) p = pure b` · goal: map of a constant → point mass
`PMF.pure b` gives all the mass to `b`. For `rw [PMF.map_const]` the function must be written literally as
`Function.const α b`. -/
example {α β : Type} (p : PMF α) (b : β) (P : PMF β → Prop) (h : P (PMF.pure b)) :
    P (PMF.map (Function.const α b) p) := by
  rw [PMF.map_const]
  exact h

/-! ## Refuting a universal statement -/

/-! ### R7. `intro h` on `¬ Q` · goal `¬ Q` → context gains `h : Q`, goal `False` -/
example (Q : Prop) (hq : Q → False) : ¬ Q := by
  intro h
  exact hq h

/-! ### R8. `obtain ⟨y, hy⟩ := exists_ne x` · context gains `y` and `hy : y ≠ x`
`exists_ne : ∀ [Nontrivial α] (x : α), ∃ y, y ≠ x`. `Nontrivial α` says `α` has two different elements. -/
example {α : Type} [Nontrivial α] (x : α) (G : Prop) (h : ∀ y, y ≠ x → G) : G := by
  obtain ⟨y, hy⟩ := exists_ne x
  exact h y hy

/-! ### R9. `have h1 := congrArg F e` · context gains `h1 : F a = F b` from `e : a = b`
For a `PMF`, `F` can be `PMF.map g`: equal distributions have equal images. -/
example {α β : Type} (p q : PMF α) (g : α → β) (e : p = q) (G : Prop)
    (h : PMF.map g p = PMF.map g q → G) : G := by
  have h1 := congrArg (PMF.map g) e
  exact h h1

/-! ### R10. `rw [hf] at h1` with `hf : ∀ x, F x = K x` · hypothesis `h1`: the first match only
The first match fixes `x`; a second `rw [hf] at h1` rewrites the next one. An earlier `theorem` works
the same way. -/
example (F K : ℕ → ℕ) (hf : ∀ x, F x = K x) (a b : ℕ) (h1 : F a = F b) (G : Prop)
    (h : K a = K b → G) : G := by
  rw [hf] at h1
  rw [hf] at h1
  exact h h1

/-! ## Comparing two point masses -/

/-! ### R11. `have h2 := DFunLike.congr_fun h1 x` · context gains `h2 : p x = q x` from `h1 : p = q`
A `PMF` is a function from outcomes to masses, so equal distributions give equal masses at `x`. -/
example {α : Type} (p q : PMF α) (x : α) (h1 : p = q) (G : Prop) (h : p x = q x → G) : G := by
  have h2 := DFunLike.congr_fun h1 x
  exact h h2

/-! ### R12. `simp at h2` with `PMF.pure_apply` · hypothesis: `pure a x` → `if x = a then 1 else 0`,
and `simp` settles the `if`s: `1 = if x = a then 1 else 0` becomes `x = a` -/
example {α : Type} (a x : α) (h2 : PMF.pure x x = PMF.pure a x) (G : Prop) (h : x = a → G) : G := by
  rw [PMF.pure_apply, PMF.pure_apply] at h2
  simp at h2
  exact h h2

/-! ### R13. `exact hx h2` with `hx : a ≠ b`, `h2 : a = b` · goal `False` closed
`a ≠ b` means `a = b → False`, so `hx` applied to `h2` proves `False`. -/
example {α : Type} (a b : α) (hx : a ≠ b) (h2 : a = b) : False := by
  exact hx h2

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A fair coin and its flip always differ: R1, R2, then R3 and `simp`, then `rw` and R6
`!=` is "not equal" on `Bool`. -/
example : coinPair.map (fun c => c.1 != c.2) = PMF.pure true := by
  unfold coinPair
  rw [PMF.map_comp]
  have h : (fun c : Bool × Bool => c.1 != c.2) ∘ (fun b => (b, !b)) = Function.const Bool true := by
    funext b
    simp
  rw [h]
  rw [PMF.map_const]

/-! ### W2. Two different point masses are different distributions: R7, R11, R12 -/
example : PMF.pure (0 : ZMod 3) ≠ PMF.pure 1 := by
  intro h
  have h2 := DFunLike.congr_fun h 0
  simp at h2

end M259Guide
