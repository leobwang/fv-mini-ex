/- Guide for M409 (Leapfrog is time-reversible).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on maps that are NOT the exercise's (a drift with a shear, a decay step).
Assumed: Lean basics.
-/
import Mathlib

namespace M409Guide

/-! # Part R · Reference entries -/

/-! ## From an equation of functions to equations of numbers -/

/-! ### R1. `funext s` · goal `f = g` (functions) → `f s = g s`; context gains `s` -/
example {α β : Type} (f g : α → β) (h : ∀ x, f x = g x) : f = g := by
  funext s
  exact h s

/-! ### R2. `ext` on a pair (lemma `Prod.ext`) · goal `s = t` → one goal per component -/
example (s t : ℝ × ℝ) (h₁ : s.1 = t.1) (h₂ : s.2 = t.2) : s = t := by
  ext
  exacts [h₁, h₂]

/-! ### R3. `simp only [d, Function.comp_apply, id_eq]` · goal: unfold `∘`, `id` and your map `d`
Here `d` is `drift`, whose body has a `let`; it is substituted, and `(a, b).1` becomes `a`. -/
def drift (g : ℝ → ℝ) (c : ℝ) (s : ℝ × ℝ) : ℝ × ℝ :=
  let x' := s.1 + c
  (x', s.2 + g x')
example (g : ℝ → ℝ) (c : ℝ) (s : ℝ × ℝ) (k : ℝ × ℝ → ℝ × ℝ) (P : ℝ → ℝ → Prop)
    (h : P ((k s).2 + g ((k s).1 + c)) s.2) : P ((drift g c ∘ k) s).2 (id s).2 := by
  simp only [drift, Function.comp_apply, id_eq]
  exact h

/-! ### R4. `ring_nf` · goal: ring normal form everywhere, also inside `F (…)` for an unknown `F`
It closes the goal when both sides get the same normal form. -/
example (F : ℝ → ℝ) (x c : ℝ) (P : ℝ → Prop) (h : P (F x)) : P (F (x + c - c)) := by
  ring_nf
  exact h

example (F : ℝ → ℝ) (x y c : ℝ) : y + F x - F (x + c - c) = y := by
  ring_nf

/-! ## Using an equation of functions -/

/-! ### R5. `have key : ∀ x, … := by intro x; …` · context gains a fact you can `rw` with at any `x` -/
example {α : Type} (f : α → α) (P : α → Prop) (t : ∀ x, f (f x) = x) (y : α) (h : P (f y)) :
    P (f (f (f y))) := by
  have key : ∀ x, f (f (f x)) = f x := by
    intro x
    exact t (f x)
  rw [key]
  exact h

/-! ### R6. `congrFun` · from `H : f = g`, the context gains `f x = g x` -/
example {α β : Type} (f g : α → β) (H : f = g) (x : α) (P : Prop) (k : f x = g x → P) : P := by
  have hx := congrFun H x
  exact k hx

/-! ### R7. `simp only [lemmas] at hx` · context: R3 applied to a hypothesis (`at hx ⊢`: and the goal) -/
example {α : Type} (f g : α → α) (x : α) (P : Prop) (hx : (f ∘ g) x = id x) (k : f (g x) = x → P) :
    P := by
  simp only [Function.comp_apply, id_eq] at hx
  exact k hx

/-! ### R8. `congrArg f` · from `H : a = b`, the context gains `f a = f b`
With `f = Prod.fst` it keeps the first component of an equation of pairs. -/
example {α β : Type} (f : α → β) (a b : α) (H : a = b) (P : Prop) (k : f a = f b → P) : P := by
  have h2 := congrArg f H
  exact k h2

example (s t : ℝ × ℝ) (H : s = t) (P : Prop) (k : s.1 = t.1 → P) : P := by
  have h1 := congrArg Prod.fst H
  exact k h1

/-! ### R9. `simpa only [d, neg_neg] using h2` · closes the goal: simplifies goal and `h2`, then matches
`mirror` negates the first component, so `mirror (mirror a)` simplifies to `a`. -/
def mirror (s : ℝ × ℝ) : ℝ × ℝ := (-s.1, s.2)
example (a b : ℝ × ℝ) (h2 : mirror (mirror a) = mirror b) : a = mirror b := by
  simpa only [mirror, neg_neg] using h2

/-! ## Repeating a step `n` times: `f^[n]` -/

/-! ### R10. `induction n with …` · goal `P n` → base case `P 0`, and step `P (n + 1)` with `ih : P n` -/
example (P : ℕ → Prop) (h0 : P 0) (hs : ∀ n, P n → P (n + 1)) (n : ℕ) : P n := by
  induction n with
  | zero => ?_
  | succ n ih => ?_
  exacts [h0, hs n ih]

/-! ### R11. `simp [d]` on zero steps · `f^[0]` is `id`, so only the maps around it are left -/
example (f : ℝ × ℝ → ℝ × ℝ) (s : ℝ × ℝ) : (mirror ∘ f^[0] ∘ mirror) s = s := by
  simp [mirror]

/-! ### R12. `Function.iterate_succ_apply'` · `f^[n + 1] x = f (f^[n] x)` · goal: peel off the LAST step
Give the arguments `f n x` to choose which run is peeled. -/
example {α : Type} (f : α → α) (n : ℕ) (x : α) (P : α → Prop) (h : P (f (f^[n] x))) :
    P (f^[n + 1] x) := by
  rw [Function.iterate_succ_apply' f n x]
  exact h

/-! ### R13. `Function.iterate_succ_apply` · `f^[n + 1] x = f^[n] (f x)` · goal: peel off the FIRST step -/
example {α : Type} (f : α → α) (n : ℕ) (x : α) (P : α → Prop) (h : P (f^[n] (f x))) :
    P (f^[n + 1] x) := by
  rw [Function.iterate_succ_apply]
  exact h

/-! ## The contradiction -/

/-! ### R14. `pow_eq_zero_iff`, `linear_combination` · `a ^ 2 = 0 ↔ a = 0`; prove `a ^ 2 = 0` from `h1` -/
example (a b : ℝ) (ha : a ≠ 0) (h1 : b + a * a = b) : False := by
  apply ha
  rw [← pow_eq_zero_iff two_ne_zero]
  linear_combination h1

/-! # Part W · Worked combinations (not the exercise's maps) -/

/-! ### W1. A map and its inverse, one state at a time: R1, R2, R3, R4 -/
def undrift (g : ℝ → ℝ) (c : ℝ) (s : ℝ × ℝ) : ℝ × ℝ := (s.1 - c, s.2 - g s.1)
example (g : ℝ → ℝ) (c : ℝ) : drift g c ∘ undrift g c = id := by
  funext s
  ext
  all_goals simp only [drift, undrift, Function.comp_apply, id_eq]
  all_goals ring_nf

/-! ### W2. `n` steps of `g`, then `n` steps of `f` that undoes it: R10, R12, R13
The last step of `g` meets the first step of `f`, and `key` cancels them. -/
example {α : Type} (f g : α → α) (key : ∀ x, f (g x) = x) (n : ℕ) (x : α) :
    f^[n] (g^[n] x) = x := by
  induction n with
  | zero => ?_
  | succ n ih => ?_
  rfl
  rw [Function.iterate_succ_apply' g n x]
  rw [Function.iterate_succ_apply]
  rw [key]
  exact ih

/-! ### W3. A step that `-c` does not undo: R8, R7, R14 -/
def decay (c : ℝ) (s : ℝ × ℝ) : ℝ × ℝ := (s.1 - c * s.1, s.2)
example (c : ℝ) (hc : c ≠ 0) : ¬ ∀ s : ℝ × ℝ, decay (-c) (decay c s) = s := by
  intro H
  have h1 := congrArg Prod.fst (H (3, 0))
  simp only [decay] at h1
  apply hc
  rw [← pow_eq_zero_iff two_ne_zero]
  linear_combination -h1 / 3

end M409Guide
