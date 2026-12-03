/- Guide for M260 (Perfect secrecy means every adversary guesses at chance).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
The entries use their own objects: a fair bit `fair`, a two-sample distribution `twoDraws`, and
functions `f`, `g` with a hypothesis `hf`; NOT the exercise's `coin`, `indGame`, `encD` and `hps`.
Part W: worked combinations on those objects.
Assumed: Lean basics (E001–E033).
-/
import Mathlib

namespace M260Guide

/-! ## Objects used by the entries (not the exercise's) -/

/-- A fair bit. -/
noncomputable def fair : PMF Bool := PMF.uniformOfFintype Bool

/-- Two independent samples from `p`. -/
noncomputable def twoDraws {α : Type} (p : PMF α) : PMF (α × α) :=
  p.bind fun a => p.bind fun b => PMF.pure (a, b)

/-! # Part R · Reference entries -/

/-! ## Two distributions are equal when they agree at every point -/

/-! ### R1. `ext a` (lemma `PMF.ext`) · goal `p = q` → context gains `a`, goal `p a = q a` -/
example {α : Type} (p q : PMF α) (h : ∀ a, p a = q a) : p = q := by
  ext a
  exact h a

/-! ### R2. `cases x <;> cases y` · context loses `x y : Bool`; goal → one goal per pair of values -/
example (P : Bool → Bool → Prop) (h : ∀ x y, P x y) (x y : Bool) : P x y := by
  cases x <;> cases y
  all_goals exact h _ _

/-! ## Evaluating a distribution at a point (`simp` applies R3, R4, R10 by itself) -/

/-! ### R3. `PMF.bind_apply` · goal: `(p.bind f) b` → a sum over the first draw -/
example {α β : Type} (p : PMF α) (f : α → PMF β) (b : β) (P : ENNReal → Prop)
    (h : P (∑' a, p a * f a b)) : P (p.bind f b) := by
  rw [PMF.bind_apply]
  exact h

/-! ### R4. `PMF.pure_apply` · goal: the probability of a point under a sure outcome → an `if`
(`open Classical in` lets the `if` in `h` be written for a type without `DecidableEq`) -/
open Classical in
example {α : Type} (x y : α) (P : ENNReal → Prop) (h : P (if y = x then 1 else 0)) :
    P (PMF.pure x y) := by
  rw [PMF.pure_apply]
  exact h

/-! ### R5. `simp [d]` · closes an equation between values of distributions on `Bool` at concrete
points: it unfolds `d`, applies R3, R4 and R10, sums over `Bool`, and does the arithmetic. -/
example : (fair.bind fun b => PMF.pure (!b)) true = fair true := by
  simp [fair]

/-! ## Rewriting a distribution -/

/-! ### R6. `unfold d` · goal: the name `d` → its body -/
example {α : Type} (p : PMF α) (P : PMF (α × α) → Prop)
    (h : P (p.bind fun a => p.bind fun b => PMF.pure (a, b))) : P (twoDraws p) := by
  unfold twoDraws
  exact h

/-! ### R7. `simp only [hf _ a]` · goal: rewrites under `fun b => …`, where `rw` cannot
`hf _ a : f ?x = f a`; the `_` is filled in separately at each place `simp` rewrites, even when the
argument mentions the bound variable `b`. A hypothesis `hq : ∀ x, F x = q` works the same way:
`simp only [hq]`. -/
example {α β : Type} (f : α → β) (g : Bool → α) (a : α) (hf : ∀ x y, f x = f y)
    (P : (Bool → β) → Prop) (h : P fun _ => f a) : P fun b => f (g b) := by
  simp only [hf _ a]
  exact h

/-! ### R8. `PMF.bind_comm` · goal: swap two draws that do not depend on each other -/
example {α β γ : Type} (p : PMF α) (q : PMF β) (f : α → β → PMF γ) (P : PMF γ → Prop)
    (h : P (q.bind fun b => p.bind fun a => f a b)) : P (p.bind fun a => q.bind fun b => f a b) := by
  rw [PMF.bind_comm]
  exact h

/-! ### R9. `PMF.bind_const` · goal: a draw whose result is never used disappears -/
example {α β : Type} (p : PMF α) (q : PMF β) (P : PMF β → Prop) (h : P q) :
    P (p.bind fun _ => q) := by
  rw [PMF.bind_const]
  exact h

/-! ## The value of the uniform distribution -/

/-! ### R10. `PMF.uniformOfFintype_apply` · goal: the uniform probability → `1 / (number of elements)` -/
example {α : Type} [Fintype α] [Nonempty α] (a : α) (P : ENNReal → Prop)
    (h : P (Fintype.card α : ENNReal)⁻¹) : P (PMF.uniformOfFintype α a) := by
  rw [PMF.uniformOfFintype_apply]
  exact h

/-! ### R11. `simp` · counts a finite type and closes the numeral goal in `ℝ≥0∞` -/
example : ((Fintype.card (Fin 3) : ℕ) : ENNReal)⁻¹ = 1 / 3 := by
  simp

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. An adversary who SEES the bit always wins: R1, R2, R5 -/
example : (fair.bind fun b => PMF.pure (b == b)) = PMF.pure true := by
  ext b
  cases b <;> simp [fair]

/-! ### W2. A sample you never use disappears: R8, then R9 under a `fun` (R7), then `PMF.bind_pure` -/
example {α β : Type} (p : PMF α) (q : PMF β) :
    (p.bind fun _ => q.bind fun b => PMF.pure b) = q := by
  rw [PMF.bind_comm]
  simp only [PMF.bind_const]
  rw [PMF.bind_pure]

/-! ### W3. One face of a fair three-sided die: R10, then R11 -/
example : PMF.uniformOfFintype (Fin 3) 0 = 1 / 3 := by
  rw [PMF.uniformOfFintype_apply]
  simp

end M260Guide
