/- Guide for M265 (Forward-mode AD with dual numbers is correct).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became. `G` is
any goal, for entries that only add a hypothesis.
The guide's `Tm` / `ev` (terms in one variable with `-` and `+`, and their value) stand in for the
exercise's expression type and its evaluator. `f g : ℝ → ℝ` are any real functions, `d e : R[ε]` any
dual numbers.
The entries use `induction t with | x => ?_ | … => ?_` so that every case shows up as a goal in the
infoview; in the exercise you may put the tactics right after each `=>` instead.
Part W: worked combinations on objects that are NOT the exercise's (`sin` instead of `exp`, a square
instead of a product).
Assumed: Lean basics (E001–E033) and E153 (dual numbers).
-/
import Mathlib

open DualNumber TrivSqZeroExt

namespace M265Guide

/-- Terms in one variable `x`, built with negation and addition. -/
inductive Tm where
  | x
  | neg (a : Tm)
  | add (a b : Tm)

/-- `ev t y` is the value of the term `t` at `x = y`, by recursion on `t`. -/
def ev : Tm → ℝ → ℝ
  | .x, y => y
  | .neg a, y => -ev a y
  | .add a b, y => ev a y + ev b y

/-! # Part R · Reference entries -/

/-! ## Induction on an expression type -/

/-! ### R1. `induction t with | x => ?_ | neg a iha => ?_ | add a b iha ihb => ?_` · goal list: one goal per constructor
Each goal replaces `t` by one constructor. A constructor with subterms adds them to the context
(`a`, `b`) with one induction hypothesis per subterm (`iha : P a`, `ihb : P b`). -/
example (P : Tm → Prop) (hx : P .x) (hn : ∀ a, P a → P (.neg a))
    (ha : ∀ a b, P a → P b → P (.add a b)) (t : Tm) : P t := by
  induction t with | x => ?_ | neg a iha => ?_ | add a b iha ihb => ?_
  · exact hx
  · exact hn a iha
  · exact ha a b iha ihb

/-! ### R2. `obtain ⟨h1, h2⟩ := ih` · context: a hypothesis `A ∧ B` → two hypotheses `h1 : A`, `h2 : B` -/
example (A B G : Prop) (ih : A ∧ B) (g : A → B → G) : G := by
  obtain ⟨h1, h2⟩ := ih
  exact g h1 h2

/-! ### R3. `simp only [ev]` · goal: `ev` applied to a constructor → that clause's right side
It works with or without the last argument: `ev (.add a b) y` → `ev a y + ev b y`, and a bare
`ev (.add a b)` → `fun y => ev a y + ev b y`. `ev a` with a variable `a` stays as it is. -/
example (a b : Tm) (y : ℝ) (P : ℝ → Prop) (h : P (ev a y + ev b y)) : P (ev (.add a b) y) := by
  simp only [ev]
  exact h

example (a b : Tm) (P : (ℝ → ℝ) → Prop) (h : P (fun y => ev a y + ev b y)) : P (ev (.add a b)) := by
  simp only [ev]
  exact h

/-! ## Components of dual numbers (E153) -/

/-! ### R4. `TrivSqZeroExt.fst_add`, `TrivSqZeroExt.snd_add` · goal: parts of a sum → sums of parts -/
example {R : Type} [Semiring R] (d e : R[ε]) (P : R → R → Prop) (h : P (fst d + fst e) (snd d + snd e)) :
    P (fst (d + e)) (snd (d + e)) := by
  rw [TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add]
  exact h

/-! ### R5. `TrivSqZeroExt.fst_mul` · goal: real part of a product → product of real parts -/
example {R : Type} [Semiring R] (d e : R[ε]) (P : R → Prop) (h : P (fst d * fst e)) :
    P (fst (d * e)) := by
  rw [TrivSqZeroExt.fst_mul]
  exact h

/-! ### R6. `DualNumber.snd_mul` · goal: ε-coefficient of a product → the product rule
Write the full name: the bare `snd_mul` is ambiguous under `open DualNumber TrivSqZeroExt`. -/
example {R : Type} [Semiring R] (d e : R[ε]) (P : R → Prop) (h : P (fst d * snd e + snd d * fst e)) :
    P (snd (d * e)) := by
  rw [DualNumber.snd_mul]
  exact h

/-! ### R7. `simp` · goal: the parts of `inl a + b • ε` → `a` and `b`; of `inl a + ε` → `a` and `1` -/
example {R : Type} [Semiring R] (a b : R) (P : R → R → Prop) (h : P a b) :
    P (fst (inl a + b • ε : R[ε])) (snd (inl a + b • ε : R[ε])) := by
  simp
  exact h

example {R : Type} [Semiring R] (a : R) (P : R → R → Prop) (h : P a 1) :
    P (fst (inl a + ε : R[ε])) (snd (inl a + ε : R[ε])) := by
  simp
  exact h

/-! ## Derivative rules (`HasDerivAt f f' x`: `f` has derivative `f'` at `x`) -/

/-! ### R8. `hasDerivAt_const x c` · a constant function has derivative `0` -/
example (x c : ℝ) : HasDerivAt (fun _ => c) 0 x := by
  exact hasDerivAt_const x c

/-! ### R9. `hasDerivAt_id x` · the identity has derivative `1` (`id` is `fun y => y`) -/
example (x : ℝ) : HasDerivAt id 1 x := by
  exact hasDerivAt_id x

/-! ### R10. `HasDerivAt.add` · context: from `hf`, `hg`, the sum rule `(f + g)' = f' + g'` -/
example (f g : ℝ → ℝ) (f' g' x : ℝ) (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) (G : Prop)
    (k : HasDerivAt (f + g) (f' + g') x → G) : G := by
  have h := hf.add hg
  exact k h

/-! ### R11. `HasDerivAt.mul` · context: the product rule `(f * g)' = f' * g x + f x * g'`
The derivative of the LEFT factor comes first. -/
example (f g : ℝ → ℝ) (f' g' x : ℝ) (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) (G : Prop)
    (k : HasDerivAt (f * g) (f' * g x + f x * g') x → G) : G := by
  have h := hf.mul hg
  exact k h

/-! ### R12. `HasDerivAt.exp` · context: the chain rule for `Real.exp`, `(exp ∘ f)' = exp (f x) * f'` -/
example (f : ℝ → ℝ) (f' x : ℝ) (hf : HasDerivAt f f' x) (G : Prop)
    (k : HasDerivAt (fun y => Real.exp (f y)) (Real.exp (f x) * f') x → G) : G := by
  have h := hf.exp
  exact k h

/-! ### R13. `HasDerivAt.congr_deriv` · goal: the derivative value → an equation between two values
`apply hf.congr_deriv` leaves `f' = g'`; `exact hf.congr_deriv (by ring)` does both in one step. -/
example (f : ℝ → ℝ) (a b x : ℝ) (hf : HasDerivAt f (b + a) x) : HasDerivAt f (a + b) x := by
  apply hf.congr_deriv
  ring

/-! ### R14. `exact` unfolds definitions to match · closes the goal
`exact` compares up to unfolding: `f + g` is `fun y => f y + g y`, `id` is `fun y => y`,
`ev (.add a b)` is `fun y => ev a y + ev b y` (R3), `snd (d + e)` is `snd d + snd e` (R4) and
`snd (inl c)` is `0`. So no `simp only` or `rw` is needed before it there. It does not do arithmetic:
`snd (inl a + ε)` unfolds to `0 + 1`, not to `1`, so that one needs `simp` first (R7). -/
example (f g : ℝ → ℝ) (f' g' x : ℝ) (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y => f y + g y) (f' + g') x := by
  exact hf.add hg

example (a b : Tm) (f' g' x : ℝ) (ha : HasDerivAt (ev a) f' x) (hb : HasDerivAt (ev b) g' x) :
    HasDerivAt (ev (.add a b)) (f' + g') x := by
  exact ha.add hb

example (x : ℝ) : HasDerivAt (ev .x) 1 x := by
  exact hasDerivAt_id x

example (f g : ℝ → ℝ) (d e : ℝ[ε]) (x : ℝ) (hf : HasDerivAt f (snd d) x) (hg : HasDerivAt g (snd e) x) :
    HasDerivAt (fun y => f y + g y) (snd (d + e)) x := by
  exact hf.add hg

example (x c : ℝ) : HasDerivAt (fun _ => c) (snd (inl c : ℝ[ε])) x := by
  exact hasDerivAt_const x c

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A chain-rule case with `sin` instead of `exp`: R7, `rw [h1]`, then `exact` with `HasDerivAt.sin`
`d` carries the value `f x` (h1) and the derivative of `f` (h2). `HasDerivAt.sin` is R12 for `Real.sin`:
it gives `Real.cos (f x) * f'`. Its statement says `f x`, so `rw [h1]` must replace `fst d` first. -/
example (f : ℝ → ℝ) (d : ℝ[ε]) (x : ℝ) (h1 : fst d = f x) (h2 : HasDerivAt f (snd d) x) :
    HasDerivAt (fun y => Real.sin (f y))
      (snd (inl (Real.sin (fst d)) + (Real.cos (fst d) * snd d) • ε)) x := by
  simp
  rw [h1]
  exact h2.sin

/-! ### W2. A square instead of a product: R6, `rw [h1]`, then R11 and R13
The dual product rule gives `fst d * snd d + snd d * fst d`; `h2.mul h2` gives
`snd d * f x + f x * snd d`, the other order, so `exact h2.mul h2` alone is a type mismatch. -/
example (f : ℝ → ℝ) (d : ℝ[ε]) (x : ℝ) (h1 : fst d = f x) (h2 : HasDerivAt f (snd d) x) :
    HasDerivAt (fun y => f y * f y) (snd (d * d)) x := by
  rw [DualNumber.snd_mul]
  rw [h1]
  exact (h2.mul h2).congr_deriv (by ring)

end M265Guide
