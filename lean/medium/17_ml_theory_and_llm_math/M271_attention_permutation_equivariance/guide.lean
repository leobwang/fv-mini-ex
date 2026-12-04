/- Guide for M271 (Attention without positions is permutation-equivariant).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (a mean instead of softmax, a
generic normalizer `N`, a scalar score `dsc` and scalar values instead of attention).
Assumed: Lean basics (E001–E033) and E151 (softmax, `unfold`).
-/
import Mathlib

open Finset Real Matrix

namespace M271Guide

/-! # Part R · Reference entries -/

/-! ## Opening a definition, then comparing denominators -/

/-- `nrm f` rescales a vector of scores so that its entries sum to `1` (when the total is not `0`). -/
noncomputable def nrm {ι : Type} [Fintype ι] (f : ι → ℝ) : ι → ℝ :=
  fun i => f i / ∑ j, f j

/-! ### R1. `unfold nrm` · goal: the name → its body; `∘` is left as it is
On the left the argument `f ∘ ⇑e` is pasted into the body unchanged. On the right `(nrm f ∘ ⇑e) i`
becomes `((fun i => …) ∘ ⇑e) i`: the body is not applied to `e i` yet. -/
example {ι : Type} [Fintype ι] (f : ι → ℝ) (e : Equiv.Perm ι) (i : ι) (P : ℝ → ℝ → Prop)
    (h : P ((f ∘ ⇑e) i / ∑ j, (f ∘ ⇑e) j) (((fun i => f i / ∑ j, f j) ∘ ⇑e) i)) :
    P (nrm (f ∘ e) i) ((nrm f ∘ e) i) := by
  unfold nrm
  exact h

/-! ### R2. `congr 1` · goal `a / b = a / c` → `b = c`
It splits `F u = F v` into `u = v` for each argument; `a = a` is closed on the spot, and so is a
goal that is already a hypothesis. -/
example (a b c : ℝ) (h : c = b) : a / b = a / c := by
  congr 1
  exact h.symm

/-! It unfolds `(fun i => …) ∘ ⇑e` at `i` on its own to find the `/`. -/
example {ι : Type} (a b c : ℝ) (e : Equiv.Perm ι) (i : ι) (h : c = b) :
    a / b = ((fun _ => a / c) ∘ ⇑e) i := by
  congr 1
  exact h.symm

/-! ## Reindexing a sum by a permutation -/

/-! ### R3. `exact Fintype.sum_equiv e _ _ (fun _ => rfl)` · closes `∑ i, f (e i) = ∑ i, f i`
`Fintype.sum_equiv e f g (h : ∀ x, f x = g (e x)) : ∑ x, f x = ∑ x, g x`. Lean reads `f` and `g`
off the goal; `rfl` proves each `f x = g (e x)`. It also sees through `(f ∘ ⇑e) i`. -/
example {ι : Type} [Fintype ι] (f : ι → ℝ) (e : Equiv.Perm ι) :
    ∑ i, exp (f (e i)) = ∑ i, exp (f i) := by
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

example {ι : Type} [Fintype ι] (f : ι → ℝ) (e : Equiv.Perm ι) :
    ∑ i, (f ∘ ⇑e) i = ∑ i, f i := by
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

/-! ### R4. `refine Fintype.sum_equiv e _ _ (fun j => ?_)` · goal: two sums → one term `F j = G (e j)`
Use it when the terms are not equal by `rfl`: the `?_` is left for you, with `j` in the context. -/
example {ι V : Type} [Fintype ι] [AddCommMonoid V] (F G : ι → V) (e : Equiv.Perm ι)
    (h : ∀ j, F j = G (e j)) : ∑ j, F j = ∑ j, G j := by
  refine Fintype.sum_equiv e _ _ (fun j => ?_)
  exact h j

/-- `wsum F` is the sum of all the terms `F j`. -/
def wsum {ι V : Type} [Fintype ι] [AddCommMonoid V] (F : ι → V) : V := ∑ j, F j

/-! It sees through a definition whose body is a sum, and through `∘`: no `unfold` is needed first. -/
example {ι V : Type} [Fintype ι] [AddCommMonoid V] (F : ι → V) (G : ι → ι → V) (e : Equiv.Perm ι)
    (a : ι) (h : ∀ j, F j = G (e a) (e j)) : wsum F = ((fun a => wsum (G a)) ∘ ⇑e) a := by
  refine Fintype.sum_equiv e _ _ (fun j => ?_)
  exact h j

/-! ## Matching a function argument -/

/-- `dsc y a j` is a scalar "score" of position `j` seen from position `a`. -/
def dsc {ι : Type} (y : ι → ℝ) (a j : ι) : ℝ := y a * y j

/-! ### R5. `have hs : (fun j => …) = (fun j => …) ∘ ⇑e := rfl` · context gains `hs`
`rfl` proves an equation whose two sides become the same term once definitions are unfolded:
here both sides of `hs` at `j` are `y (e a) * y (e j)`. -/
example {ι : Type} (y : ι → ℝ) (e : Equiv.Perm ι) (a : ι) (G : Prop)
    (g : (fun j => dsc (y ∘ e) a j) = (fun j => dsc y (e a) j) ∘ e → G) : G := by
  have hs : (fun j => dsc (y ∘ e) a j) = (fun j => dsc y (e a) j) ∘ e := rfl
  exact g hs

/-! ### R6. `rw [hs]` with `hs : (fun j => …) = φ` · goal: that whole `fun` → `φ`
The `fun j => …` must appear in the goal letter for letter, here as the argument of `N`. -/
example {ι : Type} (y : ι → ℝ) (e : Equiv.Perm ι) (a b : ι) (N : (ι → ℝ) → ι → ℝ)
    (P : ℝ → Prop) (hs : (fun j => dsc (y ∘ e) a j) = (fun j => dsc y (e a) j) ∘ e)
    (h : P (N ((fun j => dsc y (e a) j) ∘ ⇑e) b)) : P (N (fun j => dsc (y ∘ e) a j) b) := by
  rw [hs]
  exact h

/-! ### R7. `rw [hN]` with `hN : ∀ z, N (z ∘ ⇑e) = N z ∘ ⇑e` · goal: `N (z ∘ ⇑e) b` → `(N z ∘ ⇑e) b`
`hN` is the shape of a theorem proved earlier in the file. `rw` finds `z` itself. -/
example {ι : Type} (e : Equiv.Perm ι) (z : ι → ℝ) (b : ι) (N : (ι → ℝ) → ι → ℝ)
    (hN : ∀ z : ι → ℝ, N (z ∘ ⇑e) = N z ∘ ⇑e) (P : ℝ → Prop) (h : P ((N z ∘ ⇑e) b)) :
    P (N (z ∘ e) b) := by
  rw [hN]
  exact h

/-! ### R8. `rfl` · closes `(F ∘ ⇑e) j • (v ∘ ⇑e) j = F (e j) • v (e j)`
`rw` tries `rfl` after rewriting, but only up to reducible definitions, and `∘` is not one of them;
the tactic `rfl` unfolds it. -/
example {ι V : Type} [AddCommMonoid V] [Module ℝ V] (F : ι → ℝ) (v : ι → V) (e : Equiv.Perm ι)
    (j : ι) : (F ∘ ⇑e) j • (v ∘ ⇑e) j = F (e j) • v (e j) := by
  rfl

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-- The mean of a vector over a finite index type. -/
noncomputable def mean {ι : Type} [Fintype ι] (y : ι → ℝ) : ℝ :=
  (∑ i, y i) / Fintype.card ι

/-! ### W1. A permuted vector has the same mean: R1, R2, R3 -/
example {m : ℕ} (y : Fin (m + 1) → ℝ) (e : Equiv.Perm (Fin (m + 1))) : mean (y ∘ e) = mean y := by
  unfold mean
  congr 1
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

/-- A weighted sum of the values `y j`, with the weights a normalizer `N` gives to the scores
`dsc y a j` seen from position `a`. -/
def wavg {m : ℕ} (N : (Fin (m + 1) → ℝ) → Fin (m + 1) → ℝ) (y : Fin (m + 1) → ℝ)
    (a : Fin (m + 1)) : ℝ :=
  ∑ j, N (fun j => dsc y a j) j • y j

/-! ### W2. If `N` commutes with permutations, so does `wavg N`
Chain: `funext a` (TACTIC_STATES), R4, R5, R6 → R7, R8. -/
example {m : ℕ} (N : (Fin (m + 1) → ℝ) → Fin (m + 1) → ℝ) (y : Fin (m + 1) → ℝ)
    (e : Equiv.Perm (Fin (m + 1))) (hN : ∀ z : Fin (m + 1) → ℝ, N (z ∘ ⇑e) = N z ∘ ⇑e) :
    wavg N (y ∘ e) = wavg N y ∘ e := by
  funext a
  refine Fintype.sum_equiv e _ _ (fun j => ?_)
  have hs : (fun j => dsc (y ∘ e) a j) = (fun j => dsc y (e a) j) ∘ e := rfl
  rw [hs, hN]
  rfl

end M271Guide
