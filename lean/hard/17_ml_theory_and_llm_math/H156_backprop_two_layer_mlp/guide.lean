/- Guide for H156 (Backpropagation computes the gradient of a 2-layer MLP).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
`G` is any goal; an entry that only adds a hypothesis shows it and leaves `G` alone.
Part W: worked combinations on objects that are NOT the exercise's (a moving vector instead of a
moving matrix, the line `c + t * d`, sums of products of lines, a half square shifted by 2, a
matrix unit of size 3).
Assumed: Lean basics (E001–E033) and M264 (`HasDerivAt`, `hasDerivAt_mul_const`, `.const_add`,
`HasDerivAt.fun_sum`, `HasDerivAt.congr_deriv`), which come back here as R4, R5, R9 and R10.
-/
import Mathlib

open Finset Real Matrix

namespace H156Guide

/-! # Part R · Reference entries -/

/-! ## A matrix moving on a line: `(A + t • B) *ᵥ u`, entry by entry
`rw` cannot rewrite under `fun t => …` (the pattern mentions the bound `t`); `simp only` can. -/

/-! ### R1. `simp only [Matrix.add_mulVec]` · goal: `(A + B) *ᵥ u` → `A *ᵥ u + B *ᵥ u`, under `fun t` too
`Matrix.add_mulVec A B u : (A + B) *ᵥ u = A *ᵥ u + B *ᵥ u`. -/
example {ι κ : Type} [Fintype κ] (A B : Matrix ι κ ℝ) (u : κ → ℝ) (j : ι) (P : (ℝ → ℝ) → Prop)
    (h : P (fun t => (A *ᵥ u + (t • B) *ᵥ u) j)) : P (fun t => ((A + t • B) *ᵥ u) j) := by
  simp only [Matrix.add_mulVec]
  exact h

/-! ### R2. `simp only [Matrix.smul_mulVec]` · goal: `(c • B) *ᵥ u` → `c • B *ᵥ u`
`Matrix.smul_mulVec c B u : (c • B) *ᵥ u = c • B *ᵥ u`; `c • B *ᵥ u` reads `c • (B *ᵥ u)`. -/
example {ι κ : Type} [Fintype κ] (B : Matrix ι κ ℝ) (u : κ → ℝ) (j : ι) (P : (ℝ → ℝ) → Prop)
    (h : P (fun t => (t • B *ᵥ u) j)) : P (fun t => ((t • B) *ᵥ u) j) := by
  simp only [Matrix.smul_mulVec]
  exact h

/-! ### R3. `simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]` · goal: entry `j` of `u + c • r`
→ `u j + c * r j`
`Pi.add_apply : (u + r) j = u j + r j`, `Pi.smul_apply : (c • r) j = c • r j` and
`smul_eq_mul : c • a = c * a` (for numbers `•` is `*`). These hold by definition, so `exact` does
not need this step (W1); use it to see the line `a + t * c` in the goal. -/
example {ι : Type} (u r : ι → ℝ) (j : ι) (P : (ℝ → ℝ) → Prop)
    (h : P (fun t => u j + t * r j)) : P (fun t => (u + t • r) j) := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact h

/-! ### R4. `exact hasDerivAt_mul_const c` · closes `HasDerivAt (fun t => t * c) c x`
`hasDerivAt_mul_const c : HasDerivAt (fun x => x * c) c x`: the slope of `t ↦ t * c` is `c`. -/
example (c x : ℝ) : HasDerivAt (fun t : ℝ => t * c) c x := by
  exact hasDerivAt_mul_const c

/-! ### R5. `exact h.const_add a` · closes `HasDerivAt (fun t => a + f t) f' x` from `h`
`HasDerivAt.const_add a : HasDerivAt f f' x → HasDerivAt (fun x => a + f x) f' x`. With R4
inside it, `(hasDerivAt_mul_const _).const_add _` proves that `t ↦ a + t * c` has slope `c`. -/
example (a c : ℝ) : HasDerivAt (fun t : ℝ => a + t * c) c 0 := by
  exact (hasDerivAt_mul_const c).const_add a

/-! ## The chain rule at a stated point -/

/-! ### R6. `refine (hg a).comp_of_eq x hf ?_` · goal: `HasDerivAt (fun t => g (f t)) (g' a * f') x`
→ `a = f x`
`HasDerivAt.comp_of_eq x : HasDerivAt g g' y → HasDerivAt f f' x → y = f x →
HasDerivAt (g ∘ f) (g' * f') x`. You choose the point `a` where `g` is differentiated; the last
argument proves it is where `f` sits at `x`. `g ∘ f` and `fun t => g (f t)` are the same function. -/
example (g g' f : ℝ → ℝ) (f' a x : ℝ) (hg : ∀ z, HasDerivAt g (g' z) z) (hf : HasDerivAt f f' x)
    (ha : a = f x) : HasDerivAt (fun t => g (f t)) (g' a * f') x := by
  refine (hg a).comp_of_eq x hf ?_
  exact ha

/-! ### R7. `simp only [zero_smul, add_zero]` · goal: `A + 0 • B` → `A`, inside any expression
`zero_smul : 0 • B = 0` and `add_zero : A + 0 = A`. When both sides of an `=` become the same,
`simp only` closes the goal. -/
example {ι κ : Type} [Fintype κ] (A B : Matrix ι κ ℝ) (u : κ → ℝ) (j : ι) :
    (A *ᵥ u) j = ((A + (0 : ℝ) • B) *ᵥ u) j := by
  simp only [zero_smul, add_zero]

/-! ## Products, sums, and matching the stated derivative -/

/-! ### R8. `have h := hc.mul hd` · context gains the product rule
`HasDerivAt.mul : HasDerivAt c c' x → HasDerivAt d d' x → HasDerivAt (c * d) (c' * d x + c x * d') x`.
The function prints as `c * d` (pointwise product); `c x` and `d x` are the values at the point. -/
example (c d : ℝ → ℝ) (c' d' x : ℝ) (hc : HasDerivAt c c' x) (hd : HasDerivAt d d' x) (G : Prop)
    (g : HasDerivAt (c * d) (c' * d x + c x * d') x → G) : G := by
  have h := hc.mul hd
  exact g h

/-! ### R9. `have h := HasDerivAt.fun_sum (fun j (_ : j ∈ univ) => hF j)` · context gains the sum rule
`HasDerivAt.fun_sum : (∀ i ∈ u, HasDerivAt (F i) (F' i) x) →
HasDerivAt (fun y => ∑ i ∈ u, F i y) (∑ i ∈ u, F' i) x`. `(_ : j ∈ univ)` names the finset. -/
example {ι : Type} [Fintype ι] (F : ι → ℝ → ℝ) (F' : ι → ℝ) (x : ℝ)
    (hF : ∀ j, HasDerivAt (F j) (F' j) x) (G : Prop)
    (g : HasDerivAt (fun t => ∑ j, F j t) (∑ j, F' j) x → G) : G := by
  have h := HasDerivAt.fun_sum (fun j (_ : j ∈ univ) => hF j)
  exact g h

/-- `tot F t` adds up the values `F j t`: a definition for `refine` to see through (R10). -/
noncomputable def tot {ι : Type} [Fintype ι] (F : ι → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ j, F j t

/-! ### R10. `refine h.congr_deriv ?_` · goal: `HasDerivAt f E x` → `D = E`, from `h : HasDerivAt f D x`
`HasDerivAt.congr_deriv : HasDerivAt f f' x → f' = g' → HasDerivAt f g' x`. `h`'s function may be
the goal's with definitions unfolded: below `h` has `∑ j, F j t`, the goal has `tot F t`. -/
example {ι : Type} [Fintype ι] (F : ι → ℝ → ℝ) (D E x : ℝ)
    (h : HasDerivAt (fun t => ∑ j, F j t) D x) (hD : D = E) :
    HasDerivAt (fun t => tot F t) E x := by
  refine h.congr_deriv ?_
  exact hD

/-! ## Rearranging the backward pass -/

/-- `pair u r` is the outer product of two vectors, entry `(j, k)` = `u j * r k`. -/
def pair {ι κ : Type} (u : ι → ℝ) (r : κ → ℝ) : Matrix ι κ ℝ :=
  vecMulVec u r

/-- `twice u` doubles every entry of `u`. -/
def twice {ι : Type} (u : ι → ℝ) : ι → ℝ :=
  fun j => 2 * u j

/-! ### R11. `unfold pair twice` · goal: each listed name → its body, in one step -/
example {ι κ : Type} (u : ι → ℝ) (r : κ → ℝ) (j : ι) (k : κ) (P : ℝ → Prop)
    (h : P (vecMulVec (fun j => 2 * u j) r j k)) : P (pair (twice u) r j k) := by
  unfold pair twice
  exact h

/-! ### R12. `simp only [Matrix.vecMulVec_apply]` · goal: `vecMulVec u r j k` → `u j * r k`
`Matrix.vecMulVec_apply u r j k : vecMulVec u r j k = u j * r k`. -/
example {ι κ : Type} (u : ι → ℝ) (r : κ → ℝ) (j : ι) (k : κ) (P : ℝ → Prop)
    (h : P (u j * r k)) : P (vecMulVec u r j k) := by
  simp only [Matrix.vecMulVec_apply]
  exact h

/-! ### R13. `simp only [Matrix.mulVec, dotProduct]` · goal: `(A *ᵥ u) j` → `∑ k, A j k * u k`
`Matrix.mulVec` and `dotProduct` are definitions; listing them unfolds them. -/
example {ι κ : Type} [Fintype κ] (A : Matrix ι κ ℝ) (u : κ → ℝ) (j : ι) (P : ℝ → Prop)
    (h : P (∑ k, A j k * u k)) : P ((A *ᵥ u) j) := by
  simp only [Matrix.mulVec, dotProduct]
  exact h

/-! ### R14. `simp only [Finset.mul_sum]` · goal: `c * ∑ j, f j` → `∑ j, c * f j`, nested sums too
`Finset.mul_sum s f c : c * ∑ i ∈ s, f i = ∑ i ∈ s, c * f i`. -/
example {ι κ : Type} [Fintype ι] [Fintype κ] (c : ℝ) (u : ι → ℝ) (A : Matrix ι κ ℝ)
    (P : ℝ → Prop) (h : P (∑ j, ∑ k, c * (u j * A j k))) :
    P (c * ∑ j, u j * ∑ k, A j k) := by
  simp only [Finset.mul_sum]
  exact h

/-! ### R15. `simp only [mul_add, Finset.sum_add_distrib]` · goal: `∑ j, c * (f j + g j)` →
`∑ j, c * f j + ∑ j, c * g j`
`mul_add : a * (b + c) = a * b + a * c` and
`Finset.sum_add_distrib : ∑ i ∈ s, (f i + g i) = ∑ i ∈ s, f i + ∑ i ∈ s, g i`. -/
example {ι : Type} [Fintype ι] (c : ℝ) (u r : ι → ℝ) (P : ℝ → Prop)
    (h : P (∑ j, c * u j + ∑ j, c * r j)) : P (∑ j, c * (u j + r j)) := by
  simp only [mul_add, Finset.sum_add_distrib]
  exact h

/-! ### R16. `rw [add_comm]` · goal: the first `a + b` it meets → `b + a`
`add_comm a b : a + b = b + a`. With no arguments it rewrites the first sum it finds, here the
left side of the equation; `rw [add_comm a]` would pick a specific one. -/
example (a b c d : ℝ) (h : b + a = c + d) : a + b = c + d := by
  rw [add_comm]
  exact h

/-! ### R17. `congr 1` · goal list: `a + b = c + d` → `a = c` and `b = d`
It strips one layer, the `+`, and asks for the two pieces separately. Use it only when the
pieces really match: `congr 1` on `a + b = b + a` leaves the false goals `a = b` and `b = a`. -/
example (a b c d : ℝ) (h1 : c = a) (h2 : d = b) : a + b = c + d := by
  congr 1
  · exact h1.symm
  · exact h2.symm

/-! ### R18. `refine Finset.sum_congr rfl fun j _ => ?_` · goal: `∑ j, f j = ∑ j, g j` → `f j = g j`
`Finset.sum_congr : s₁ = s₂ → (∀ x ∈ s₂, f x = g x) → s₁.sum f = s₂.sum g`. `rfl` says both sums run
over the same indices; `j` and the unused `j ∈ univ` are the new context. For a double sum, nest
it: `fun j _ => Finset.sum_congr rfl fun k _ => ?_`. -/
example {ι : Type} [Fintype ι] (f g : ι → ℝ) (h : ∀ j, f j = g j) :
    ∑ j, f j = ∑ j, g j := by
  refine Finset.sum_congr rfl fun j _ => ?_
  exact h j

/-! ## The loss: subtract, square, halve -/

/-! ### R19. `have h2 := h.sub_const c` · context gains `HasDerivAt (fun t => f t - c) f' x`
`HasDerivAt.sub_const c : HasDerivAt f f' x → HasDerivAt (fun x => f x - c) f' x`. -/
example (f : ℝ → ℝ) (f' x c : ℝ) (h : HasDerivAt f f' x) (G : Prop)
    (g : HasDerivAt (fun t => f t - c) f' x → G) : G := by
  have h2 := h.sub_const c
  exact g h2

/-! ### R20. `have h2 := h.pow n` · context gains the power rule
`HasDerivAt.pow : HasDerivAt f f' x → ∀ n, HasDerivAt (f ^ n) (↑n * f x ^ (n - 1) * f') x`. The
exponent `n` is a natural number: `↑n` is its cast into `ℝ`, and `n - 1` is not evaluated. -/
example (f : ℝ → ℝ) (f' x : ℝ) (h : HasDerivAt f f' x) (G : Prop)
    (g : HasDerivAt (f ^ 2) (((2 : ℕ) : ℝ) * f x ^ (2 - 1) * f') x → G) : G := by
  have h2 := h.pow 2
  exact g h2

/-! ### R21. `have h2 := h.div_const d` · context gains `HasDerivAt (fun t => f t / d) (f' / d) x`
`HasDerivAt.div_const : HasDerivAt c c' x → ∀ d, HasDerivAt (fun x => c x / d) (c' / d) x`. -/
example (f : ℝ → ℝ) (f' x : ℝ) (h : HasDerivAt f f' x) (G : Prop)
    (g : HasDerivAt (fun t => f t / 2) (f' / 2) x → G) : G := by
  have h2 := h.div_const 2
  exact g h2

/-! ### R22. `ring` · closes `↑2 * a ^ (2 - 1) * b / 2 = a * b`
`ring` evaluates the cast numeral `↑2` and the natural-number exponent `2 - 1` itself, so the
output of R20 needs no clean-up first. -/
example (a b : ℝ) : ((2 : ℕ) : ℝ) * a ^ (2 - 1) * b / 2 = a * b := by
  ring

/-! ## One weight at a time -/

/-! ### R23. `simp only [smul_zero, add_zero] at h` · context: in `h`, `w + t • 0` → `w`
`smul_zero : c • 0 = 0` (compare `zero_smul : 0 • B = 0` in R7) and `add_zero`. `at h` rewrites
the hypothesis, under `fun t` too. -/
example {ι : Type} (u : ι → ℝ) (f : (ι → ℝ) → ℝ) (D x : ℝ)
    (h : HasDerivAt (fun t : ℝ => t * f (u + t • (0 : ι → ℝ))) D x) :
    HasDerivAt (fun t : ℝ => t * f u) D x := by
  simp only [smul_zero, add_zero] at h
  exact h

/-! ### R24. `simp [Pi.single_apply]` · closes `∑ j, f j * Pi.single i 1 j + ∑ j, u j * 0 j = f i`
`Pi.single i c` is the vector with `c` at index `i` and `0` elsewhere;
`Pi.single_apply : Pi.single i c j = if j = i then c else 0`. `simp` then keeps the `i`-th term;
it clears a sum of `… * 0` (here `(0 : ι → ℝ) j`) by itself. -/
example {ι : Type} [Fintype ι] [DecidableEq ι] (f u : ι → ℝ) (i : ι) :
    ∑ j, f j * (Pi.single i (1 : ℝ) : ι → ℝ) j + ∑ j, u j * (0 : ι → ℝ) j = f i := by
  simp [Pi.single_apply]

/-! ### R25. `simp [Matrix.single_apply, ite_and]` · closes `∑ a, ∑ b, A a b * single j k 1 a b = A j k`
`Matrix.single j k c` is the matrix with `c` at `(j, k)` and `0` elsewhere;
`Matrix.single_apply : single j k c a b = if j = a ∧ k = b then c else 0`. The `∧` blocks the
sum lemmas; `ite_and` splits it into two nested `if`s (W6 shows where `simp` stops without it). -/
example {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ι κ ℝ) (j : ι) (k : κ) :
    ∑ a, ∑ b, A a b * single j k (1 : ℝ) a b = A j k := by
  simp [Matrix.single_apply, ite_and]

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A fixed matrix times a moving vector: `A *ᵥ (u + t • r)` (R1, R2 with
`Matrix.mulVec_add`, `Matrix.mulVec_smul` instead), then R4 → R5 at once
The goal after the `simp only` is `(A *ᵥ u + t • A *ᵥ r) j`, not `a + t * c`; `exact` accepts the
line fact anyway, because `(u + v) j` is `u j + v j` and `t • c` is `t * c` by definition. R3 would
only display the line. -/
example {ι κ : Type} [Fintype κ] (A : Matrix ι κ ℝ) (u r : κ → ℝ) (j : ι) :
    HasDerivAt (fun t : ℝ => (A *ᵥ (u + t • r)) j) ((A *ᵥ r) j) 0 := by
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul]
  exact (hasDerivAt_mul_const _).const_add _

/-! ### W2. The chain rule through `g` along the line `c + t * d`: R6, then `zero_mul` in place
of R7's `zero_smul` -/
example (g g' : ℝ → ℝ) (c d : ℝ) (hg : ∀ z, HasDerivAt g (g' z) z) :
    HasDerivAt (fun t : ℝ => g (c + t * d)) (g' c * d) 0 := by
  refine (hg c).comp_of_eq 0 ((hasDerivAt_mul_const d).const_add c) ?_
  simp only [zero_mul, add_zero]

/-! ### W3. A sum of products of two lines: R8, R9, R10, then clean up -/
example {ι : Type} [Fintype ι] (a b c d : ι → ℝ) :
    HasDerivAt (fun t : ℝ => ∑ j, (a j + t * b j) * (c j + t * d j))
      (∑ j, (b j * c j + a j * d j)) 0 := by
  have h := HasDerivAt.fun_sum (fun j (_ : j ∈ univ) =>
    ((hasDerivAt_mul_const (x := 0) (b j)).const_add (a j)).mul
      ((hasDerivAt_mul_const (d j)).const_add (c j)))
  refine h.congr_deriv ?_
  simp only [zero_mul, add_zero]

/-! ### W4. Half the square of a line minus 2: R4 → R5, R19 → R20 → R21, R10, then R22 -/
example (c d : ℝ) : HasDerivAt (fun t : ℝ => (c + t * d - 2) ^ 2 / 2) ((c - 2) * d) 0 := by
  have h := ((((hasDerivAt_mul_const (x := 0) d).const_add c).sub_const 2).pow 2).div_const 2
  refine h.congr_deriv ?_
  simp only [zero_mul, add_zero]
  ring

/-! ### W5. Moving a factor into a double sum, then termwise: R14, R18 nested, `ring` -/
example {ι κ : Type} [Fintype ι] [Fintype κ] (c : ℝ) (u : ι → ℝ) (A : Matrix ι κ ℝ) (r : κ → ℝ) :
    c * ∑ j, u j * ∑ k, A j k * r k = ∑ j, ∑ k, u j * c * r k * A j k := by
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

/-! ### W6. A matrix unit of size 3: `simp [Matrix.single_apply]` alone stops at the `∧`; `ite_and`
finishes (R25) -/
example {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ι κ ℝ) (j : ι) (k : κ) :
    ∑ a, ∑ b, A a b * single j k (3 : ℝ) a b = A j k * 3 := by
  simp [Matrix.single_apply]
  simp [ite_and]

end H156Guide
