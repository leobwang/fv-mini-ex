/- Guide for M264 (The cross-entropy gradient is p minus one-hot).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (`exp 2 / S`, weights `q` with a
free denominator `Q`, the line `2 + t * 3`, a sum of `exp (t * w j)` with no offset).
Assumed: Lean basics (E001–E033), E151 (softmax), M263 (lse) and M160 (`HasDerivAt`, `.exp`, `.log`,
`fun_sum`, `congr_deriv`); `positivity` is E037 and R1.
-/
import Mathlib

open Finset Real

namespace M264Guide

/-! # Part R · Reference entries -/

/-! ## Logs of a ratio -/

/-- `tot f` adds up a vector of scores. -/
noncomputable def tot {ι : Type} [Fintype ι] (f : ι → ℝ) : ℝ :=
  ∑ j, f j

/-- `nrm f` rescales a vector of scores so that its entries sum to `1` (when the total is not `0`). -/
noncomputable def nrm {ι : Type} [Fintype ι] (f : ι → ℝ) : ι → ℝ :=
  fun i => f i / tot f

/-! ### R1. `positivity` · closes `0 < ∑ j, exp (…)` (or `… ≠ 0`) over a nonempty `Fin (m + 1)` -/
example {m : ℕ} (f : Fin (m + 1) → ℝ) : 0 < ∑ j, exp (f j) := by
  positivity

/-! ### R2. `unfold nrm tot` · goal: each listed name → its body, in one step -/
example {ι : Type} [Fintype ι] (f : ι → ℝ) (i : ι) (P : ℝ → Prop)
    (h : P (f i / ∑ j, f j)) : P (nrm f i) := by
  unfold nrm tot
  exact h

/-! ### R3. `have h := (Real.exp_pos a).ne'` · context gains `h : rexp a ≠ 0`
`Real.exp_pos a : 0 < rexp a`. `.ne'` turns `0 < b` into `b ≠ 0`: write `hS.ne'` for `hS : 0 < S`. -/
example (a : ℝ) (G : Prop) (g : exp a ≠ 0 → G) : G := by
  have h := (Real.exp_pos a).ne'
  exact g h

/-! ### R4. `rw [Real.log_div hx hy]` · goal: `log (x / y)` → `log x - log y`
`Real.log_div : x ≠ 0 → y ≠ 0 → log (x / y) = log x - log y`. -/
example (x y : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) (P : ℝ → Prop) (h : P (log x - log y)) :
    P (log (x / y)) := by
  rw [Real.log_div hx hy]
  exact h

/-! ### R5. `rw [Real.log_exp]` · goal: `log (exp a)` → `a` -/
example (a : ℝ) (P : ℝ → Prop) (h : P a) : P (log (exp a)) := by
  rw [Real.log_exp]
  exact h

/-! ## Sums with a one-hot term -/

/-! ### R6. `rw [Finset.sum_sub_distrib]` · goal: `∑ i, (f i - g i)` → `∑ i, f i - ∑ i, g i`
`Finset.sum_sub_distrib f g : ∑ x ∈ s, (f x - g x) = ∑ x ∈ s, f x - ∑ x ∈ s, g x`. -/
example {ι : Type} [Fintype ι] (f g : ι → ℝ) (P : ℝ → Prop) (h : P (∑ i, f i - ∑ i, g i)) :
    P (∑ i, (f i - g i)) := by
  rw [Finset.sum_sub_distrib]
  exact h

/-! ### R7. `rw [Fintype.sum_ite_eq']` · goal: `∑ j, if j = i then f j else 0` → `f i`
`Fintype.sum_ite_eq' i f : ∑ j, (if j = i then f j else 0) = f i`: only the `i`-th term survives.
`f j` may be a constant: `∑ j, if j = i then 1 else 0` becomes `1`. -/
example {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → ℝ) (i : ι) (P : ℝ → Prop) (h : P (f i)) :
    P (∑ j, if j = i then f j else 0) := by
  rw [Fintype.sum_ite_eq']
  exact h

/-! ### R8. `rw [← Finset.sum_div]` · goal: `∑ i, f i / c` → `(∑ i, f i) / c`
`Finset.sum_div : (∑ i ∈ s, f i) / a = ∑ i ∈ s, f i / a`; `←` uses it right to left. -/
example {ι : Type} [Fintype ι] (f : ι → ℝ) (c : ℝ) (P : ℝ → Prop) (h : P ((∑ i, f i) / c)) :
    P (∑ i, f i / c) := by
  rw [← Finset.sum_div]
  exact h

/-! ### R9. `rw [div_self h]` · goal: `a / a` → `1`, given `h : a ≠ 0`
`div_self : a ≠ 0 → a / a = 1`. -/
example (a : ℝ) (h : a ≠ 0) (P : ℝ → Prop) (hP : P 1) : P (a / a) := by
  rw [div_self h]
  exact hP

/-! ### R10. `rw [sub_self]` · goal: `a - a` → `0`; `rw` then closes `0 = 0` by itself
`sub_self a : a - a = 0`. After rewriting, `rw` tries `rfl`, which closes `0 = 0`. -/
example (a : ℝ) : a - a = 0 := by
  rw [sub_self]

/-! ## Derivatives: `HasDerivAt f f' x` says `f` has derivative `f'` at the point `x` -/

/-! ### R11. `exact hasDerivAt_mul_const c` · closes `HasDerivAt (fun t => t * c) c x`
`hasDerivAt_mul_const c : HasDerivAt (fun x => x * c) c x`: the slope of `t ↦ t * c` is `c`. The point
`x` is an implicit argument, filled in from the goal. When no goal fixes it (inside a `have`), name it:
`hasDerivAt_mul_const (x := 0) c` is the fact at the point `0` (W4). -/
example (c x : ℝ) : HasDerivAt (fun t : ℝ => t * c) c x := by
  exact hasDerivAt_mul_const c

/-! ### R12. `exact h.const_add a` · closes `HasDerivAt (fun t => a + f t) f' x` from `h`
`HasDerivAt.const_add a : HasDerivAt f f' x → HasDerivAt (fun x => a + f x) f' x`: adding a
constant does not change the slope. -/
example (f : ℝ → ℝ) (f' x a : ℝ) (h : HasDerivAt f f' x) :
    HasDerivAt (fun t => a + f t) f' x := by
  exact h.const_add a

/-! ### R13. `have h2 := h.exp` · context gains the chain rule for `exp`
`HasDerivAt.exp : HasDerivAt f f' x → HasDerivAt (fun x => rexp (f x)) (rexp (f x) * f') x`. -/
example (f : ℝ → ℝ) (f' x : ℝ) (h : HasDerivAt f f' x) (G : Prop)
    (g : HasDerivAt (fun t => exp (f t)) (exp (f x) * f') x → G) : G := by
  have h2 := h.exp
  exact g h2

/-! ### R14. `have h := HasDerivAt.fun_sum (fun j (_ : j ∈ univ) => hA j)` · context gains the
sum rule
`HasDerivAt.fun_sum : (∀ i ∈ u, HasDerivAt (A i) (A' i) x) → HasDerivAt (fun y => ∑ i ∈ u, A i y)
(∑ i ∈ u, A' i) x`. Writing `(_ : j ∈ univ)` tells Lean the finset `u`. -/
example {ι : Type} [Fintype ι] (A : ι → ℝ → ℝ) (A' : ι → ℝ) (x : ℝ)
    (hA : ∀ j, HasDerivAt (A j) (A' j) x) (G : Prop)
    (g : HasDerivAt (fun t => ∑ j, A j t) (∑ j, A' j) x → G) : G := by
  have h := HasDerivAt.fun_sum (fun j (_ : j ∈ univ) => hA j)
  exact g h

/-! ### R15. `have h2 := h.log hx` · context gains the chain rule for `log`, given `hx : f x ≠ 0`
`HasDerivAt.log : HasDerivAt f f' x → f x ≠ 0 → HasDerivAt (fun y => log (f y)) (f' / f x) x`. -/
example (f : ℝ → ℝ) (f' x : ℝ) (h : HasDerivAt f f' x) (hx : f x ≠ 0) (G : Prop)
    (g : HasDerivAt (fun t => log (f t)) (f' / f x) x → G) : G := by
  have h2 := h.log hx
  exact g h2

/-! ### R16. `have h := hf.sub hg` · context gains the difference rule
`HasDerivAt.sub : HasDerivAt f f' x → HasDerivAt g g' x → HasDerivAt (f - g) (f' - g') x`. The
function is printed `f - g` (pointwise difference of functions). -/
example (f g : ℝ → ℝ) (f' g' x : ℝ) (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) (G : Prop)
    (t : HasDerivAt (f - g) (f' - g') x → G) : G := by
  have h := hf.sub hg
  exact t h

/-! ### R17. `refine h.congr_deriv ?_` · goal: `HasDerivAt F E x` → `D = E`, from `h : HasDerivAt F' D x`
`HasDerivAt.congr_deriv : HasDerivAt f f' x → f' = g' → HasDerivAt f g' x`. The function of `h` may
differ from the goal's by unfolding definitions: below `F'` is `(fun t => ∑ j, A j t) - B` and the
goal's is `fun t => tot (fun j => A j t) - B t`, and `refine` accepts it. -/
example {ι : Type} [Fintype ι] (A : ι → ℝ → ℝ) (B : ℝ → ℝ) (D E x : ℝ)
    (h : HasDerivAt ((fun t => ∑ j, A j t) - B) D x) (hD : D = E) :
    HasDerivAt (fun t => tot (fun j => A j t) - B t) E x := by
  refine h.congr_deriv ?_
  exact hD

/-! ### R18. `simp only [zero_mul, add_zero]` · goal: `a + 0 * b` → `a`, under `∑` too
`zero_mul b : 0 * b = 0` and `add_zero a : a + 0 = a`. -/
example {ι : Type} [Fintype ι] (f w : ι → ℝ) (P : ℝ → Prop) (h : P (∑ j, exp (f j))) :
    P (∑ j, exp (f j + 0 * w j)) := by
  simp only [zero_mul, add_zero]
  exact h

/-! ### R19. `simp only [sub_mul, ite_mul, one_mul, zero_mul, div_mul_eq_mul_div]` · goal:
`(a / b - if p then 1 else 0) * c` → `a * c / b - if p then c else 0`, under `∑` too
`sub_mul : (a - b) * c = a * c - b * c`, `ite_mul : (if p then a else b) * c = if p then a * c
else b * c`, `one_mul`, `zero_mul`, and `div_mul_eq_mul_div : a / b * c = a * c / b`. -/
example {ι : Type} [Fintype ι] [DecidableEq ι] (a w : ι → ℝ) (b : ℝ) (i : ι) (P : ℝ → Prop)
    (h : P (∑ j, (a j * w j / b - if j = i then w j else 0))) :
    P (∑ j, (a j / b - if j = i then 1 else 0) * w j) := by
  simp only [sub_mul, ite_mul, one_mul, zero_mul, div_mul_eq_mul_div]
  exact h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. Minus the log of a ratio: R3 → R4, R5, then `ring` -/
example (S : ℝ) (hS : 0 < S) : -log (exp 2 / S) = log S - 2 := by
  rw [Real.log_div (Real.exp_pos 2).ne' hS.ne']
  rw [Real.log_exp]
  ring

/-! ### W2. Weights minus a one-hot vector: R6, R7 -/
example {ι : Type} [Fintype ι] [DecidableEq ι] (q : ι → ℝ) (i : ι) :
    ∑ j, (q j - if j = i then 1 else 0) = ∑ j, q j - 1 := by
  rw [Finset.sum_sub_distrib]
  rw [Fintype.sum_ite_eq']

/-! ### W3. The slope of `t ↦ exp (2 + t * 3)` at 0: R11 → R12, R13, R17, R18 -/
example : HasDerivAt (fun t : ℝ => exp (2 + t * 3)) (exp 2 * 3) 0 := by
  have hl : HasDerivAt (fun t : ℝ => 2 + t * 3) 3 0 := (hasDerivAt_mul_const 3).const_add 2
  have h := hl.exp
  refine h.congr_deriv ?_
  simp only [zero_mul, add_zero]

/-! ### W4. The log of a sum of exponentials, with `positivity` for the `≠ 0`: R11, R13, R14, R15, R1
`(x := 0)` sets R11's implicit point to `0`: nothing else in the `have` says where to differentiate. -/
example {m : ℕ} (w : Fin (m + 1) → ℝ) :
    HasDerivAt (fun t : ℝ => log (∑ j, exp (t * w j)))
      ((∑ j, exp (0 * w j) * w j) / ∑ j, exp (0 * w j)) 0 := by
  have hsum := HasDerivAt.fun_sum (fun j (_ : j ∈ univ) => (hasDerivAt_mul_const (x := 0) (w j)).exp)
  exact hsum.log (by positivity)

/-! ### W5. Weights over a free denominator `Q`, minus one-hot, against `w`: R19, R6, R7, R8 -/
example {ι : Type} [Fintype ι] [DecidableEq ι] (q w : ι → ℝ) (Q : ℝ) (i : ι) :
    ∑ j, (q j / Q - if j = i then 1 else 0) * w j = (∑ j, q j * w j) / Q - w i := by
  simp only [sub_mul, ite_mul, one_mul, zero_mul, div_mul_eq_mul_div]
  rw [Finset.sum_sub_distrib]
  rw [Fintype.sum_ite_eq']
  rw [← Finset.sum_div]

end M264Guide
