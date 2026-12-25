/- Guide for M148 (Three-qubit bit-flip code).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (two bits instead of three, another
linear map, a weighted average).
Assumed: Lean basics (E001–E033).
-/
import Mathlib

namespace M148Guide

/-! # Part R · Reference entries -/

/-! ## Brute force: functions on a finite set of labels -/

/-! ### R1. `funext ⟨a, b, c⟩` · goal `f = g` (functions on triples) → context gains `a b c`, goal one value -/
example {α β γ δ : Type} (f g : α × β × γ → δ) (h : ∀ a b c, f (a, b, c) = g (a, b, c)) :
    f = g := by
  funext ⟨a, b, c⟩
  exact h a b c

/-! ### R2. `rcases e with _ | e` · context loses `e : Option α`; goal → a `none` goal and a `some e` goal -/
example {α : Type} (P : Option α → Prop) (h0 : P none) (h1 : ∀ x, P (some x)) (e : Option α) :
    P e := by
  rcases e with _ | e
  exact h0
  exact h1 e

/-! ### R3. `fin_cases e` on `e : Fin 3` · context loses `e`; goal → three goals, one per value -/
example (P : Fin 3 → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) (e : Fin 3) : P e := by
  fin_cases e
  exacts [h0, h1, h2]

/-! ### R4. `all_goals (try t)` · goal list: `t` runs on every goal; where it fails the goal is kept
After R2 only the `some e` goal has an `e : Fin 3` to split; `try` skips the `none` goal. -/
example (P : Option (Fin 3) → Prop) (h0 : P none) (h1 : P (some 0)) (h2 : P (some 1))
    (h3 : P (some 2)) (e : Option (Fin 3)) : P e := by
  rcases e with _ | e
  all_goals (try fin_cases e)
  exacts [h0, h1, h2, h3]

/-! ### R5. `simp` decides an `if` on concrete labels · goal: `if (1, 0) = (0, 0) then x else y` → `y` -/
example {β : Type} (x y : β) (P : β → Prop) (h : P y) :
    P (if ((1 : Fin 2), (0 : Fin 2)) = (0, 0) then x else y) := by
  simp
  exact h

/-! ### R6. `simp` computes in `Fin 2` · goal: `1 + 1` → `0` (`+` on `Fin 2` is XOR) -/
example (P : Fin 2 → Prop) (h : P 0) : P ((1 : Fin 2) + 1) := by
  simp
  exact h

/-! ## Linearity: moving scalars and sums around -/

/-! ### R7. `Finset.sum_apply` · goal: a sum of functions applied to a point → a sum of values -/
example {ι α β : Type} [AddCommMonoid β] (s : Finset ι) (g : ι → α → β) (a : α) (P : β → Prop)
    (h : P (∑ c ∈ s, g c a)) : P ((∑ c ∈ s, g c) a) := by
  rw [Finset.sum_apply]
  exact h

/-! ### R8. `Pi.smul_apply` · goal: `(b • x) i` → `b • x i` (scalar times a function, at a point) -/
example {ι M α : Type} [SMul M α] (b : M) (x : ι → α) (i : ι) (P : α → Prop) (h : P (b • x i)) :
    P ((b • x) i) := by
  rw [Pi.smul_apply]
  exact h

/-! ### R9. `smul_eq_mul` · goal: `a • b` → `a * b` when both live in the same ring -/
example {α : Type} [Mul α] (a b : α) (P : α → Prop) (h : P (a * b)) : P (a • b) := by
  rw [smul_eq_mul]
  exact h

/-! ### R10. `split_ifs with hc` · goal with `if c` → goal list: one goal with `hc : c`, one with `hc : ¬c` -/
example {α : Type} (c : Prop) [Decidable c] (x y : α) (P : α → Prop) (hx : c → P x)
    (hy : ¬c → P y) : P (if c then x else y) := by
  split_ifs with hc
  exact hx hc
  exact hy hc

/-! ### R11. `simp_rw [l]` · goal: rewrites with `l` also under binders (`fun x => …`, `∑ x, …`)
Here the factor `a i` mentions the bound `i`, so `rw [Finset.mul_sum]` fails ("did not find an
occurrence of the pattern": `rw` cannot look under a binder); `simp_rw` rewrites inside the binder.
Bound variables may be renamed in the result (`i` → `x`); that is only printing. -/
example {ι κ α : Type} [NonUnitalNonAssocSemiring α] (s : Finset ι) (t : Finset κ) (a : ι → α)
    (f : ι → κ → α) (P : α → Prop) (h : P (∑ i ∈ s, ∑ j ∈ t, a i * f i j)) :
    P (∑ i ∈ s, a i * ∑ j ∈ t, f i j) := by
  simp_rw [Finset.mul_sum]
  exact h

/-! ### R12. `smul_ite` · goal: `r • (if c then a else b)` → `if c then r • a else r • b` -/
example {R M : Type} [SMul R M] (c : Prop) [Decidable c] (r : R) (a b : M) (P : M → Prop)
    (h : P (if c then r • a else r • b)) : P (r • if c then a else b) := by
  rw [smul_ite]
  exact h

/-! ### R13. `smul_zero` · goal: `r • 0` → `0` -/
example (r : ℂ) (P : (Fin 2 → ℂ) → Prop) (h : P 0) : P (r • 0) := by
  rw [smul_zero]
  exact h

/-! ### R14. `Finset.sum_ite_eq` · goal: `∑ j ∈ s, if a = j then f j else 0` → its one nonzero term
The rewrite leaves `if a ∈ s then f a else 0`. For `s = Finset.univ` the condition is always true, and
`simp` removes the `if`. -/
example {ι M : Type} [Fintype ι] [DecidableEq ι] [AddCommMonoid M] (a : ι) (f : ι → M)
    (P : M → Prop) (h : P (f a)) : P (∑ j, if a = j then f j else 0) := by
  rw [Finset.sum_ite_eq]
  simp
  exact h

/-! ## Density matrices and probabilities -/

/-! ### R15. `Matrix.smul_apply` · goal: entry `(i, j)` of `r • A` → `r • A i j` -/
example (r : ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) (P : ℂ → Prop) (h : P (r • A i j)) :
    P ((r • A) i j) := by
  rw [Matrix.smul_apply]
  exact h

/-! ### R16. `Complex.mul_conj` · goal: `z * conj z` → `|z|²` as a real number cast to `ℂ`
`(starRingEnd ℂ) z` is the infoview's name for the complex conjugate of `z`. `rw [← Complex.mul_conj]`
goes the other way: it turns `↑(Complex.normSq z)` into a product that `ring` can work with. -/
example (z : ℂ) (P : ℂ → Prop) (h : P (Complex.normSq z : ℂ)) : P (z * (starRingEnd ℂ) z) := by
  rw [Complex.mul_conj]
  exact h

/-! ### R17. `Finset.sum_smul` · goal: `(∑ i ∈ s, r i) • x` → `∑ i ∈ s, r i • x`
The exercise uses it from right to left: `rw [← Finset.sum_smul]` pulls the common `x` out. -/
example {ι R M : Type} [Semiring R] [AddCommMonoid M] [Module R M] (s : Finset ι) (r : ι → R)
    (x : M) (P : M → Prop) (h : P (∑ i ∈ s, r i • x)) : P ((∑ i ∈ s, r i) • x) := by
  rw [Finset.sum_smul]
  exact h

/-! ### R18. `Complex.ofReal_sum` · goal: the cast `ℝ → ℂ` of a sum → the sum of the casts
The exercise uses it from right to left: `rw [← Complex.ofReal_sum]` makes one real sum under one `↑`. -/
example {ι : Type} (s : Finset ι) (f : ι → ℝ) (P : ℂ → Prop) (h : P (∑ i ∈ s, (f i : ℂ))) :
    P ((∑ i ∈ s, f i : ℝ) : ℂ) := by
  rw [Complex.ofReal_sum]
  exact h

/-! ### R19. `Fintype.sum_option` · goal: a sum over `Option α` → the `none` term plus a sum over `α` -/
example {α M : Type} [Fintype α] [AddCommMonoid M] (f : Option α → M) (P : M → Prop)
    (h : P (f none + ∑ i, f (some i))) : P (∑ x, f x) := by
  rw [Fintype.sum_option]
  exact h

/-! ### R20. `Fin.sum_univ_three` · goal: a sum over `Fin 3` → three terms -/
example {M : Type} [AddCommMonoid M] (f : Fin 3 → M) (P : M → Prop) (h : P (f 0 + f 1 + f 2)) :
    P (∑ i, f i) := by
  rw [Fin.sum_univ_three]
  exact h

/-! ### R21. `Fintype.sum_prod_type` · goal: a sum over pairs → a double sum -/
example {α β M : Type} [Fintype α] [Fintype β] [AddCommMonoid M] (f : α × β → M) (P : M → Prop)
    (h : P (∑ x, ∑ y, f (x, y))) : P (∑ p, f p) := by
  rw [Fintype.sum_prod_type]
  exact h

/-! ### R22. `Fin.sum_univ_two` · goal: a sum over `Fin 2` → two terms -/
example {β : Type} [AddCommMonoid β] (f : Fin 2 → β) (P : β → Prop) (h : P (f 0 + f 1)) :
    P (∑ i, f i) := by
  rw [Fin.sum_univ_two]
  exact h

/-! ### R23. `Complex.ofReal_one`, `one_smul` · goal: `((1 : ℝ) : ℂ) • x` → `(1 : ℂ) • x` → `x` -/
example (x : Fin 2 → ℂ) (P : (Fin 2 → ℂ) → Prop) (h : P x) : P (((1 : ℝ) : ℂ) • x) := by
  rw [Complex.ofReal_one]
  rw [one_smul]
  exact h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. Brute force on two bits: R1, R2, R4, then `fin_cases` + `simp` (R5, R6)
`fl e` flips bit `e` of a two-bit label (`none` = no flip). Flipping twice is the identity. -/
def fl : Option (Fin 2) → Fin 2 × Fin 2 → Fin 2 × Fin 2
  | none, p => p
  | some 0, p => (p.1 + 1, p.2)
  | some 1, p => (p.1, p.2 + 1)

example (e : Option (Fin 2)) : (fun p => fl e (fl e p)) = fun p => p := by
  funext ⟨a, b⟩
  rcases e with _ | e
  all_goals (try fin_cases e)
  all_goals (fin_cases a <;> fin_cases b <;> simp [fl])

/-! ### W2. Linearity of another project-then-shift map: R1 (as `funext p`), R7–R10 -/
def L (s : Fin 2) (v : Fin 2 → ℂ) : Fin 2 → ℂ := fun p => if p = s then v (p + 1) else 0

theorem L_lin {ι : Type} [Fintype ι] (s : Fin 2) (c : ι → ℂ) (v : ι → Fin 2 → ℂ) :
    L s (∑ e, c e • v e) = ∑ e, c e • L s (v e) := by
  funext p
  simp only [L, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

/-! ### W3. One nonzero term: R11, R12, R13, R14
`g` is a family of vectors of which only `g a` is not zero; `hg` says so with an `if`. -/
example (a : Fin 3) (c : Fin 3 → ℂ) (g : Fin 3 → Fin 2 → ℂ) (x : Fin 2 → ℂ)
    (hg : ∀ j, g j = if a = j then x else 0) : ∑ j, c j • g j = c a • x := by
  simp_rw [hg, smul_ite, smul_zero]
  rw [Finset.sum_ite_eq]
  simp

/-! ### W4. Weights that add up to 1 average equal things to the thing itself: R19, R20, then R17, R18, R23
`e` lists the four indices in another order, so its sum has the same four terms; `linarith` reorders them. -/
def e : Fin 2 × Fin 2 → Option (Fin 3) := fun p =>
  if p = (0, 0) then some 2 else if p = (0, 1) then some 0 else if p = (1, 0) then none else some 1

example (w : Option (Fin 3) → ℝ) (hw : ∑ i, w i = 1) (x : Fin 2 → ℂ) :
    ∑ p, (w (e p) : ℂ) • x = x := by
  have h : ∑ p, w (e p) = 1 := by
    simp [Fintype.sum_prod_type, Fin.sum_univ_two, e]
    simp [Fintype.sum_option, Fin.sum_univ_three] at hw
    linarith
  rw [← Finset.sum_smul]
  rw [← Complex.ofReal_sum]
  rw [h, Complex.ofReal_one, one_smul]

end M148Guide
