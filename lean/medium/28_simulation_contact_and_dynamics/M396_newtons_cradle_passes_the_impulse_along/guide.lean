/- Guide for M396 (Newton's cradle: equal-mass elastic collisions pass the impulse along).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (a load shared by two springs, a
doubling function, a single update).
Assumed: Lean basics.
-/
import Mathlib

namespace M396Guide

/-! # Part R · Reference entries -/

/-! ## Formulas and pairs -/

/-! ### R1. `simp only [f]` · goal: the name `f` → its body; `let` and `.1`/`.2` are computed too -/
noncomputable def f (c x : ℝ) : ℝ × ℝ :=
  let s := x / c
  (x - s, x + s)
example (c x : ℝ) (P : ℝ × ℝ → Prop) (h : P (x - x / c, x + x / c)) : P (f c x) := by
  simp only [f]
  exact h

/-! ### R2. `rw [Prod.mk.injEq]` · goal: an equation between pairs → `∧` of two equations -/
example (x y z w : ℝ) (h : x = z ∧ y = w) : (x, y) = (z, w) := by
  rw [Prod.mk.injEq]
  exact h

/-! ### R3. `field_simp` · goal: an equation with `/` → an equation without `/`
It must know that each denominator is not 0. `hc : 0 < c` in the context is enough. -/
example (c x y : ℝ) (hc : 0 < c) (h : x = c * y) : x / c = y := by
  field_simp
  exact h

/-! It also cancels a factor that stands above and below, `c + c` included. -/
example (c x y : ℝ) (hc : 0 < c) (h : x = (1 + 1) * y) : c * x / (c + c) = y := by
  field_simp
  exact h

/-! ## Induction and recursive definitions -/

/-! ### R4. `induction n with …` · goal list: one goal for `0`, one for `k + 1` with `ih` added -/
example (Q : ℕ → Prop) (h0 : Q 0) (hs : ∀ k, Q k → Q (k + 1)) (n : ℕ) : Q n := by
  induction n with
  | zero => exact h0
  | succ k ih =>
    exact hs k ih

/-! The same split without `with`: both goals show at once, and `rename_i` names `k` and `ih`. -/
example (Q : ℕ → Prop) (h0 : Q 0) (hs : ∀ k, Q k → Q (k + 1)) (n : ℕ) : Q n := by
  induction n
  exact h0
  rename_i k ih
  exact hs k ih

/-! ### R5. `rw [g]` for a recursive `g` · goal: `g (k + 1) x` → the body of that case, once -/
noncomputable def twice : ℕ → ℝ → ℝ
  | 0, x => x
  | k + 1, x => 2 * twice k x
example (k : ℕ) (x : ℝ) (P : ℝ → Prop) (h : P (2 * twice k x)) : P (twice (k + 1) x) := by
  rw [twice]
  exact h

/-! ### R6. `simp only [hF]` for an equation `hF` about pairs · goal: rewrites, then computes `.1`, `.2`
`hF` can be a theorem you proved, applied to its hypothesis: `simp only [my_theorem c hc]`. -/
example (F : ℝ → ℝ → ℝ × ℝ) (hF : ∀ x y, F x y = (x + y, x)) (x y : ℝ) (P : ℝ → ℝ → Prop)
    (h : P (x + y) x) : P (F x y).1 (F x y).2 := by
  simp only [hF]
  exact h

/-! ## Functions given index by index -/

/-! ### R7. `Pi.single_eq_same` · goal: `Pi.single` at its own index → the value -/
example (i : ℕ) (x : ℝ) (P : ℝ → Prop) (h : P x) : P ((Pi.single i x : ℕ → ℝ) i) := by
  rw [Pi.single_eq_same]
  exact h

/-! ### R8. `Pi.single_eq_of_ne` · goal: `Pi.single` at any other index → 0
The hypothesis is `(index you read) ≠ (index of the single)`, in this order. -/
example (i j : ℕ) (x : ℝ) (hj : j ≠ i) (P : ℝ → Prop) (h : P 0) :
    P ((Pi.single i x : ℕ → ℝ) j) := by
  rw [Pi.single_eq_of_ne hj]
  exact h

/-! ### R9. `omega` · closes linear facts about natural numbers, `≠` included
Write it in place of a hypothesis: `Pi.single_eq_of_ne (by omega : i + 2 ≠ i)`. -/
example (i : ℕ) : i + 2 ≠ i := by
  omega

/-! ### R10. `ext i` on functions · goal `f = g` → context gains `i`, goal is `f i = g i` -/
example (p q : ℕ → ℝ) (h : ∀ i, p i = q i) : p = q := by
  ext i
  exact h i

/-! ### R11. `by_cases h : A` · goal list: one goal with `h : A`, one with `h : ¬A` -/
example (A G : Prop) (g1 : A → G) (g2 : ¬A → G) : G := by
  by_cases h : A
  exact g1 h
  exact g2 h

/-! ### R12. `Function.update_self` · goal: an updated function at the written index → the new value -/
example (u : ℕ → ℝ) (i : ℕ) (x : ℝ) (P : ℝ → Prop) (h : P x) : P (Function.update u i x i) := by
  rw [Function.update_self]
  exact h

/-! ### R13. `Function.update_of_ne` · goal: an updated function at any other index → the old function -/
example (u : ℕ → ℝ) (i j : ℕ) (x : ℝ) (hj : j ≠ i) (P : ℝ → Prop) (h : P (u j)) :
    P (Function.update u i x j) := by
  rw [Function.update_of_ne hj]
  exact h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. An equation between pairs: R1, R2, R3
Two springs of stiffness `c` and `d` share a load `x`. Equal springs carry half each. -/
noncomputable def share (c d x : ℝ) : ℝ × ℝ :=
  let s := x / (c + d)
  (c * s, d * s)
example (c x : ℝ) (hc : 0 < c) : share c c x = (x / 2, x - x / 2) := by
  simp only [share]
  rw [Prod.mk.injEq]
  constructor
  · field_simp
    ring
  · field_simp
    ring

/-! ### W2. Induction over a recursive definition: R4, R5, `rw [ih]` -/
example (n : ℕ) : twice n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [twice, ih]
    ring

/-! ### W3. Is this updated function the same as another one? R10, R11, R12, R13, R7, R8
There is one update, so there is one question: is `i` the index it wrote? -/
example (x : ℝ) : Function.update (fun _ => 0) 3 x = (Pi.single 3 x : ℕ → ℝ) := by
  ext i
  by_cases h : i = 3
  · rw [h]
    rw [Function.update_self]
    rw [Pi.single_eq_same]
  · rw [Function.update_of_ne h]
    rw [Pi.single_eq_of_ne h]

end M396Guide
