/- Guide for M383 (Blackwell's conditions make the Bellman optimality operator a contraction).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became. A goal `G`
with `g : … → G` is used when a step changes the context: `g` then shows the new fact.
Part W: worked combinations on objects that are NOT the exercise's (plain tables, maps on `ℝ`).
Assumed: Lean basics.
-/
import Mathlib

namespace M383Guide

/-- The largest entry in row `i` of a table `t`. -/
noncomputable def rowMax {ι κ : Type} [Fintype κ] [Nonempty κ] (t : ι → κ → ℝ) (i : ι) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (t i)

/-! # Part R · Reference entries -/

/-! ## Comparing two maxima -/

/-! ### R1. `intro i` on `f ≤ g` · context gains `i`; goal: functions → one coordinate
`f ≤ g` for functions means `∀ i, f i ≤ g i`. -/
example {ι : Type} (f g : ι → ℝ) (h : ∀ i, f i ≤ g i) : f ≤ g := by
  intro i
  exact h i

/-! ### R2. `unfold d` · goal: the definition `d` applied to its arguments → its body -/
example {ι κ : Type} [Fintype κ] [Nonempty κ] (t : ι → κ → ℝ) (i : ι) (P : ℝ → Prop)
    (h : P (Finset.univ.sup' Finset.univ_nonempty (t i))) : P (rowMax t i) := by
  unfold rowMax
  exact h

/-! ### R3. `apply Finset.sup'_le`, then `intro i hi` · goal: a maximum is `≤ c` → each value is `≤ c` -/
example {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → ℝ) (c : ℝ) (h : ∀ i, f i ≤ c) :
    Finset.univ.sup' Finset.univ_nonempty f ≤ c := by
  apply Finset.sup'_le
  intro i hi
  exact h i

/-! ### R4. `Finset.le_sup' f hi`, through `le_trans` · goal: `x ≤` a maximum → `x ≤` its value at `i` -/
example {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → ℝ) (x : ℝ) (i : ι) (hi : i ∈ Finset.univ)
    (h : x ≤ f i) : x ≤ Finset.univ.sup' Finset.univ_nonempty f := by
  refine le_trans ?_ (Finset.le_sup' f hi)
  exact h

/-! ### R5. `gcongr with i _` · goal: an inequality between two expressions of the same shape → the
parts that differ, plus the signs it could not prove. `0 ≤ c` is found in the context (`hc`). -/
example {ι : Type} [Fintype ι] (w f g : ι → ℝ) (r c : ℝ) (hc : 0 ≤ c) (hw : ∀ i, 0 ≤ w i)
    (h : ∀ i, f i ≤ g i) : r + c * ∑ i, w i * f i ≤ r + c * ∑ i, w i * g i := by
  gcongr with i _
  · exact hw i
  · exact h i

/-! ## Moving a constant through a maximum and a sum -/

/-! ### R6. `funext i` · context gains `i`; goal: an equation of functions → one coordinate -/
example {ι : Type} (f g : ι → ℝ) (h : ∀ i, f i = g i) : f = g := by
  funext i
  exact h i

/-! ### R7. `Finset.sup'_add` · goal: a maximum plus a constant → the maximum of the shifted values -/
example {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → ℝ) (c : ℝ) (P : ℝ → Prop)
    (h : P (Finset.univ.sup' Finset.univ_nonempty fun i => f i + c)) :
    P (Finset.univ.sup' Finset.univ_nonempty f + c) := by
  rw [Finset.sup'_add]
  exact h

/-! ### R8. `congr 1` · goal: two maxima are equal → the two functions are equal -/
example {ι : Type} [Fintype ι] [Nonempty ι] (f g : ι → ℝ) (h : ∀ i, f i = g i) :
    Finset.univ.sup' Finset.univ_nonempty f = Finset.univ.sup' Finset.univ_nonempty g := by
  congr 1
  exact funext h

/-! ### R9. `mul_add`, `Finset.sum_add_distrib` · goal: split a weighted sum of sums -/
example {ι : Type} [Fintype ι] (w f : ι → ℝ) (b : ℝ) (P : ℝ → Prop)
    (h : P (∑ i, w i * f i + ∑ i, w i * b)) : P (∑ i, w i * (f i + b)) := by
  simp only [mul_add]
  simp only [Finset.sum_add_distrib]
  exact h

/-! ### R10. `Finset.sum_mul` · `(∑ i, w i) * b = ∑ i, w i * b`; right to left pulls `b` out -/
example {ι : Type} [Fintype ι] (w : ι → ℝ) (b : ℝ) (P : ℝ → Prop) (h : P ((∑ i, w i) * b)) :
    P (∑ i, w i * b) := by
  rw [← Finset.sum_mul]
  exact h

/-! ### R11. `ring` · closes an identity of commutative rings; a sum `∑ …` counts as one unknown -/
example {ι : Type} [Fintype ι] (w : ι → ℝ) (r c b : ℝ) :
    r + (c * ∑ i, w i + c * (1 * b)) = r + c * ∑ i, w i + c * b := by ring

/-! ## The sup norm, one coordinate at a time -/

/-! ### R12. `norm_le_pi_norm` · context gains: one coordinate is at most the norm -/
example {ι : Type} [Fintype ι] (f g : ι → ℝ) (i : ι) (G : Prop) (k : ‖(f - g) i‖ ≤ ‖f - g‖ → G) :
    G := by
  have h := norm_le_pi_norm (f - g) i
  exact k h

/-! ### R13. `Real.norm_eq_abs`, `Pi.sub_apply` · goal, or a hypothesis with `at h`:
the norm of one coordinate of `f - g` → an absolute value of a difference of numbers -/
example {ι : Type} (f g : ι → ℝ) (i : ι) (P : ℝ → Prop) (h : P |f i - g i|) : P ‖(f - g) i‖ := by
  rw [Real.norm_eq_abs]
  rw [Pi.sub_apply]
  exact h

/-! ### R14. `abs_le` · `|x| ≤ c ↔ -c ≤ x ∧ x ≤ c`
In a goal: `rw`. From a hypothesis: `(abs_le.mp h).1` is the lower half, `(abs_le.mp h).2` the upper. -/
example (x c : ℝ) (h : -c ≤ x ∧ x ≤ c) : |x| ≤ c := by
  rw [abs_le]
  exact h

example (x c : ℝ) (h : |x| ≤ c) (G : Prop) (k : x ≤ c → G) : G := by
  have h2 := (abs_le.mp h).2
  exact k h2

/-! ### R15. Apply a `∀` or a `≤` between functions to an argument · context gains the instance -/
example {ι : Type} (f g : ι → ℝ) (hfg : f ≤ g) (i : ι) (G : Prop) (k : f i ≤ g i → G) : G := by
  have h := hfg i
  exact k h

/-! ### R16. `rw [e] at h` · context: the left side of `e` is replaced inside `h`; goal unchanged
`F` is a map from functions to functions. After the rewrite `h` contains `(fun j => …) i`, which is the same
as the body at `i` by definition: `exact` accepts it. -/
example {ι : Type} (F : (ι → ℝ) → ι → ℝ) (f g : ι → ℝ) (b : ℝ)
    (e : F f = fun j => g j + b) (i : ι) (x : ℝ) (h : x ≤ F f i) : x ≤ g i + b := by
  rw [e] at h
  exact h

/-! The same with the lemma `norm_sub_rev : ‖a - b‖ = ‖b - a‖`. -/
example {ι : Type} [Fintype ι] (f g : ι → ℝ) (x : ℝ) (h : x ≤ ‖g - f‖) : x ≤ ‖f - g‖ := by
  rw [norm_sub_rev] at h
  exact h

/-! ### R17. `pi_norm_le_iff_of_nonneg`, then `intro i` · goal: a bound on `‖f‖` → one per coordinate -/
example {ι : Type} [Fintype ι] (f : ι → ℝ) (c : ℝ) (hc : 0 ≤ c) (h : ∀ i, ‖f i‖ ≤ c) : ‖f‖ ≤ c := by
  rw [pi_norm_le_iff_of_nonneg hc]
  intro i
  exact h i

/-! ### R18. `linarith` · closes a linear inequality that follows from the context
A product such as `c * n` counts as one unknown. -/
example (x y c n : ℝ) (h : x ≤ y + c * n) : -(c * n) ≤ y - x := by linarith

/-! ## Using a general theorem -/

/-! ### R19. `apply key` · goal list: the conclusion of `key` → one goal per hypothesis of `key`
Lean finds `T = F` by comparing the conclusion with the goal. -/
example {ι : Type} (F : (ι → ℝ) → ι → ℝ) (Q R G : ((ι → ℝ) → ι → ℝ) → Prop)
    (key : ∀ T, Q T → R T → G T) (hQ : Q F) (hR : R F) : G F := by
  apply key
  · exact hQ
  · exact hR

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. Two maxima with a gap of 1: R7, R3, R4. The function given to R4 is the shifted one. -/
example {ι : Type} [Fintype ι] [Nonempty ι] (f g : ι → ℝ) (h : ∀ i, f i ≤ g i + 1) :
    Finset.univ.sup' Finset.univ_nonempty f ≤ Finset.univ.sup' Finset.univ_nonempty g + 1 := by
  rw [Finset.sup'_add]
  apply Finset.sup'_le
  intro i hi
  refine le_trans ?_ (Finset.le_sup' (fun i => g i + 1) hi)
  exact h i

/-! ### W2. A constant inside a weighted sum: R9, R10, R11 (the weights here have no fixed total) -/
example {ι : Type} [Fintype ι] (w f : ι → ℝ) (b : ℝ) :
    ∑ i, w i * (f i + b) = b * (∑ i, w i) + ∑ i, w i * f i := by
  simp only [mul_add, Finset.sum_add_distrib]
  rw [← Finset.sum_mul]
  ring

/-! ### W3. One inequality for arbitrary `x y`, used in both directions: R14, R15, R16, R18
`q : ℝ → ℝ` is any map that satisfies `key`. -/
example (q : ℝ → ℝ) (key : ∀ x y, q x ≤ q y + 3 * ‖x - y‖) (a b : ℝ) : |q a - q b| ≤ 3 * ‖a - b‖ := by
  rw [abs_le]
  have h1 := key a b
  have h2 := key b a
  rw [norm_sub_rev] at h2
  constructor
  · linarith
  · linarith

end M383Guide
