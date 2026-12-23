/- Guide for M376 (The scalar Kalman gain minimises posterior variance).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`C` stands for "the rest of your goal": the step changes only the part shown inside `C (…)` (the
exercise uses `P` for a variance). In entries that add a hypothesis, `G` is the whole goal and `g` only
finishes the example. A hypothesis `h` is there for the same reason: it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (a difference of two readings, a
parabola in `t`, another fraction).
Assumed: Lean basics.
-/
import Mathlib

open MeasureTheory ProbabilityTheory

namespace M376Guide

/-! # Part R · Reference entries -/

/-! ## Rewriting a random variable -/

/-! ### R1. `have h : T := proof` · context gains `h : T`; goal unchanged -/
example (T G : Prop) (t : T) (g : T → G) : G := by
  have h : T := t
  exact g h

/-! ### R2. `funext ω` · goal `f = g` (functions) → context gains `ω`, goal is one value -/
example {Ω : Type} (f g : Ω → ℝ) (h : ∀ ω, f ω = g ω) : f = g := by
  funext ω
  exact h ω

/-! ### R3. Unfold a definition: `simp only [D]` · goal: `D a b` → its body -/
def D (a b : ℝ) : ℝ := a - 3 * b
example (a b : ℝ) (C : ℝ → Prop) (h : C (a - 3 * b)) : C (D a b) := by
  simp only [D]
  exact h

/-! ### R4. `Pi.add_apply` · goal: a sum of functions at a point → a sum of numbers -/
example {Ω : Type} (f g : Ω → ℝ) (ω : Ω) (C : ℝ → Prop) (h : C (f ω + g ω)) : C ((f + g) ω) := by
  simp only [Pi.add_apply]
  exact h

/-! ### R5. `ring` · closes an identity of commutative rings -/
example (a b c : ℝ) : a + c * (b - a) - b = (1 - c) * (a - b) := by
  ring

/-! ## Variance and independence -/

/-! ### R6. `IndepFun.comp` with `measurable_const_mul` · context: scaled variables stay independent -/
example {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (X Y : Ω → ℝ) (hXY : X ⟂ᵢ[μ] Y) (a b : ℝ)
    (G : Prop) (g : (fun ω => a * X ω) ⟂ᵢ[μ] (fun ω => b * Y ω) → G) : G := by
  have hi : (fun ω => a * X ω) ⟂ᵢ[μ] (fun ω => b * Y ω) :=
    hXY.comp (measurable_const_mul a) (measurable_const_mul b)
  exact g hi

/-! ### R7. `MemLp.const_mul` · context: a scaled square-integrable variable is square-integrable -/
example {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → ℝ) (hX : MemLp X 2 μ) (a : ℝ)
    (G : Prop) (g : MemLp (fun ω => a * X ω) 2 μ → G) : G := by
  have hm : MemLp (fun ω => a * X ω) 2 μ := hX.const_mul a
  exact g hm

/-! ### R8. `IndepFun.variance_add` · goal: variance of an independent sum → sum of variances -/
example {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (X Y : Ω → ℝ) (hX : MemLp X 2 μ)
    (hY : MemLp Y 2 μ) (hXY : X ⟂ᵢ[μ] Y) (C : ℝ → Prop) (h : C (Var[X; μ] + Var[Y; μ])) :
    C Var[X + Y; μ] := by
  rw [hXY.variance_add hX hY]
  exact h

/-! ### R9. `variance_const_mul` · goal: a constant factor leaves the variance squared -/
example {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → ℝ) (a : ℝ) (C : ℝ → Prop)
    (h : C (a ^ 2 * Var[X; μ])) : C Var[fun ω => a * X ω; μ] := by
  rw [variance_const_mul]
  exact h

/-! ## Fractions and inequalities -/

/-! ### R10. `positivity` · closes `0 < e`, `0 ≤ e` and `e ≠ 0` from the signs of the parts of `e` -/
example (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 0 < a + b := by
  positivity
example (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : a + b ≠ 0 := by
  positivity
example (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) : 0 ≤ (a + b) * c ^ 2 := by
  positivity

/-! ### R11. `field_simp` · goal: an equation with `/` → an equation without `/`
It needs to know that the denominator is not zero: here `hs`. -/
example (a s c : ℝ) (hs : s ≠ 0) (h : a = s * c) : a / s = c := by
  field_simp
  exact h

/-! ### R12. `linarith` · closes a goal that is linear in the facts of the context -/
example (a b s : ℝ) (h : b = a + s) (hs : 0 ≤ s) : a ≤ b := by
  linarith

/-! ### R13. `refine ⟨h, ?_, ?_⟩` · goal list: the first part is proved by `h`, two goals are left -/
example (A B D : Prop) (h : A) (hb : B) (hd : D) : A ∧ B ∧ D := by
  refine ⟨h, ?_, ?_⟩
  exacts [hb, hd]

/-! ### R14. `div_le_iff₀` · `0 < c → (a / c ≤ b ↔ a ≤ b * c)` · goal: the denominator moves right -/
example (a b c : ℝ) (hc : 0 < c) (h : a ≤ b * c) : a / c ≤ b := by
  rw [div_le_iff₀ hc]
  exact h

/-! ### R15. `nlinarith` · closes an inequality that needs a product of two facts of the context -/
example (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) : a * c ≤ a * (b + c) := by
  nlinarith

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. The variance of `3 X - 2 Y`: a sum of functions first, then R6–R9 -/
example {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (X Y : Ω → ℝ) (hX : MemLp X 2 μ)
    (hY : MemLp Y 2 μ) (hXY : X ⟂ᵢ[μ] Y) :
    Var[fun ω => 3 * X ω - 2 * Y ω; μ] = 9 * Var[X; μ] + 4 * Var[Y; μ] := by
  have h : (fun ω => 3 * X ω - 2 * Y ω) = (fun ω => 3 * X ω) + (fun ω => (-2) * Y ω) := by
    funext ω
    simp only [Pi.add_apply]
    ring
  have hi : (fun ω => 3 * X ω) ⟂ᵢ[μ] (fun ω => (-2) * Y ω) :=
    hXY.comp (measurable_const_mul 3) (measurable_const_mul (-2))
  rw [h]
  rw [hi.variance_add (hX.const_mul 3) (hY.const_mul (-2))]
  rw [variance_const_mul, variance_const_mul]
  ring

/-! ### W2. Completing the square: `a t² - 2 b t` is least at `t = b / a` -/
example (a b t : ℝ) (ha : 0 < a) : a * (b / a) ^ 2 - 2 * b * (b / a) ≤ a * t ^ 2 - 2 * b * t := by
  have h : a * t ^ 2 - 2 * b * t = a * (b / a) ^ 2 - 2 * b * (b / a) + a * (t - b / a) ^ 2 := by
    field_simp
    ring
  have hs : 0 ≤ a * (t - b / a) ^ 2 := by positivity
  linarith

/-! ### W3. A bound on a fraction: R14, then R15 -/
example (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : a ^ 2 / (a + b) ≤ a := by
  have hs : 0 < a + b := by positivity
  rw [div_le_iff₀ hs]
  nlinarith

end M376Guide
