/- Guide for M305 (Proportional control leaves an offset; integral action removes it).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`G (…)` stands for "the rest of your goal": the step changes only the part shown inside `G (…)`, and a plain
`T : Prop` is a goal the step leaves alone. A hypothesis `g` in an entry is only there to finish the example;
it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (a leaking water tank, another pair map).
Assumed: Lean basics.
-/
import Mathlib

open Filter Topology

namespace M305Guide

/-! # Part R · Reference entries -/

/-- the water level of a tank after `k` hours: each hour half of the water leaks out and `v` flows in -/
noncomputable def tank (u v : ℝ) : ℕ → ℝ
  | 0 => u
  | k + 1 => tank u v k / 2 + v

/-! ## A formula for a recursion -/

/-! ### R1. `induction k with | zero => … | succ k ih => …` · goal → two goals; `ih` enters the context
Each case is finished after its `=>`. `induction' k with k ih` makes the same split and leaves both goals
open, so the second example shows them. -/
example (G : ℕ → Prop) (g0 : G 0) (gs : ∀ m, G m → G (m + 1)) (k : ℕ) : G k := by
  induction k with
  | zero => exact g0
  | succ k ih => exact gs k ih

example (G : ℕ → Prop) (g0 : G 0) (gs : ∀ m, G m → G (m + 1)) (k : ℕ) : G k := by
  induction' k with k ih
  · exact g0
  · exact gs k ih

/-! ### R2. `rw [f]` for a recursive `f` · goal: `f 0` or `f (k + 1)` → the matching line of its definition -/
example (u v : ℝ) (G : ℝ → Prop) (g : G u) : G (tank u v 0) := by
  rw [tank]
  exact g

example (u v : ℝ) (k : ℕ) (G : ℝ → Prop) (g : G (tank u v k / 2 + v)) : G (tank u v (k + 1)) := by
  rw [tank]
  exact g

/-! ### R3. `field_simp` · goal: an equation with `/ c` → one without; needs `0 < c` or `c ≠ 0` in the context -/
example (a b c d : ℝ) (hc : 0 < c) (g : a * c + b = c * d) : a + b / c = d := by
  field_simp
  exact g

/-! ### R4. `ring` · closes an identity of polynomials; knows `c ^ 0 = 1` and `c ^ (k + 1) = c ^ k * c` -/
example (a c : ℝ) (k : ℕ) : a + c ^ (k + 1) * a = c * (c ^ k * a) + c ^ 0 * a := by
  ring

/-! ## Limits of powers -/

/-! ### R5. `tendsto_pow_atTop_nhds_zero_iff` · goal: `cᵏ → 0` ↔ `|c| < 1` -/
example (c : ℝ) (g : |c| < 1) : Tendsto (fun k : ℕ => c ^ k) atTop (𝓝 0) := by
  rw [tendsto_pow_atTop_nhds_zero_iff]
  exact g

/-! ### R6. `abs_lt` · goal: `|a| < b` → `-b < a ∧ a < b` -/
example (a b : ℝ) (g : -b < a ∧ a < b) : |a| < b := by
  rw [abs_lt]
  exact g

/-! ### R7. `linarith` · closes a linear `=`, `<`, `≤` (or `False`) that follows from the hypotheses -/
example (a b : ℝ) (h1 : a < 3) (h2 : b = 2 * a) : b - 1 < 5 := by
  linarith

/-! ## Limits of formulas -/

/-! ### R8. `rw [funext h]` with `h : ∀ k, u k = e k` · goal: the sequence `u` → `fun k => e k` -/
example (u e : ℕ → ℝ) (h : ∀ k, u k = e k + 1) (G : (ℕ → ℝ) → Prop) (g : G (fun k => e k + 1)) : G u := by
  rw [funext h]
  exact g

/-! ### R9. `Filter.Tendsto.mul_const` · context: from `uₖ → a` get `uₖ * b → a * b` -/
example (u : ℕ → ℝ) (a b : ℝ) (hu : Tendsto u atTop (𝓝 a)) (T : Prop)
    (g : Tendsto (fun k => u k * b) atTop (𝓝 (a * b)) → T) : T := by
  have h := hu.mul_const b
  exact g h

/-! ### R10. `Filter.Tendsto.const_add` · context: from `uₖ → a` get `b + uₖ → b + a` -/
example (u : ℕ → ℝ) (a b : ℝ) (hu : Tendsto u atTop (𝓝 a)) (T : Prop)
    (g : Tendsto (fun k => b + u k) atTop (𝓝 (b + a)) → T) : T := by
  have h := hu.const_add b
  exact g h

/-! ### R11. `rw [zero_mul, add_zero] at h` · context: in `h`, `b + 0 * a` → `b` -/
example (a b : ℝ) (G : ℝ → Prop) (h : G (b + 0 * a)) : G b := by
  rw [zero_mul] at h
  rw [add_zero] at h
  exact h

/-! ## Two limits of one sequence -/

/-! ### R12. `intro h` on `¬A` · goal → `False`; context gains `h : A` -/
example (A : Prop) (g : A → False) : ¬A := by
  intro h
  exact g h

/-! ### R13. `tendsto_nhds_unique` · context: `uₖ → a` and `uₖ → b` give `a = b` -/
example (u : ℕ → ℝ) (a b : ℝ) (h1 : Tendsto u atTop (𝓝 a)) (h2 : Tendsto u atTop (𝓝 b)) (T : Prop)
    (g : a = b → T) : T := by
  have heq := tendsto_nhds_unique h1 h2
  exact g heq

/-! ### R14. `div_ne_zero` · goal: `a / b ≠ 0` → `a ≠ 0` and `b ≠ 0`; `h.ne'` turns `h : 0 < b` into `b ≠ 0` -/
example (a b : ℝ) (ha : a ≠ 0) (hb : 0 < b) : a / b ≠ 0 := by
  refine div_ne_zero ?_ ?_
  exacts [ha, hb.ne']

/-! ### R15. `apply h` with `h : a ≠ 0` · goal: `False` → `a = 0` -/
example (a : ℝ) (h : a ≠ 0) (g : a = 0) : False := by
  apply h
  exact g

/-! ## Limits through one step -/

/-! ### R16. `unfold f; fun_prop` · closes `Continuous f` for an `f` built from `+`, `-`, `*`, pairs, `.1`, `.2` -/
def shear (c : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1 + c * p.2, p.2 + p.1 * p.1)
example (c : ℝ) : Continuous (shear c) := by
  unfold shear
  fun_prop

/-! ### R17. `(hc.tendsto a).comp hu` · context: `f` continuous and `uₖ → a` give `f uₖ → f a`
`F` is any type with a topology, such as `ℝ` or `ℝ × ℝ`. -/
example {F : Type} [TopologicalSpace F] (f : F → F) (u : ℕ → F) (a : F) (hc : Continuous f)
    (hu : Tendsto u atTop (𝓝 a)) (T : Prop) (g : Tendsto (fun k => f (u k)) atTop (𝓝 (f a)) → T) : T := by
  have h : Tendsto (fun k => f (u k)) atTop (𝓝 (f a)) := (hc.tendsto a).comp hu
  exact g h

/-! ### R18. `hu.comp (tendsto_add_atTop_nat 1)` · context: `uₖ → a` gives `uₖ₊₁ → a` -/
example {F : Type} [TopologicalSpace F] (u : ℕ → F) (a : F) (hu : Tendsto u atTop (𝓝 a)) (T : Prop)
    (g : Tendsto (fun k => u (k + 1)) atTop (𝓝 a) → T) : T := by
  have h : Tendsto (fun k => u (k + 1)) atTop (𝓝 a) := hu.comp (tendsto_add_atTop_nat 1)
  exact g h

/-! ## Equations between pairs -/

/-! ### R19. `simp only [f, Prod.ext_iff] at h` · context: `f p = q` → one equation per coordinate -/
example (c : ℝ) (p q : ℝ × ℝ) (h : shear c p = q) (T : Prop)
    (g : p.1 + c * p.2 = q.1 ∧ p.2 + p.1 * p.1 = q.2 → T) : T := by
  simp only [shear, Prod.ext_iff] at h
  exact g h

/-! ### R20. `obtain ⟨h1, h2⟩ := h` · context: `h : A ∧ B` → `h1 : A` and `h2 : B` -/
example (A B T : Prop) (h : A ∧ B) (g : A → B → T) : T := by
  obtain ⟨h1, h2⟩ := h
  exact g h1 h2

/-! ### R21. `mul_eq_zero`, `Or.resolve_left` · context: `a * b = 0` → `a = 0 ∨ b = 0` → `b = 0` -/
example (a b : ℝ) (ha : a ≠ 0) (h : a * b = 0) : b = 0 := by
  rw [mul_eq_zero] at h
  exact h.resolve_left ha

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A formula for the tank. The level that stays put is `2 * v`; the distance to it halves each hour -/
theorem tank_formula (u v : ℝ) (k : ℕ) : tank u v k = 2 * v + (1 / 2) ^ k * (u - 2 * v) := by
  induction' k with k ih
  · rw [tank]
    ring
  · rw [tank]
    rw [ih]
    ring

/-! ### W2. `ring` cannot cancel `c * (b / c)`; `field_simp` first -/
example (a b c : ℝ) (hc : 0 < c) : a - c * (a + b / c) + b = a - c * a := by
  field_simp
  ring

/-! ### W3. The limit of a formula: R5–R7, then R9 → R10 → R11 -/
example (a b : ℝ) : Tendsto (fun k : ℕ => a + (-1 / 3) ^ k * b) atTop (𝓝 a) := by
  have hpow : Tendsto (fun k : ℕ => (-1 / 3 : ℝ) ^ k) atTop (𝓝 0) := by
    rw [tendsto_pow_atTop_nhds_zero_iff, abs_lt]
    constructor <;> linarith
  have h := (hpow.mul_const b).const_add a
  rw [zero_mul, add_zero] at h
  exact h

/-! ### W4. A limit of a run is left alone by one step: R17, R18, R13
`tank u v (k + 1)` unfolds to `tank u v k / 2 + v`, so `h1` and `h2` are about the same sequence. -/
example (u v a : ℝ) (h : Tendsto (tank u v) atTop (𝓝 a)) : a / 2 + v = a := by
  have hc : Continuous (fun y : ℝ => y / 2 + v) := by fun_prop
  have h1 : Tendsto (fun k => tank u v k / 2 + v) atTop (𝓝 (a / 2 + v)) := (hc.tendsto a).comp h
  have h2 : Tendsto (fun k => tank u v (k + 1)) atTop (𝓝 a) := h.comp (tendsto_add_atTop_nat 1)
  exact tendsto_nhds_unique h1 h2

/-! ### W5. The pairs that a map leaves alone: R19 → R20, R7 → R21, then `rw … at` -/
def drift (c b : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1 + c * (p.2 - 4), p.2 + p.1 * (p.2 - 4) + p.1 - b)
example (c b : ℝ) (hc : c ≠ 0) (p : ℝ × ℝ) (h : drift c b p = p) : p.1 = b := by
  simp only [drift, Prod.ext_iff] at h
  obtain ⟨h1, h2⟩ := h
  have h3 : c * (p.2 - 4) = 0 := by linarith
  have h4 : p.2 - 4 = 0 := (mul_eq_zero.mp h3).resolve_left hc
  rw [h4] at h2
  linarith

end M305Guide
