/- Guide for H209 (Roll's estimator: the full autocovariance structure).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
`X Y Z : Ω → ℝ` are random variables on a measurable space `Ω` with measure `μ`; `w` is a family of
them indexed by `ℕ`.
Part W: worked combinations on objects that are NOT the exercise's.
Assumed: Lean basics.
-/
import Mathlib

open MeasureTheory ProbabilityTheory

namespace H209Guide

/-! # Part R · Reference entries -/

/-! ## Square-integrable variables: `MemLp X 2 μ` -/

/-- A placeholder bundle of hypotheses about a family `w` (not the exercise's). -/
structure Family {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (w : ℕ → Ω → ℝ) : Prop where
  memLp : ∀ i, MemLp (w i) 2 μ
  var_eq : ∀ i, Var[w i; μ] = 4

-- The sample space and measure every example below uses.
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-! ### R1. `hw.memLp i` (a field of a `Prop` structure) · context gains one hypothesis -/
example (w : ℕ → Ω → ℝ) (hw : Family μ w)
    (G : Prop) (g : MemLp (w 3) 2 μ → G) : G := by
  have h := hw.memLp 3
  exact g h

/-! ### R2. `apply MemLp.add` · goal `MemLp (X + Y) 2 μ` → two goals -/
example (X Y : Ω → ℝ)
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) : MemLp (X + Y) 2 μ := by
  apply MemLp.add
  exacts [hX, hY]

/-! ### R3. `apply MemLp.sub` · goal `MemLp (X - Y) 2 μ` → two goals -/
example (X Y : Ω → ℝ)
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) : MemLp (X - Y) 2 μ := by
  apply MemLp.sub
  exacts [hX, hY]

/-! ### R4. `apply MemLp.const_smul` · goal `MemLp (c • X) 2 μ` → goal `MemLp X 2 μ` -/
example (X : Ω → ℝ) (c : ℝ)
    (hX : MemLp X 2 μ) : MemLp (c • X) 2 μ := by
  apply MemLp.const_smul
  exact hX

/-! ### R5. `hX.aemeasurable` · context gains `AEMeasurable X μ` (what `covariance_self` needs) -/
example (X : Ω → ℝ) (hX : MemLp X 2 μ)
    (G : Prop) (g : AEMeasurable X μ → G) : G := by
  have hA := hX.aemeasurable
  exact g hA

/-! ## Unfolding a definition that takes arguments -/

/-- A placeholder definition (not the exercise's): `X` plus `c` times `Y`, pointwise. -/
noncomputable def mix (c : ℝ) (X Y : Ω → ℝ) : Ω → ℝ := X + c • Y

/-! ### R6. `rw [mix]` · goal: `mix c X Y` → its body, with the arguments filled in -/
example (c : ℝ) (X Y : Ω → ℝ) (P : (Ω → ℝ) → Prop) (h : P (X + c • Y)) :
    P (mix c X Y) := by
  rw [mix]
  exact h

/-! ## Covariance is bilinear -/

/-! ### R7. `covariance_add_left hX hY hZ` · goal: `cov[X + Y, Z]` → `cov[X, Z] + cov[Y, Z]` -/
example [IsProbabilityMeasure μ] (X Y Z : Ω → ℝ)
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (hZ : MemLp Z 2 μ)
    (P : ℝ → Prop) (h : P (cov[X, Z; μ] + cov[Y, Z; μ])) : P cov[X + Y, Z; μ] := by
  rw [covariance_add_left hX hY hZ]
  exact h

/-! ### R8. `covariance_smul_left` · goal: `cov[c • X, Y]` → `c * cov[X, Y]` (no `MemLp` needed) -/
example (X Y : Ω → ℝ) (c : ℝ)
    (P : ℝ → Prop) (h : P (c * cov[X, Y; μ])) : P cov[c • X, Y; μ] := by
  rw [covariance_smul_left]
  exact h

/-! ### R9. `covariance_sub_left hX hY hZ` · goal: `cov[X - Y, Z]` → `cov[X, Z] - cov[Y, Z]` -/
example [IsProbabilityMeasure μ] (X Y Z : Ω → ℝ)
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (hZ : MemLp Z 2 μ)
    (P : ℝ → Prop) (h : P (cov[X, Z; μ] - cov[Y, Z; μ])) : P cov[X - Y, Z; μ] := by
  rw [covariance_sub_left hX hY hZ]
  exact h

/-! ### R10. `rw [covariance_comm X]` · goal: `cov[X, ?]` → `cov[?, X]` (swap the two arguments)
Giving the first argument `X` picks which covariance turns around. -/
example (X Y Z : Ω → ℝ)
    (P : ℝ → Prop) (h : P (cov[Y, X; μ] + cov[Y, Z; μ])) : P (cov[X, Y; μ] + cov[Y, Z; μ]) := by
  rw [covariance_comm X]
  exact h

/-! ## Covariance of a variable with itself, and of independent variables -/

/-! ### R11. `covariance_self hA` · goal: `cov[X, X]` ↔ `Var[X]` (`hA : AEMeasurable X μ`)
Left to right turns a covariance into a variance; `rw [← covariance_self hA]` goes back. -/
example (X : Ω → ℝ) (hA : AEMeasurable X μ)
    (P : ℝ → Prop) (h : P Var[X; μ]) : P cov[X, X; μ] := by
  rw [covariance_self hA]
  exact h

example (X : Ω → ℝ) (hA : AEMeasurable X μ)
    (P : ℝ → Prop) (h : P cov[X, X; μ]) : P Var[X; μ] := by
  rw [← covariance_self hA]
  exact h

/-! ### R12. `apply IndepFun.covariance_eq_zero hXY` · goal `cov[X, Y] = 0` → two `MemLp` goals
`X ⟂ᵢ[μ] Y` says `X` and `Y` are independent under `μ`. -/
example (X Y : Ω → ℝ) (hXY : X ⟂ᵢ[μ] Y)
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) : cov[X, Y; μ] = 0 := by
  apply IndepFun.covariance_eq_zero hXY
  exacts [hX, hY]

/-! ## Index bookkeeping: `if i = j then … else …` -/

/-! ### R13. `split_ifs with h` · goal with an `if` → two goals, one per branch, `h` in context -/
example (i j : ℕ) (a : ℝ) (P : ℝ → Prop) (h1 : i = j → P a) (h0 : i ≠ j → P 0) :
    P (if i = j then a else 0) := by
  split_ifs with h
  exacts [h1 h, h0 h]

/-! ### R14. `subst h` · context: `h : i = j` is used up, `j` is replaced by `i` everywhere -/
example (w : ℕ → ℝ) (i j : ℕ) (h : i = j) (P : ℝ → ℝ → Prop) (hp : P (w i) (w i)) :
    P (w i) (w j) := by
  subst h
  exact hp

/-! ### R15. `rw [if_pos h]`, `rw [if_neg h]` · goal: pick one branch of an `if`
Write `(by omega)` for `h` when the condition is index arithmetic. -/
example (t : ℕ) (a b : ℝ) (P : ℝ → Prop) (hp : P b) :
    P (if t + 3 = t then a else b) := by
  rw [if_neg (by omega)]
  exact hp

example (t : ℕ) (a b : ℝ) (P : ℝ → Prop) (hp : P a) :
    P (if t + 3 = 3 + t then a else b) := by
  rw [if_pos (by omega)]
  exact hp

/-! ### R16. `simp only [h]` with `h : ∀ a b, f a b = 0` · goal: every instance of `f _ _` rewritten -/
example (f : ℕ → ℕ → ℝ) (h : ∀ a b, f a b = 0) (P : ℝ → Prop) (hp : P (0 + 2 * 0)) :
    P (f 1 2 + 2 * f 3 4) := by
  simp only [h]
  exact hp

/-! ### R17. `omega` · closes ANY goal when the `ℕ`/`ℤ` hypotheses contradict each other
Here the goal is about reals, which `omega` cannot read; it uses only `h1` and `h2`. -/
example (i j : ℕ) (a b : ℝ) (h1 : i + 1 = j) (h2 : j + 1 = i) : a = b := by
  omega

/-! ### R18. `t <;> first | u₁ | u₂` · run `t`, then on every goal try `u₁`, and `u₂` if `u₁` fails -/
example (i j : ℕ) (a : ℝ) :
    (if i = j then a else 0) + (if i + 1 = j then 0 else 0) = if j = i then a else 0 := by
  split_ifs <;> first | omega | ring

/-! ## Square roots and ratios -/

/-! ### R19. `Real.sqrt_sq` · `0 ≤ a → √(a ^ 2) = a` · goal rewritten, side goal `0 ≤ a` -/
example (a : ℝ) (P : ℝ → Prop) (hp : P a) (ha : 0 ≤ a) : P (√(a ^ 2)) := by
  rw [Real.sqrt_sq]
  exact hp
  exact ha

/-! ### R20. `positivity` · closes `0 ≤ e` / `0 < e` when `e` is built from squares, positive
constants and variables known to be non-negative -/
example (a b : ℝ) (hb : 0 ≤ b) : 0 ≤ a ^ 2 + b / 3 := by
  positivity

/-! ### R21. `rcases h.eq_or_lt with h | h` (`h : a ≤ b`) · goal list: case `a = b`, case `a < b` -/
example (d : ℝ) (hd : 0 ≤ d) (P : Prop) (h0 : 0 = d → P) (h1 : 0 < d → P) : P := by
  rcases hd.eq_or_lt with h | h
  exacts [h0 h, h1 h]

/-! ### R22. `div_zero` · `a / 0 = 0` -/
example (a : ℝ) (P : ℝ → Prop) (hp : P 0) : P (a / 0) := by
  rw [div_zero]
  exact hp

/-! ### R23. `le_div_iff₀ hc` · `0 < c → (a ≤ b / c ↔ a * c ≤ b)` · goal: clear the denominator -/
example (a b c : ℝ) (hc : 0 < c) (h : a * c ≤ b) : a ≤ b / c := by
  rw [le_div_iff₀ hc]
  exact h

/-! ### R24. `div_nonpos_of_nonpos_of_nonneg` · `a ≤ 0 → 0 ≤ b → a / b ≤ 0` · goal → two goals -/
example (a b : ℝ) (ha : a ≤ 0) (hb : 0 ≤ b) : a / b ≤ 0 := by
  apply div_nonpos_of_nonpos_of_nonneg
  exacts [ha, hb]

/-! ### R25. `nlinarith [sq_nonneg x]` · closes a polynomial inequality; the hint `0 ≤ x ^ 2` is
an extra fact it may multiply and add -/
example (x y : ℝ) : -(y ^ 2 + x ^ 2) ≤ -y ^ 2 := by
  nlinarith [sq_nonneg x]

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. Expand a covariance of a defined combination: R6, R7, R8 -/
example [IsProbabilityMeasure μ] (X Y Z : Ω → ℝ) (c : ℝ)
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (hZ : MemLp Z 2 μ) :
    cov[mix c X Y, Z; μ] = cov[X, Z; μ] + c * cov[Y, Z; μ] := by
  rw [mix]
  rw [covariance_add_left hX (hY.const_smul c) hZ]
  rw [covariance_smul_left]

/-! ### W2. Independence and `covariance_self` together: `cov[X, X + Y] = Var[X]` if `X ⟂ᵢ Y` -/
example [IsProbabilityMeasure μ] (X Y : Ω → ℝ)
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (hXY : X ⟂ᵢ[μ] Y) :
    cov[X, X + Y; μ] = Var[X; μ] := by
  rw [covariance_add_right hX hX hY]
  rw [covariance_self hX.aemeasurable]
  rw [hXY.covariance_eq_zero hX hY]
  rw [add_zero]

/-! ### W3. Split on an index, then use the bundle's fields: R13, R14, R5, R11, R1 -/
example (w : ℕ → Ω → ℝ) (hw : Family μ w)
    (i j : ℕ) : (if i = j then cov[w i, w j; μ] else 4) = 4 := by
  split_ifs with h
  · subst h
    rw [covariance_self (hw.memLp i).aemeasurable, hw.var_eq]
  · rfl

/-! ### W4. A square root of a perfect square: rewrite into `(…) ^ 2` first, then R19 -/
example (a : ℝ) (ha : 0 ≤ a) : √(9 * a ^ 2) = 3 * a := by
  have h : 9 * a ^ 2 = (3 * a) ^ 2 := by ring
  rw [h]
  rw [Real.sqrt_sq (by positivity)]

/-! ### W5. A ratio whose denominator may be `0`: R21 to split, R22 or R23 in each case -/
example (x y : ℝ) : -1 ≤ -x ^ 2 / (x ^ 2 + y ^ 2) := by
  have hD : 0 ≤ x ^ 2 + y ^ 2 := by positivity
  rcases hD.eq_or_lt with h | h
  · rw [← h, div_zero]
    norm_num
  · rw [le_div_iff₀ h]
    nlinarith [sq_nonneg y]

end H209Guide
