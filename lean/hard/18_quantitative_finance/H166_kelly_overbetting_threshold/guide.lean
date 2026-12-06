/- Guide for H166 (Overbetting: the critical Kelly fraction).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
The guide's own objects, which are NOT the exercise's:
  `tilt c x`     the function `Real.log (1 + x) + c * Real.log (2 - x)` (a stand-in for a defined
                 function of one real variable, to unfold and differentiate);
  `twin_pos`     a guide-only theorem with an `∧` conclusion, to show `obtain` on a theorem.
Part W: worked combinations on these objects and on `Real.log (1 + x)`.
Assumed: Lean basics (E001–E033) and M286 (the betting model, `log x ≤ x - 1`, `field_simp`).
-/
import Mathlib

namespace H166Guide

/-! # Part R · Reference entries -/

/-! ## Facts about the Kelly fraction (as in M286) -/

/-- A guide-only function of one real variable `x`, with a parameter `c`. -/
noncomputable def tilt (c x : ℝ) : ℝ := Real.log (1 + x) + c * Real.log (2 - x)

/-! ### R1. `div_lt_iff₀` · `0 < c → (a / c < b ↔ a < b * c)` · goal: clear a positive divisor -/
example (a b c : ℝ) (hc : 0 < c) (h : a < b * c) : a / c < b := by
  rw [div_lt_iff₀ hc]
  exact h

/-! ### R2. `div_pos` · `0 < a → 0 < c → 0 < a / c` · `apply div_pos`: goal → two goals
As a term, `div_pos ha hc` proves `0 < a / c` at once. -/
example (a c : ℝ) (ha : 0 < a) (hc : 0 < c) : 0 < a / c := by
  apply div_pos
  exact ha
  exact hc

/-! ### R3. `unfold d` · goal: the defined name `d` → its body -/
example (c x : ℝ) (P : ℝ → Prop) (h : P (Real.log (1 + x) + c * Real.log (2 - x))) :
    P (tilt c x) := by
  unfold tilt
  exact h

/-! ### R4. `linarith` · closes a goal that follows linearly from the hypotheses -/
example (x y c : ℝ) (h1 : x < y) (h2 : c / 2 ≤ x) : c / 2 < y := by
  linarith

/-- A guide-only theorem with two conclusions. -/
theorem twin_pos (x : ℝ) (hx : 1 < x) : 0 < x - 1 ∧ 0 < x := by
  constructor
  · linarith
  · linarith

/-! ### R5. `obtain ⟨h1, h2⟩ := thm args` · context gains both halves of an earlier theorem's `∧` -/
example (x : ℝ) (hx : 1 < x) (G : Prop) (k : 0 < x - 1 → 0 < x → G) : G := by
  obtain ⟨h1, h2⟩ := twin_pos x hx
  exact k h1 h2

/-! ## Building a derivative: `HasDerivAt g g' x` says `g` has derivative `g'` at `x` -/

/-! ### R6. `hasDerivAt_id'` · context gains the derivative of `fun x => x` (it is `1`) -/
example (x : ℝ) (G : Prop) (k : HasDerivAt (fun y => y) 1 x → G) : G := by
  have h := hasDerivAt_id' x
  exact k h

/-! ### R7. `hd.const_mul c` · from `g` to `fun y => c * g y`: the derivative is multiplied by `c` -/
example (g : ℝ → ℝ) (g' x c : ℝ) (hd : HasDerivAt g g' x) (G : Prop)
    (k : HasDerivAt (fun y => c * g y) (c * g') x → G) : G := by
  have h := hd.const_mul c
  exact k h

/-! ### R8. `hd.const_add c` · from `g` to `fun y => c + g y`: the derivative is unchanged -/
example (g : ℝ → ℝ) (g' x c : ℝ) (hd : HasDerivAt g g' x) (G : Prop)
    (k : HasDerivAt (fun y => c + g y) g' x → G) : G := by
  have h := hd.const_add c
  exact k h

/-! ### R9. `hd.const_sub c` · from `g` to `fun y => c - g y`: the derivative changes sign -/
example (g : ℝ → ℝ) (g' x c : ℝ) (hd : HasDerivAt g g' x) (G : Prop)
    (k : HasDerivAt (fun y => c - g y) (-g') x → G) : G := by
  have h := hd.const_sub c
  exact k h

/-! ### R10. `hd.log hne` · from `g` to `fun y => Real.log (g y)`; needs `hne : g x ≠ 0`
The chain rule for `log`: the derivative is `g' / g x`. -/
example (g : ℝ → ℝ) (g' x : ℝ) (hd : HasDerivAt g g' x) (hne : g x ≠ 0) (G : Prop)
    (k : HasDerivAt (fun y => Real.log (g y)) (g' / g x) x → G) : G := by
  have h := hd.log hne
  exact k h

/-! ### R11. `hd.fun_add he` · from `g` and `e` to `fun y => g y + e y`: the derivatives add -/
example (g e : ℝ → ℝ) (g' e' x : ℝ) (hd : HasDerivAt g g' x) (he : HasDerivAt e e' x)
    (G : Prop) (k : HasDerivAt (fun y => g y + e y) (g' + e') x → G) : G := by
  have h := hd.fun_add he
  exact k h

/-! ### R12. `.ne'`, `.ne`, `.le` · from `hx : 0 < x`: `hx.ne' : x ≠ 0`, `hx.ne : 0 ≠ x`,
`hx.le : 0 ≤ x` -/
example (x : ℝ) (hx : 0 < x) (G : Prop) (k : x ≠ 0 → 0 ≠ x → 0 ≤ x → G) : G := by
  have h1 := hx.ne'
  have h2 := hx.ne
  have h3 := hx.le
  exact k h1 h2 h3

/-! ### R13. `apply h.congr_deriv` · goal `HasDerivAt g v x` → the equation `u = v`, given
`h : HasDerivAt g u x`. Use it when Lean's derivative `u` is not written the way the goal's `v` is. -/
example (g : ℝ → ℝ) (u v x : ℝ) (h : HasDerivAt g u x) (huv : u = v) : HasDerivAt g v x := by
  apply h.congr_deriv
  exact huv

/-! ### R14. `field_simp` · goal: denominators cleared, using the `≠ 0` / `0 <` facts in context
It usually leaves a polynomial identity for `ring`. -/
example (x c : ℝ) (hc : 0 < c) : 2 + c * (x - 2 / c) = c * x := by
  field_simp
  ring

/-! ## Monotone from the sign of the derivative -/

/-! ### R15. `apply strictMonoOn_of_deriv_pos hD` · goal `StrictMonoOn g D` → continuity on `D`
and a positive derivative inside `D` (`strictAntiOn_of_deriv_neg`: negative, for `StrictAntiOn`) -/
example (g : ℝ → ℝ) (D : Set ℝ) (hD : Convex ℝ D) (hc : ContinuousOn g D)
    (hd : ∀ x ∈ interior D, 0 < deriv g x) : StrictMonoOn g D := by
  apply strictMonoOn_of_deriv_pos hD
  exact hc
  exact hd

example (g : ℝ → ℝ) (D : Set ℝ) (hD : Convex ℝ D) (hc : ContinuousOn g D)
    (hd : ∀ x ∈ interior D, deriv g x < 0) : StrictAntiOn g D := by
  apply strictAntiOn_of_deriv_neg hD
  exact hc
  exact hd

/-! ### R16. `convex_Icc a b`, `convex_Ico a b` · intervals are convex
Alone, write the type: `have h : Convex ℝ (Set.Icc a b) := convex_Icc a b`. As an argument of
R15 the type is known, so `convex_Icc a b` is enough. -/
example (a b : ℝ) (G : Prop) (k : Convex ℝ (Set.Icc a b) → Convex ℝ (Set.Ico a b) → G) : G := by
  have h1 : Convex ℝ (Set.Icc a b) := convex_Icc a b
  have h2 : Convex ℝ (Set.Ico a b) := convex_Ico a b
  exact k h1 h2

/-! ### R17. `intro x hx` on `ContinuousOn g s` · goal → continuity at one point `x ∈ s`
`ContinuousOn g s` means `∀ x ∈ s, ContinuousWithinAt g s x`; `intro` sees through it. -/
example (g : ℝ → ℝ) (s : Set ℝ) (h : ∀ x ∈ s, ContinuousWithinAt g s x) : ContinuousOn g s := by
  intro x hx
  exact h x hx

/-! ### R18. `obtain ⟨h0, h1⟩ := hx` on `hx : x ∈ Set.Icc a b` · context gains the two bounds
Membership in an interval is an `∧`. To build one, write `⟨h0, h1⟩`. -/
example (a b x : ℝ) (hx : x ∈ Set.Icc a b) (G : Prop) (k : a ≤ x → x ≤ b → G) : G := by
  obtain ⟨h0, h1⟩ := hx
  exact k h0 h1

/-! ### R19. `h.continuousAt`, then `.continuousWithinAt` · a derivative gives continuity -/
example (g : ℝ → ℝ) (g' x : ℝ) (s : Set ℝ) (h : HasDerivAt g g' x) :
    ContinuousWithinAt g s x := by
  have hc := h.continuousAt
  exact hc.continuousWithinAt

/-! ### R20. `interior_Icc`, `interior_Ico` · `interior (Set.Icc a b) = Set.Ioo a b` -/
example (a b x : ℝ) (hx : x ∈ interior (Set.Icc a b)) (G : Prop) (k : x ∈ Set.Ioo a b → G) :
    G := by
  rw [interior_Icc] at hx
  exact k hx

/-! ### R21. `rw [h.deriv]` · goal: `deriv g x` → the value `g'` from `h : HasDerivAt g g' x` -/
example (g : ℝ → ℝ) (g' x : ℝ) (h : HasDerivAt g g' x) (P : ℝ → Prop) (hp : P g') :
    P (deriv g x) := by
  rw [h.deriv]
  exact hp

/-! ### R22. `mul_pos` · `0 < a → 0 < c → 0 < a * c` -/
example (a c : ℝ) (ha : 0 < a) (hc : 0 < c) (G : Prop) (k : 0 < a * c → G) : G := by
  have h := mul_pos ha hc
  exact k h

/-! ### R23. `nlinarith` · like `linarith`, but also multiplies pairs of hypotheses
Here it needs the product of `0 < c` and `0 ≤ y - k`. `positivity` fails: it never reads `k ≤ y`. -/
example (c k y : ℝ) (hc : 0 < c) (hk : 0 < k) (hy : k ≤ y) : 0 < 1 + c * y := by
  nlinarith

/-! ### R24. `div_neg_of_neg_of_pos`, `mul_neg_of_pos_of_neg` · `apply`: a sign goal → its parts
`a < 0 → 0 < c → a / c < 0` and `0 < a → c < 0 → a * c < 0`. -/
example (a c : ℝ) (ha : a < 0) (hc : 0 < c) : a / c < 0 := by
  apply div_neg_of_neg_of_pos
  exact ha
  exact hc

example (a c : ℝ) (ha : 0 < a) (hc : c < 0) : a * c < 0 := by
  apply mul_neg_of_pos_of_neg ha
  exact hc

/-! ## Choosing a witness -/

/-! ### R25. `obtain ⟨t, h1, h2⟩ : ∃ t, A t ∧ B t` · goal list: first prove the claim, then use
`t`, `h1`, `h2` in the original goal. Write `:= by …` after the claim to prove it in place. -/
example (G : Prop) (k : ∀ t : ℝ, 0 < t → t < 1 → G) : G := by
  obtain ⟨t, h1, h2⟩ : ∃ t : ℝ, 0 < t ∧ t < 1
  · exact ⟨1 / 2, by norm_num, by norm_num⟩
  exact k t h1 h2

/-! ### R26. `refine ⟨w, ⟨?_, ?_⟩, ?_⟩` on `∃ x ∈ Set.Ioo a b, P x` · give the witness `w`; one
goal per bound and one for `P w`. A claim `∃ t, A t ∧ B t ∧ C t` takes `⟨w, ?_, ?_, ?_⟩`. -/
example (a b w : ℝ) (P : ℝ → Prop) (h1 : a < w) (h2 : w < b) (hw : P w) :
    ∃ x ∈ Set.Ioo a b, P x := by
  refine ⟨w, ⟨?_, ?_⟩, ?_⟩
  exact h1
  exact h2
  exact hw

/-! ### R27. `positivity` · closes `0 < e` / `0 ≤ e` built from positive pieces
It knows `Real.exp` is positive, and it uses a hypothesis `0 < e` about a piece `e` such as
`1 - u` that it cannot sign by itself. -/
example (u v : ℝ) (hu : 0 < 1 - u) : 0 < (1 - u) * Real.exp (-(v / (1 - u))) := by
  positivity

/-! ## Exponentials and logarithms -/

/-! ### R28. `Real.exp_lt_one_iff`, then `neg_lt_zero` · goal `Real.exp (-c) < 1` → `0 < c` -/
example (c : ℝ) (hc : 0 < c) : Real.exp (-c) < 1 := by
  rw [Real.exp_lt_one_iff]
  rw [neg_lt_zero]
  exact hc

/-! ### R29. `mul_lt_of_lt_one_right` · `0 < a → c < 1 → a * c < a` -/
example (a c : ℝ) (ha : 0 < a) (hc : c < 1) (G : Prop) (k : a * c < a → G) : G := by
  have h := mul_lt_of_lt_one_right ha hc
  exact k h

/-! ### R30. `Real.log_mul`, `Real.log_exp` · `log (x * y) = log x + log y` (for `x ≠ 0`,
`y ≠ 0`) and `log (exp z) = z` -/
example (x z : ℝ) (hx : x ≠ 0) (P : ℝ → Prop) (h : P (Real.log x + z)) :
    P (Real.log (x * Real.exp z)) := by
  rw [Real.log_mul hx (Real.exp_pos z).ne']
  rw [Real.log_exp]
  exact h

/-! ### R31. `Real.exp_pos z` · `0 < Real.exp z`; with R12, `(Real.exp_pos z).ne' : Real.exp z ≠ 0` -/
example (z : ℝ) (G : Prop) (k : Real.exp z ≠ 0 → G) : G := by
  have h := (Real.exp_pos z).ne'
  exact k h

/-! ### R32. `Real.log_nonpos` · `0 ≤ x → x ≤ 1 → Real.log x ≤ 0` -/
example (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) (G : Prop) (k : Real.log x ≤ 0 → G) : G := by
  have h := Real.log_nonpos h0 h1
  exact k h

/-! ### R33. `Real.log_le_sub_one_of_pos` · `0 < x → Real.log x ≤ x - 1` -/
example (x : ℝ) (hx : 0 < x) (G : Prop) (k : Real.log x ≤ x - 1 → G) : G := by
  have h := Real.log_le_sub_one_of_pos hx
  exact k h

/-! ### R34. `sub_sub_cancel` · `a - (a - c) = c` · goal rewritten -/
example (a c : ℝ) (P : ℝ → Prop) (h : P c) : P (a - (a - c)) := by
  rw [sub_sub_cancel]
  exact h

/-! ### R35. `mul_le_mul_of_nonneg_left` · `b ≤ c → 0 ≤ a → a * b ≤ a * c` · weight a bound -/
example (u v a : ℝ) (h : u ≤ v) (ha : 0 ≤ a) (G : Prop) (k : a * u ≤ a * v → G) : G := by
  have g := mul_le_mul_of_nonneg_left h ha
  exact k g

/-! ### R36. `linarith [t₁, t₂]` · closes the goal using the extra facts `tᵢ` as well
`linarith` treats each product of unknowns (`a * v`) and each quotient (`v / a`) as one unknown.
It never multiplies two hypotheses itself, and it does not know `a * (v / a) = v`: pass both. -/
example (u v a : ℝ) (ha : 0 < a) (h : u ≤ v / a) (e : a * (v / a) = v) : a * u ≤ v := by
  linarith [mul_le_mul_of_nonneg_left h ha.le]

/-! ## The intermediate value theorem, uniqueness and cases -/

/-! ### R37. `simp [d]` at a zero argument · `x * 0`, `1 - 0` and `Real.log 1` all simplify,
so a log term at `0` vanishes. -/
example (c : ℝ) (P : ℝ → Prop) (h : P 0) : P (c * Real.log (1 - c * 0)) := by
  simp
  exact h

/-! ### R38. Use `hg : StrictMonoOn g s` at two points · `hg ha hb hab : g a < g b`, from
`ha : a ∈ s`, `hb : b ∈ s`, `hab : a < b` (`StrictAntiOn`: `g b < g a`) -/
example (g : ℝ → ℝ) (a b : ℝ) (hg : StrictMonoOn g (Set.Icc a b)) (hab : a < b) (G : Prop)
    (k : g a < g b → G) : G := by
  have h := hg ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab
  exact k h

/-! ### R39. `intermediate_value_Icc'` · a continuous `g` on `[a, b]` takes every value between
`g b` and `g a`. With `obtain` the context gains the point `c` and its facts. -/
example (g : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b) (hc : ContinuousOn g (Set.Icc a b)) (hb : g b ≤ 0)
    (ha : 0 ≤ g a) (G : Prop) (k : ∀ c, a ≤ c → c ≤ b → g c = 0 → G) : G := by
  obtain ⟨c, ⟨hc1, hc2⟩, hgc⟩ := intermediate_value_Icc' hab hc ⟨hb, ha⟩
  exact k c hc1 hc2 hgc

/-! ### R40. `refine ⟨w, ⟨?_, hw⟩, ?_⟩` on `∃! x, A x ∧ P x` · goal list: what is left of
"`w` works", then "every `y` that works is `w`" -/
example (A P : ℝ → Prop) (w : ℝ) (ha : A w) (hw : P w) (hu : ∀ y, A y ∧ P y → y = w) :
    ∃! x, A x ∧ P x := by
  refine ⟨w, ⟨?_, hw⟩, ?_⟩
  exact ha
  exact hu

/-! ### R41. `apply lt_of_le_of_ne h` · goal `a < b` → `a ≠ b`, given `h : a ≤ b` -/
example (a b : ℝ) (h : a ≤ b) (hne : a ≠ b) : a < b := by
  apply lt_of_le_of_ne h
  exact hne

/-! ### R42. `rintro y ⟨⟨h1, h2⟩, hy⟩` · introduce and split in one step
On `∀ y, y ∈ Set.Ioo a b ∧ P y → Q y` the context gains `y`, both bounds and `hy : P y`. -/
example (a b : ℝ) (P Q : ℝ → Prop) (k : ∀ y, a < y → y < b → P y → Q y) :
    ∀ y, y ∈ Set.Ioo a b ∧ P y → Q y := by
  rintro y ⟨⟨h1, h2⟩, hy⟩
  exact k y h1 h2 hy

/-! ### R43. `hg.injOn hx hy heq` · a strictly monotone function hits each value at most once: from
`hg : StrictAntiOn g s`, `hx : x ∈ s`, `hy : y ∈ s` and `heq : g x = g y`, get `x = y`.
To get `heq` from `g x = 0` and `g y = 0`, write `hx0.trans hy0.symm`. -/
example (g : ℝ → ℝ) (s : Set ℝ) (x y : ℝ) (hg : StrictAntiOn g s) (hx : x ∈ s) (hy : y ∈ s)
    (hx0 : g x = 0) (hy0 : g y = 0) : x = y := by
  exact hg.injOn hx hy (hx0.trans hy0.symm)

/-! ### R44. `rcases le_or_gt a b with h | h` · goal list: one goal with `h : a ≤ b`, one with
`h : b < a` -/
example (a b : ℝ) (G : Prop) (k1 : a ≤ b → G) (k2 : b < a → G) : G := by
  rcases le_or_gt a b with h | h
  exact k1 h
  exact k2 h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A derivative from the inside out, then `congr_deriv`: R6–R11, R3, R13, R14
`tilt c x = Real.log (1 + x) + c * Real.log (2 - x)` has derivative `1 / (1 + x) - c / (2 - x)`. -/
example (c x : ℝ) (hA : 0 < 1 + x) (hB : 0 < 2 - x) :
    HasDerivAt (tilt c) ((2 - x - c * (1 + x)) / ((1 + x) * (2 - x))) x := by
  have hw := (hasDerivAt_id' x).const_add 1
  have hl := (hasDerivAt_id' x).const_sub 2
  have h := (hw.log hA.ne').fun_add ((hl.log hB.ne').const_mul c)
  unfold tilt
  apply h.congr_deriv
  field_simp
  ring

/-! ### W2. Strictly increasing from a positive derivative: R15–R21, R2
`Real.log (1 + x)` has derivative `1 / (1 + x)`, positive on `[0, 1]`. -/
example : StrictMonoOn (fun x => Real.log (1 + x)) (Set.Icc 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 1)
  · intro x hx
    obtain ⟨hx0, hx1⟩ := hx
    have hA : (0 : ℝ) < 1 + x := by linarith
    exact (((hasDerivAt_id' x).const_add 1).log hA.ne').continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    obtain ⟨hx0, hx1⟩ := hx
    have hA : (0 : ℝ) < 1 + x := by linarith
    rw [(((hasDerivAt_id' x).const_add 1).log hA.ne').deriv]
    exact div_pos one_pos hA

/-! ### W3. A number with a very negative log, from `Real.exp`: R26, R27, R28, R30 -/
example : ∃ t, 0 < t ∧ t < 1 ∧ Real.log t ≤ -5 := by
  refine ⟨Real.exp (-5), ?_, ?_, ?_⟩
  · positivity
  · rw [Real.exp_lt_one_iff, neg_lt_zero]
    norm_num
  · rw [Real.log_exp]

/-! ### W4. One zero, by the intermediate value theorem and strict monotonicity: R39–R43
On `[a, b]` a continuous, strictly decreasing `g` that starts above 0 and ends below 0 has exactly
one zero. -/
example (g : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b) (hc : ContinuousOn g (Set.Icc a b))
    (hg : StrictAntiOn g (Set.Icc a b)) (ha : 0 < g a) (hb : g b < 0) :
    ∃! x, x ∈ Set.Icc a b ∧ g x = 0 := by
  obtain ⟨c, ⟨hc1, hc2⟩, hgc⟩ := intermediate_value_Icc' hab hc ⟨hb.le, ha.le⟩
  refine ⟨c, ⟨⟨hc1, hc2⟩, hgc⟩, ?_⟩
  rintro y ⟨⟨hy1, hy2⟩, hy⟩
  exact hg.injOn ⟨hy1, hy2⟩ ⟨hc1, hc2⟩ (hy.trans hgc.symm)

end H166Guide
