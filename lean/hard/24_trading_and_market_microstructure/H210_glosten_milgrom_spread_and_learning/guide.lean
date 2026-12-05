/- Guide for H210 (Glosten-Milgrom: the spread widens with informed trading, and prices learn from order flow).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
`G : Prop` is a goal the entry does not care about.
The guide's own objects, which are NOT the exercise's:
  `share`    the fraction `x / (x + y)` of a volume that is `x`;
  `fill`     one step of a tank whose level doubles on `true` and halves on `false`;
  `fillAll`  the tank after a list of steps (a `List.foldl`), and `net` (#true − #false).
Part W: worked combinations on these objects.
Assumed: Lean basics (E001–E033), `ring` and `linarith`, and the entries of M355.
-/
import Mathlib

namespace H210Guide

/-- The fraction of the total volume `x + y` that is `x`. -/
noncomputable def share (x y : ℝ) : ℝ := x / (x + y)

/-- One step of the tank: the level doubles on `true`, halves on `false`. -/
noncomputable def fill (v : ℝ) (b : Bool) : ℝ := if b then 2 * v else v / 2

/-- The level after the steps `bs`, first step first. -/
noncomputable def fillAll (v : ℝ) (bs : List Bool) : ℝ := bs.foldl fill v

/-- The number of `true`s minus the number of `false`s. -/
def net : List Bool → ℤ
  | [] => 0
  | b :: bs => net bs + (if b then 1 else -1)

/-! # Part R · Reference entries -/

/-! ## Positive denominators -/

/-! ### R1. `nlinarith` · closes an inequality that needs a product of two hypotheses
It multiplies pairs of hypotheses and goal terms, then runs `linarith`. Put the facts it should
multiply in the context first (`have h1 : …`): it does not invent them. -/
example (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 0 < a * b + a := by
  nlinarith

/-! ### R2. `mul_pos` · `0 < a → 0 < b → 0 < a * b` · context gains the product fact -/
example (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (G : Prop) (hg : 0 < a * b → G) : G := by
  have h := mul_pos ha hb
  exact hg h

/-! ### R3. `obtain ⟨h1, -, -⟩ := h` · context: a conjunction taken apart; `-` drops a part
Works on an earlier theorem applied to its arguments: `obtain ⟨h1, -, -⟩ := thm a b ha hb`. -/
example (A B C G : Prop) (h : A ∧ B ∧ C) (hg : A → G) : G := by
  obtain ⟨h1, -, -⟩ := h
  exact hg h1

/-! ## Clearing denominators by cross-multiplying -/

/-! ### R4. `unfold d` · goal: the name `d` → its body
`unfold d₁ d₂` unfolds several names; each must occur in the goal, or `unfold` fails. -/
example (x y : ℝ) (P : ℝ → Prop) (h : P (x / (x + y))) : P (share x y) := by
  unfold share
  exact h

/-! ### R5. `div_eq_div_iff` · `b ≠ 0 → d ≠ 0 → (a / b = c / d ↔ a * d = c * b)` · goal -/
example (a b c d : ℝ) (hb : b ≠ 0) (hd : d ≠ 0) (h : a * d = c * b) : a / b = c / d := by
  rw [div_eq_div_iff hb hd]
  exact h

/-! ### R6. `ha.ne'` · `0 < a` → `a ≠ 0` (the lemma `LT.lt.ne'`, written as a field of `ha`) -/
example (a : ℝ) (ha : 0 < a) (G : Prop) (hg : a ≠ 0 → G) : G := by
  have h := ha.ne'
  exact hg h

/-! ### R7. `div_sub_div` · `b ≠ 0 → d ≠ 0 → a / b - c / d = (a * d - b * c) / (b * d)` · goal
Its first two arguments are `a` and `c`; write `div_sub_div _ _ hb hd` and let `rw` find them. -/
example (a b c d : ℝ) (hb : b ≠ 0) (hd : d ≠ 0) (P : ℝ → Prop) (h : P ((a * d - b * c) / (b * d))) :
    P (a / b - c / d) := by
  rw [div_sub_div _ _ hb hd]
  exact h

/-! ## Inequalities with a positive denominator -/

/-! ### R8. `div_le_iff₀` · `0 < c → (b / c ≤ a ↔ b ≤ a * c)` · goal -/
example (a b c : ℝ) (hc : 0 < c) (h : b ≤ a * c) : b / c ≤ a := by
  rw [div_le_iff₀ hc]
  exact h

/-! ### R9. `mul_nonneg` · `0 ≤ a → 0 ≤ b → 0 ≤ a * b` · context gains the product fact -/
example (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (G : Prop) (hg : 0 ≤ a * b → G) : G := by
  have h := mul_nonneg ha hb
  exact hg h

/-! ### R10. `sub_nonneg.2` · `sub_nonneg : 0 ≤ a - b ↔ b ≤ a`; `.2` turns `b ≤ a` into `0 ≤ a - b` -/
example (a b : ℝ) (hab : a ≤ b) (G : Prop) (hg : 0 ≤ b - a → G) : G := by
  have h := sub_nonneg.2 hab
  exact hg h

/-! ### R11. `hab.le` · `a < b` → `a ≤ b` (the lemma `LT.lt.le`, written as a field of `hab`) -/
example (a b : ℝ) (hab : a < b) (G : Prop) (hg : a ≤ b → G) : G := by
  have h := hab.le
  exact hg h

/-! ### R12. `linarith` with products · closes a goal that is linear once every product is expanded
A product of unknowns such as `a * x` counts as one atom, so `h : 0 ≤ a * (x - y)` is read as
`0 ≤ a * x - a * y`. It also reads `(fun t => g t) x` as `g x`. -/
example (a x y : ℝ) (g : ℝ → ℝ) (h : 0 ≤ a * (x - y)) (hg : (fun t => 2 * g t) x < 0) :
    a * y + 2 * g x ≤ a * x := by
  linarith

/-! ### R13. `le_div_iff₀` · `0 < c → (a ≤ b / c ↔ a * c ≤ b)` · goal -/
example (a b c : ℝ) (hc : 0 < c) (h : a * c ≤ b) : a ≤ b / c := by
  rw [le_div_iff₀ hc]
  exact h

/-! ## Monotonicity -/

/-! ### R14. `sq_nonneg` · `0 ≤ a ^ 2` for any real `a` · context gains the fact -/
example (c : ℝ) (G : Prop) (hg : 0 ≤ c ^ 2 → G) : G := by
  have h := sq_nonneg c
  exact hg h

/-! ### R15. `h1.trans h2` · `a ≤ b` and `b ≤ c` → `a ≤ c` (the lemma `le_trans`) -/
example (a b c : ℝ) (h1 : a ≤ b) (h2 : b ≤ c) (G : Prop) (hg : a ≤ c → G) : G := by
  have h := h1.trans h2
  exact hg h

/-! ### R16. `intro a ha b hb hab` on `StrictMonoOn f s` · goal → `f a < f b`; context gains five names
`StrictMonoOn f s` means `∀ a ∈ s, ∀ b ∈ s, a < b → f a < f b`, and `intro` sees through the name. -/
example (f : ℝ → ℝ) (s : Set ℝ) (h : ∀ a ∈ s, ∀ b ∈ s, a < b → f a < f b) : StrictMonoOn f s := by
  intro a ha b hb hab
  exact h a ha b hb hab

/-! ### R17. `obtain ⟨h0, h1⟩ := ha` on `ha : a ∈ Set.Icc l u` · context: `l ≤ a` and `a ≤ u`
`Set.Icc l u` is the closed interval `[l, u]`; membership is the pair of bounds. -/
example (a : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1) (G : Prop) (hg : 0 ≤ a → a ≤ 1 → G) : G := by
  obtain ⟨h0, h1⟩ := ha
  exact hg h0 h1

/-! ### R18. `positivity` reading hypotheses · closes `0 < (b - a) * x` given `a < b` and `0 < x`
It proves `0 < e` from the shape of `e`; for a factor `b - a` (or an atom `x`) it looks for a
hypothesis `a < b` (or `0 < x`) in the context. Without that hypothesis it fails. -/
example (a b x : ℝ) (hab : a < b) (hx : 0 < x) : 0 < (b - a) * (4 * x) := by
  positivity

/-! ### R19. `mul_lt_mul_of_pos_left` · `b < c → 0 < a → a * b < a * c` · context gains the fact -/
example (a b c : ℝ) (hbc : b < c) (ha : 0 < a) (G : Prop) (hg : a * b < a * c → G) : G := by
  have h := mul_lt_mul_of_pos_left hbc ha
  exact hg h

/-! ### R20. `simp only` (no lemmas) · goal: `(fun t => e t) x` → `e x` (beta reduction)
`rw` cannot find `e x` inside an unapplied `fun`; this step makes it visible. -/
example (x y : ℝ) (h : 2 * x < 2 * y) : (fun t => 2 * t) x < (fun t => 2 * t) y := by
  simp only
  exact h

/-! ### R21. `div_lt_div_iff₀` · `0 < b → 0 < d → (a / b < c / d ↔ a * d < c * b)` · goal -/
example (a b c d : ℝ) (hb : 0 < b) (hd : 0 < d) (h : a * d < c * b) : a / b < c / d := by
  rw [div_lt_div_iff₀ hb hd]
  exact h

/-! ## Contradiction -/

/-! ### R22. `le_rfl`, `zero_le_one` · `a ≤ a` and `0 ≤ 1`; with `⟨_, _⟩` they build `0 ∈ Set.Icc 0 1` -/
example : (0 : ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl, zero_le_one⟩

/-! ### R23. `by_contra h` · goal `G` → `False`; context gains `h : ¬G` -/
example (x : ℝ) (hx : x ≠ 0 → False) : x = 0 := by
  by_contra hne
  exact hx hne

/-! ### R24. `lt_of_le_of_ne` · `a ≤ b → a ≠ b → a < b`; `Ne.symm` turns `x ≠ 0` into `0 ≠ x` -/
example (x : ℝ) (h0 : 0 ≤ x) (hne : ¬x = 0) (G : Prop) (hg : 0 < x → G) : G := by
  have h := lt_of_le_of_ne h0 (Ne.symm hne)
  exact hg h

/-! ### R25. Using `hf : StrictMonoOn f s` · `hf ha hb hab : f a < f b`, given `a ∈ s`, `b ∈ s`, `a < b` -/
example (f : ℝ → ℝ) (hf : StrictMonoOn f (Set.Icc 0 1)) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hpos : 0 < x) (G : Prop) (hg : f 0 < f x → G) : G := by
  have h := hf ⟨le_rfl, zero_le_one⟩ ⟨hx0, hx1⟩ hpos
  exact hg h

/-! ## One Bayes step: cases, `if`, integer powers, `field_simp` -/

/-! ### R26. `cases b` on `b : Bool` · goal list: one goal for `false`, one for `true` (in that order) -/
example (P : Bool → Prop) (hf : P false) (ht : P true) (b : Bool) : P b := by
  cases b
  exact hf
  exact ht

/-! ### R27. `simp only [d, Bool.false_eq_true, ↓reduceIte]` · goal: `if false then x else y` → `y`
After unfolding `d`, `↓reduceIte` evaluates an `if` whose condition is a literal. For `false` the
condition prints as `false = true`, which `Bool.false_eq_true` turns into `False` first. -/
example (v : ℝ) (P : ℝ → Prop) (h : P (v / 2)) : P (fill v false) := by
  simp only [fill, Bool.false_eq_true, ↓reduceIte]
  exact h

/-! ### R28. `zpow_neg_one`, `zpow_one` · `a ^ (-1 : ℤ) = a⁻¹` and `a ^ (1 : ℤ) = a` · goal
An integer exponent `ℤ` (`zpow`) allows negative powers; `^ (-1)` is the inverse. -/
example (a : ℝ) (P : ℝ → Prop) (h : P a⁻¹) : P (a ^ (-1 : ℤ)) := by
  rw [zpow_neg_one]
  exact h

example (a : ℝ) (P : ℝ → Prop) (h : P a) : P (a ^ (1 : ℤ)) := by
  rw [zpow_one]
  exact h

/-! ### R29. `div_pos` · `0 < a → 0 < b → 0 < a / b` -/
example (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 0 < a / b := div_pos ha hb

/-! ### R30. `div_lt_one` · `0 < b → (a / b < 1 ↔ a < b)` · goal -/
example (a b : ℝ) (hb : 0 < b) (h : a < b) : a / b < 1 := by
  rw [div_lt_one hb]
  exact h

/-! ### R31. `field_simp` · goal: every `/` multiplied out, given a `≠ 0` fact for each factor it cancels
It finds those facts in the context only in the literal form it needs (`1 - x ≠ 0`, `y ≠ 0`): add
them first with `have`. Then `ring` finishes. -/
example (x y : ℝ) (hx : 1 - x ≠ 0) (hy : y ≠ 0) (h : x * y = (1 - x) * 2) :
    x / (1 - x) = 2 / y := by
  field_simp
  exact h

/-! ## Folding over a list -/

/-! ### R32. `induction l generalizing x with | nil => ?_ | cons b bs ih => ?_` · goal list and context
`generalizing x` makes the induction hypothesis hold for EVERY `x`; hypotheses about `x` (here
`hx : Q x`) are generalized with it, so `ih` asks for them again. -/
example {α : Type} (Q : ℝ → Prop) (P : ℝ → List α → Prop) (l : List α) (x : ℝ) (hx : Q x)
    (hnil : ∀ x, P x []) (hcons : ∀ b bs x, Q x → (∀ x, Q x → P x bs) → P x (b :: bs)) :
    P x l := by
  induction l generalizing x with | nil => ?_ | cons b bs ih => ?_
  · exact hnil x
  · exact hcons b bs x hx ih

/-! ### R33. `simp only [d, List.foldl_cons] at h ⊢` · a hypothesis and the goal: `d` unfolded,
one `foldl` step taken, in both places at once (so `rw [h]` still matches the goal)
`List.foldl_cons : List.foldl f s (b :: l) = List.foldl f (f s b) l`. -/
example (v w : ℝ) (b : Bool) (bs : List Bool) (h : fillAll (fill v b) bs = w) :
    fillAll v (b :: bs) = w := by
  simp only [fillAll, List.foldl_cons] at h ⊢
  exact h

/-! ### R34. `zpow_add₀` · `a ≠ 0 → a ^ (m + n) = a ^ m * a ^ n` for integers `m n` · goal -/
example (a : ℝ) (ha : a ≠ 0) (m n : ℤ) (P : ℝ → Prop) (h : P (a ^ m * a ^ n)) : P (a ^ (m + n)) := by
  rw [zpow_add₀ ha]
  exact h

/-! ## Cancelling what `field_simp` leaves -/

/-! ### R35. `add_sub_cancel_left` · `a + b - a = b` · goal
`field_simp` writes `1 - a / (a + b)` as `(a + b - a) / (a + b)` and leaves `a + b - a` alone when
`a`, `b` are folded names; this rewrite cancels it. -/
example (a b : ℝ) (P : ℝ → Prop) (h : P b) : P (a + b - a) := by
  rw [add_sub_cancel_left]
  exact h

/-! ### R36. `div_eq_iff` · `c ≠ 0 → (a / c = b ↔ a = b * c)` · goal -/
example (a b c : ℝ) (hc : c ≠ 0) (h : a = b * c) : a / c = b := by
  rw [div_eq_iff hc]
  exact h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. Cross-multiply a definition against a closed form: R4, R5 with R6, then R4 and `ring` -/
example (x y : ℝ) (h : 0 < x + y) : share x y = 3 * x / (3 * x + 3 * y) := by
  have h3 : 0 < 3 * x + 3 * y := by linarith
  unfold share
  rw [div_eq_div_iff h.ne' h3.ne']
  ring

/-! ### W2. A difference of two fractions as one fraction: R7, then R5 with R2, then `ring` -/
example (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 1 / a - 1 / b = (b - a) / (a * b) := by
  rw [div_sub_div _ _ ha.ne' hb.ne']
  rw [div_eq_div_iff (mul_pos ha hb).ne' (mul_pos ha hb).ne']
  ring

/-! ### W3. A strictly increasing fraction on `[0, 1]`: R16, R17, R20, R21, then R12 -/
example : StrictMonoOn (fun x : ℝ => x / (1 + x)) (Set.Icc 0 1) := by
  intro a ha b hb hab
  obtain ⟨ha0, -⟩ := ha
  obtain ⟨hb0, -⟩ := hb
  simp only
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  linarith

/-! ### W4. Strict monotonicity forces a positive value: R23, R24, R25, then R12 -/
example (f : ℝ → ℝ) (hf : StrictMonoOn f (Set.Icc 0 1)) (h0 : f 0 = 0) (x : ℝ) (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) (hfx : f x = 0) : x = 0 := by
  by_contra hne
  have hpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hne)
  have hlt := hf ⟨le_rfl, zero_le_one⟩ ⟨hx0, hx1⟩ hpos
  linarith

/-! ### W5. Fractions with `field_simp`: `≠ 0` facts first, then R31 and `ring` -/
example (x y : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x + y ≠ 0) :
    share x y * (1 / x + 1 / y) = 1 / y := by
  unfold share
  field_simp
  ring

/-! ### W6. One tank step per Boolean, as an integer power of 2: R26, R27, R28 -/
example (v : ℝ) (b : Bool) : fill v b = v * 2 ^ (if b then (1 : ℤ) else -1) := by
  cases b
  · simp only [fill, Bool.false_eq_true, ↓reduceIte]
    rw [zpow_neg_one]
    ring
  · simp only [fill, ↓reduceIte]
    rw [zpow_one]
    ring

/-! ### W7. The tank after a list of steps: R32, R33, R34 (the start level varies) -/
example (v : ℝ) (bs : List Bool) : fillAll v bs = v * 2 ^ net bs := by
  induction bs generalizing v with | nil => ?_ | cons b bs ih => ?_
  · simp [fillAll, net]
  · have h2 := ih (fill v b)
    simp only [fillAll, List.foldl_cons, net] at h2 ⊢
    rw [h2, zpow_add₀ two_ne_zero]
    cases b
    · simp only [fill, Bool.false_eq_true, ↓reduceIte]
      rw [zpow_neg_one]
      ring
    · simp only [fill, ↓reduceIte]
      rw [zpow_one]
      ring

/-! ### W8. The odds of a share: R4, R31, then R35, R36 and `ring` -/
example (x y : ℝ) (hx : 0 < x) (hy : 0 < y) : share x y / (1 - share x y) = x / y := by
  unfold share
  field_simp
  rw [add_sub_cancel_left, div_eq_iff hy.ne']
  ring

/-! ### W9. A weighted average is the mark at the share: R4, R31 (with `0 < x + y`), then `ring` -/
example (a b x y : ℝ) (h : 0 < x + y) :
    (a * x + b * y) / (x + y) = share x y * a + (1 - share x y) * b := by
  unfold share
  field_simp
  ring

end H210Guide
