/- Guide for H142 (AIMD congestion control converges to fairness).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is often only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (two jars, a counter, a charge).
Assumed: Lean basics.
-/
import Mathlib

open Filter Topology

namespace H142Guide

/-! # Part R · Reference entries -/

/-! ## A machine that runs step by step -/

/-! ### R1. `unfold D`, `rw [D]` · goal: the name `D` → its body
`pour` acts on two jars: if jar 1 holds more than 1, half of it evaporates; if not, jar 2 gains 1. -/
noncomputable def pour (x : ℝ × ℝ) : ℝ × ℝ :=
  if 1 < x.1 then (x.1 / 2, x.2) else (x.1, x.2 + 1)

example (x : ℝ × ℝ) (P : ℝ × ℝ → Prop)
    (h : P (if 1 < x.1 then (x.1 / 2, x.2) else (x.1, x.2 + 1))) : P (pour x) := by
  rw [pour]
  exact h

noncomputable def jars (x₀ : ℝ × ℝ) (n : ℕ) : ℝ × ℝ := pour^[n] x₀

example (x₀ : ℝ × ℝ) (n : ℕ) (P : ℝ × ℝ → Prop) (h : P (pour^[n] x₀)) : P (jars x₀ n) := by
  unfold jars
  exact h

/-! ### R2. `Function.iterate_succ_apply'` · goal: `f^[n + 1] x` → `f (f^[n] x)` -/
example {α : Type} (f : α → α) (x : α) (n : ℕ) (P : α → Prop) (h : P (f (f^[n] x))) :
    P (f^[n + 1] x) := by
  rw [Function.iterate_succ_apply']
  exact h

/-! ### R3. `induction n with …` · goal → one goal for `0`, one for `n + 1` with `ih`
In a real proof, write the tactics of each case after its `=>` in place of `?_`. -/
example (Q : ℕ → Prop) (h0 : Q 0) (hs : ∀ n, Q n → Q (n + 1)) (n : ℕ) : Q n := by
  induction n with
  | zero => ?_
  | succ n ih => ?_
  · exact h0
  · exact hs n ih

/-! ### R4. `obtain ⟨…⟩ := h` · context: takes an `∧` or an `∃` apart -/
example (A B G : Prop) (h : A ∧ B) (g : A → B → G) : G := by
  obtain ⟨ha, hb⟩ := h
  exact g ha hb

example (Q : ℕ → Prop) (G : Prop) (n : ℕ) (h : ∃ u, n ≤ u ∧ Q u) (g : ∀ u, n ≤ u → Q u → G) : G := by
  obtain ⟨u, hu, hq⟩ := h
  exact g u hu hq

/-! ### R5. `split_ifs with h` · goal with an `if` → one goal per branch, with the condition as `h` -/
example {α : Type} (A : Prop) [Decidable A] (x y : α) (P : α → Prop) (hx : A → P x) (hy : ¬A → P y) :
    P (if A then x else y) := by
  split_ifs with h
  · exact hx h
  · exact hy h

/-! ### R6. `positivity` · closes `0 ≤ e` or `0 < e`, reading the signs of the variables from the context -/
example (a x : ℝ) (ha : 0 < a) (hx : 0 ≤ x) : 0 ≤ a * x := by
  positivity

example (a x : ℝ) (ha : 0 < a) (hx : 0 ≤ x) : 0 ≤ x + a := by
  positivity

/-! ## Bounds on real numbers -/

/-! ### R7. `le_max_left`, `le_rfl` · close `a ≤ max a b` and `a ≤ a` -/
example (a b : ℝ) : a ≤ max a b := by
  exact le_max_left _ _

example (a : ℝ) : a ≤ a := by
  exact le_rfl

/-! ### R8. `refine le_trans ?_ h` · goal: `a ≤ c` → `a ≤ b`, when `h : b ≤ c` -/
example (a b c : ℝ) (h : b ≤ c) (g : a ≤ b) : a ≤ c := by
  refine le_trans ?_ h
  exact g

/-! ### R9. `dsimp only` · goal: a component of a written-out pair → that component -/
example (a b : ℝ) (P : ℝ → ℝ → Prop) (h : P a b) : P (a, b).1 (a, b).2 := by
  dsimp only
  exact h

/-! ### R10. `mul_add`, `mul_sub` right to left · goal: a common factor is taken out -/
example (a b c : ℝ) (P : ℝ → Prop) (h : P (a * (b + c))) : P (a * b + a * c) := by
  rw [← mul_add]
  exact h

example (a b c : ℝ) (P : ℝ → Prop) (h : P (a * (b - c))) : P (a * b - a * c) := by
  rw [← mul_sub]
  exact h

/-! ### R11. `mul_le_of_le_one_left` · goal `a * b ≤ b` → the goals `0 ≤ b` and `a ≤ 1` -/
example (a b : ℝ) (hb : 0 ≤ b) (ha : a ≤ 1) : a * b ≤ b := by
  apply mul_le_of_le_one_left
  · exact hb
  · exact ha

/-! ### R12. `add_nonneg`, `abs_nonneg` · close `0 ≤ a + b` and `0 ≤ |a|` -/
example (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  exact add_nonneg ha hb

example (a : ℝ) : 0 ≤ |a| := by
  exact abs_nonneg a

/-! ### R13. `apply le_max_of_le_right` · goal: `a ≤ max b c` → `a ≤ c` -/
example (a b c : ℝ) (h : a ≤ c) : a ≤ max b c := by
  apply le_max_of_le_right
  exact h

/-! ### R14. `linarith` · closes a goal that follows from the hypotheses by adding and scaling them
It reads `¬a < b` as `b ≤ a`. Products of variables are unknowns to it. -/
example (a x y : ℝ) (h : ¬a < x) (hy : y ≤ 3) : x + 2 * y ≤ a + 6 := by
  linarith

/-! ### R15. `abs_mul`, `abs_of_pos` · goal: a positive factor leaves the absolute value -/
example (a b : ℝ) (ha : 0 < a) (P : ℝ → Prop) (h : P (a * |b|)) : P |a * b| := by
  rw [abs_mul]
  rw [abs_of_pos ha]
  exact h

/-! ### R16. `add_sub_add_right_eq_sub` · goal: the same summand on both sides of a `-` cancels -/
example (a b c : ℝ) (P : ℝ → Prop) (h : P (a - b)) : P (a + c - (b + c)) := by
  rw [add_sub_add_right_eq_sub]
  exact h

/-! ## Something must happen within a bounded time -/

/-! ### R17. `by_contra! h` · context gains the negated goal, with the negation pushed inside; goal → `False` -/
example (f : ℕ → ℝ) (c : ℝ) (n m : ℕ) (g : ¬∀ u, n ≤ u → u < m → f u ≤ c) :
    ∃ u, n ≤ u ∧ u < m ∧ c < f u := by
  by_contra! h
  exact g h

/-! ### R18. `push_cast` · goal: a cast `↑(…)` moves inside, down to the variables and numerals
`push_cast at h` does the same in a hypothesis. -/
example (n : ℕ) (P : ℝ → Prop) (h : P ((n : ℝ) + 1)) : P ((n + 1 : ℕ) : ℝ) := by
  push_cast
  exact h

/-! ### R19. `omega` · closes linear facts about ℕ and ℤ, reading the hypotheses
A product of two variables, or an application such as `f n`, is one unknown to it. -/
example (n u w t : ℕ) (hu : u < n * w + w) (ht : n * w + w ≤ t) : u + 1 ≤ t := by
  omega

/-! ### R20. `if_pos`, `if_neg` · goal: an `if` whose condition you know → that branch
`if_neg` wants a proof of `¬A`. `not_lt.mpr` turns `h : b ≤ a` into a proof of `¬a < b`. -/
example {α : Type} (A : Prop) [Decidable A] (x y : α) (P : α → Prop) (hA : A) (h : P x) :
    P (if A then x else y) := by
  rw [if_pos hA]
  exact h

example {α : Type} (a b : ℝ) (x y : α) (P : α → Prop) (hb : b ≤ a) (h : P y) :
    P (if a < b then x else y) := by
  rw [if_neg (not_lt.mpr hb)]
  exact h

/-! ### R21. `Nat.le_ceil` · context gains `r ≤ ↑⌈r⌉₊`; `⌈r⌉₊` is the least natural number ≥ `r` -/
example (r : ℝ) (G : Prop) (g : r ≤ ⌈r⌉₊ → G) : G := by
  have h : r ≤ ⌈r⌉₊ := Nat.le_ceil r
  exact g h

/-! ### R22. `div_le_iff₀` · `a / c ≤ b` → `a ≤ b * c`, for `0 < c`; here in a hypothesis -/
example (a b c : ℝ) (G : Prop) (hc : 0 < c) (h : a / c ≤ b) (g : a ≤ b * c → G) : G := by
  rw [div_le_iff₀ hc] at h
  exact g h

/-! ## Shrinking once per window -/

/-! ### R23. `antitone_nat_of_succ_le` · goal: `Antitone f` → one step, `f (n + 1) ≤ f n` -/
example (f : ℕ → ℝ) (h : ∀ n, f (n + 1) ≤ f n) : Antitone f := by
  apply antitone_nat_of_succ_le
  intro n
  exact h n

/-! ### R24. `induction k generalizing t with …` · as R3, but `ih` holds for every `t` -/
example (Q : ℕ → ℕ → Prop) (h0 : ∀ t, Q 0 t) (hs : ∀ k t, Q k (t + 3) → Q (k + 1) t) (k t : ℕ) :
    Q k t := by
  induction k generalizing t with
  | zero => ?_
  | succ k ih => ?_
  · exact h0 t
  · exact hs k t (ih (t + 3))

/-! ### R25. `pow_zero`, `one_mul`, `mul_zero`, `add_zero`, `add_one_mul` · goal: small rewrites -/
example (a b : ℝ) (P : ℝ → Prop) (h : P b) : P (a ^ 0 * b) := by
  rw [pow_zero]
  rw [one_mul]
  exact h

example (a : ℝ) (f : ℕ → ℝ) (n : ℕ) (P : ℝ → ℝ → Prop) (h : P 0 (f n)) : P (a * 0) (f (n + 0)) := by
  rw [mul_zero]
  rw [add_zero]
  exact h

example (k w : ℕ) (P : ℕ → Prop) (h : P (k * w + w)) : P ((k + 1) * w) := by
  rw [add_one_mul]
  exact h

/-! ### R26. Use `hf : Antitone f` · `hf h : f b ≤ f a`, when `h : a ≤ b` -/
example (f : ℕ → ℝ) (hf : Antitone f) (a b : ℕ) (h : a ≤ b) : f b ≤ f a := by
  apply hf
  exact h

/-! ### R27. `calc` · closes `a ≤ d` by a chain of steps; each `_` repeats the previous right side -/
example (a b c d : ℝ) (h1 : a ≤ b) (h2 : b = c) (h3 : c ≤ d) : a ≤ d := by
  calc a ≤ b := h1
    _ = c := h2
    _ ≤ d := h3

/-! ### R28. `mul_le_mul_of_nonneg_left` · goal `a * b ≤ a * c` → the goals `b ≤ c` and `0 ≤ a` -/
example (a b c : ℝ) (h : b ≤ c) (ha : 0 ≤ a) : a * b ≤ a * c := by
  apply mul_le_mul_of_nonneg_left
  · exact h
  · exact ha

/-! ## Limits -/

/-! ### R29. `tendsto_pow_atTop_nhds_zero_of_lt_one` · context gains `r ^ n → 0`, for `0 ≤ r < 1` -/
example (r : ℝ) (G : Prop) (h0 : 0 ≤ r) (h1 : r < 1)
    (g : Tendsto (fun n : ℕ => r ^ n) atTop (𝓝 0) → G) : G := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1
  exact g h

/-! ### R30. `Nat.tendsto_div_const_atTop` · context gains `n / w → ∞` (division in ℕ), for `w ≠ 0` -/
example (w : ℕ) (G : Prop) (hw : w ≠ 0) (g : Tendsto (fun n : ℕ => n / w) atTop atTop → G) : G := by
  have h := Nat.tendsto_div_const_atTop hw
  exact g h

/-! ### R31. `hf.comp hu` · context gains the limit of `f ∘ u`; the INNER function `u` goes last -/
example (f : ℕ → ℝ) (u : ℕ → ℕ) (G : Prop) (hf : Tendsto f atTop (𝓝 0)) (hu : Tendsto u atTop atTop)
    (g : Tendsto (f ∘ u) atTop (𝓝 0) → G) : G := by
  have h := hf.comp hu
  exact g h

/-! ### R32. `hf.mul_const c`, then `zero_mul` · context gains `f n * c → 0 * c`, and `0 * c` is `0` -/
example (f : ℕ → ℝ) (c : ℝ) (G : Prop) (hf : Tendsto f atTop (𝓝 0))
    (g : Tendsto (fun n => f n * c) atTop (𝓝 0) → G) : G := by
  have h := hf.mul_const c
  rw [zero_mul] at h
  exact g h

/-! ### R33. `squeeze_zero_norm _ hb` · goal `f → 0` → `‖f n‖ ≤ b n` for all `n`, when `hb : b → 0` -/
example (f b : ℕ → ℝ) (hb : Tendsto b atTop (𝓝 0)) (h : ∀ n, ‖f n‖ ≤ b n) :
    Tendsto f atTop (𝓝 0) := by
  apply squeeze_zero_norm _ hb
  intro n
  exact h n

/-! ### R34. `Real.norm_eq_abs` · goal: the norm `‖r‖` of a real number → `|r|` -/
example (r : ℝ) (P : ℝ → Prop) (h : P |r|) : P ‖r‖ := by
  rw [Real.norm_eq_abs]
  exact h

/-! ### R35. `Nat.div_mul_le_self` · closes `n / w * w ≤ n` (division in ℕ rounds down) -/
example (n w : ℕ) : n / w * w ≤ n := by
  exact Nat.div_mul_le_self n w

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. One step of a run, then an invariant: R1, R2, then R3, R4, R5, R6 -/
theorem jars_succ (x₀ : ℝ × ℝ) (n : ℕ) : jars x₀ (n + 1) = pour (jars x₀ n) := by
  unfold jars
  rw [Function.iterate_succ_apply']

example (x₀ : ℝ × ℝ) (h1 : 0 < x₀.1) (h2 : 0 ≤ x₀.2) (n : ℕ) :
    0 < (jars x₀ n).1 ∧ 0 ≤ (jars x₀ n).2 := by
  induction n with
  | zero => exact ⟨h1, h2⟩
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih
    rw [jars_succ, pour]
    split_ifs with h
    · constructor <;> positivity
    · constructor <;> positivity

/-! ### W2. "It happens within 4 steps": R17, a lower bound by induction (R3, R18, R19), contradiction (R14)
A counter `f` starts at 0 or more and gains at least 2 whenever it is at most 5. So it passes 5 before time 4. -/
example (f : ℕ → ℝ) (h0 : 0 ≤ f 0) (hf : ∀ n, f n ≤ 5 → f n + 2 ≤ f (n + 1)) : ∃ u, u < 4 ∧ 5 < f u := by
  by_contra! hno
  have grow : ∀ j : ℕ, j ≤ 3 → 2 * (j : ℝ) ≤ f j := by
    intro j hj
    induction j with
    | zero =>
      push_cast
      linarith
    | succ j ih =>
      have hj' := ih (by omega)
      have hstep := hf j (hno j (by omega))
      push_cast
      linarith
  have hlast := grow 3 le_rfl
  have hle := hno 3 (by omega)
  push_cast at hlast
  linarith

/-! ### W3. Halved in every window of 2 steps: R24, R25, R26, R27, R28 -/
example (q : ℕ → ℝ) (hq : Antitone q) (h2 : ∀ n, q (n + 2) ≤ 1 / 2 * q n) (k t : ℕ) (ht : k * 2 ≤ t) :
    q t ≤ (1 / 2) ^ k * q 0 := by
  induction k generalizing t with
  | zero =>
    rw [pow_zero, one_mul]
    exact hq (Nat.zero_le t)
  | succ k ih =>
    calc q t ≤ q (k * 2 + 2) := hq (by omega)
      _ ≤ 1 / 2 * q (k * 2) := h2 _
      _ ≤ 1 / 2 * ((1 / 2) ^ k * q 0) := mul_le_mul_of_nonneg_left (ih _ le_rfl) (by norm_num)
      _ = (1 / 2) ^ (k + 1) * q 0 := by ring

/-! ### W4. From a bound per window to a limit: R29–R35. The limit is built forward, then used once -/
example (z : ℕ → ℝ) (hz : ∀ k t, k * 3 ≤ t → |z t| ≤ (1 / 4) ^ k * 7) : Tendsto z atTop (𝓝 0) := by
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
  have hb := (hpow.comp (Nat.tendsto_div_const_atTop (n := 3) (by norm_num))).mul_const 7
  rw [zero_mul] at hb
  apply squeeze_zero_norm _ hb
  intro t
  rw [Real.norm_eq_abs]
  apply hz
  exact Nat.div_mul_le_self t 3

end H142Guide
