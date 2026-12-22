/- Guide for H180 (A saturated controller globally stabilizes the integrator).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`G` stands for "the rest of your goal": the step changes only the part shown inside `G (…)`. `T` is a
goal the step leaves alone. The hypotheses `g` and `t` are only there to finish an example.
Part W: worked combinations on objects that are NOT the exercise's (a clipped price, a countdown, halving).
Assumed: Lean basics.
-/
import Mathlib

open Filter Topology

namespace H180Guide

/-! # Part R · Reference entries -/

/-! ## Inequalities with a division -/

/-! ### R1. `(div_lt_iff₀ hc).mp h` · context: from `h : a / c < b`, the fact `a < b * c` -/
example (a b c : ℝ) (T : Prop) (hc : 0 < c) (h : a / c < b) (t : a < b * c → T) : T := by
  have h' := (div_lt_iff₀ hc).mp h
  exact t h'

/-! ### R2. `(one_le_div hc).mpr h` · context: from `h : c ≤ a`, the fact `1 ≤ a / c` -/
example (a c : ℝ) (T : Prop) (hc : 0 < c) (h : c ≤ a) (t : 1 ≤ a / c → T) : T := by
  have h' := (one_le_div hc).mpr h
  exact t h'

/-! ## Case splits for `|…|`, `min`, `max` -/

/-! ### R3. `unfold capped` · goal: the name of a definition → its body -/
def capped (cap x : ℝ) : ℝ := min cap x
example (cap x : ℝ) (G : ℝ → Prop) (g : G (min cap x)) : G (capped cap x) := by
  unfold capped
  exact g

/-! ### R4. `rcases le_total 0 a with h | h` · goal list: the same goal twice, for `0 ≤ a` and for `a ≤ 0` -/
example (a : ℝ) (T : Prop) (t : 0 ≤ a → T) (t' : a ≤ 0 → T) : T := by
  rcases le_total 0 a with h | h
  · exact t h
  · exact t' h

/-! ### R5. `rw [abs_of_nonneg h] at h' ⊢` · context and goal: `|a|` → `a`, for `h : 0 ≤ a` -/
example (a b : ℝ) (G : ℝ → Prop) (h : 0 ≤ a) (h' : b < |a|) (g : b < a → G a) : G |a| := by
  rw [abs_of_nonneg h] at h' ⊢
  exact g h'

/-! ### R6. `rw [abs_of_nonpos h] at h' ⊢` · context and goal: `|a|` → `-a`, for `h : a ≤ 0` -/
example (a b : ℝ) (G : ℝ → Prop) (h : a ≤ 0) (h' : b < |a|) (g : b < -a → G (-a)) : G |a| := by
  rw [abs_of_nonpos h] at h' ⊢
  exact g h'

/-! ### R7. `min_eq_left`, `min_eq_right` · goal: a `min` → the argument that is smaller -/
example (a b : ℝ) (G : ℝ → Prop) (h : a ≤ b) (g : G a) : G (min a b) := by
  rw [min_eq_left h]
  exact g
example (a b : ℝ) (G : ℝ → Prop) (h : b ≤ a) (g : G b) : G (min a b) := by
  rw [min_eq_right h]
  exact g

/-! ### R8. `max_eq_left`, `max_eq_right` · goal: a `max` → the argument that is larger -/
example (a b : ℝ) (G : ℝ → Prop) (h : b ≤ a) (g : G a) : G (max a b) := by
  rw [max_eq_left h]
  exact g
example (a b : ℝ) (G : ℝ → Prop) (h : a ≤ b) (g : G b) : G (max a b) := by
  rw [max_eq_right h]
  exact g

/-! ### R9. `linarith` · closes `≤`, `<`, `=` or `False` that follows by adding multiples of the hypotheses
A product such as `a * c` counts as one unknown, and `c * a` is the same unknown. -/
example (a b c : ℝ) (h1 : 1 < a * c) (h2 : b ≤ -1) : b - c * a ≤ 0 := by
  linarith

/-! ### R10. `(le_div_iff₀ hc).mp h` · context: from `h : a ≤ b / c`, the fact `a * c ≤ b` -/
example (a b c : ℝ) (T : Prop) (hc : 0 < c) (h : a ≤ b / c) (t : a * c ≤ b → T) : T := by
  have h' := (le_div_iff₀ hc).mp h
  exact t h'

/-! ### R11. `rw [abs_mul, abs_of_pos hc]` · goal: `|c * a|` → `c * |a|`, for `hc : 0 < c` -/
example (a c : ℝ) (G : ℝ → Prop) (hc : 0 < c) (g : G (c * |a|)) : G |c * a| := by
  rw [abs_mul]
  rw [abs_of_pos hc]
  exact g

/-! ### R12. `obtain ⟨hl, hr⟩ := abs_le.mp h` · context: `|a| ≤ b` → `-b ≤ a` and `a ≤ b` -/
example (a b : ℝ) (T : Prop) (h : |a| ≤ b) (t : -b ≤ a → a ≤ b → T) : T := by
  obtain ⟨hl, hr⟩ := abs_le.mp h
  exact t hl hr

/-! ### R13. `nlinarith [abs_nonneg a]` · closes an inequality that needs a product of two hypotheses -/
example (a b r : ℝ) (hr : r ≤ 1) (h : |a| ≤ b) : r * |a| ≤ b := by
  nlinarith [abs_nonneg a]

/-! ## Induction along a run -/

/-! ### R14. `induction m with …` · goal → the case `0`, and the case `m + 1` with `ih` in the context -/
example (G : ℕ → Prop) (h0 : G 0) (hs : ∀ m, G m → G (m + 1)) (m : ℕ) : G m := by
  induction m with
  | zero => exact h0
  | succ m ih => exact hs m ih

/-! ### R15. `left`, `right` · goal: `A ∨ B` → the side you choose -/
example (A B : Prop) (ha : A) : A ∨ B := by
  left
  exact ha
example (A B : Prop) (hb : B) : A ∨ B := by
  right
  exact hb

/-! ### R16. `rcases h with ⟨n, hn, h⟩ | h` · goal list: one goal per side of `∨`; the `∃` is opened as well -/
example (G : ℕ → Prop) (B T : Prop) (m : ℕ) (h : (∃ n ≤ m, G n) ∨ B) (t : ∀ n, n ≤ m → G n → T)
    (t' : B → T) : T := by
  rcases h with ⟨n, hn, h⟩ | h
  · exact t n hn h
  · exact t' h

/-! ### R17. `refine ⟨n, ?_, ?_⟩` · goal: `∃ i ≤ m, G i` → `n ≤ m` and `G n`, for the `n` you offer
`omega` proves `n ≤ m + 1` from `n ≤ m`; `le_rfl` is the proof of `m ≤ m`. -/
example (G : ℕ → Prop) (m n : ℕ) (hn : n ≤ m) (g : G n) : ∃ i ≤ m + 1, G i := by
  refine ⟨n, ?_, ?_⟩
  · omega
  · exact g

/-! ### R18. `by_cases h : a ≤ b`, then `push Not at h` · goal list: the same goal for `a ≤ b` and for `b < a` -/
example (a b : ℝ) (T : Prop) (t : a ≤ b → T) (t' : b < a → T) : T := by
  by_cases h : a ≤ b
  · exact t h
  · push Not at h
    exact t' h
example (a b : ℝ) (T : Prop) (h : ¬a ≤ b) (t' : b < a → T) : T := by
  push Not at h
  exact t' h

/-! ### R19. `rw [tank]` for a recursive `tank` · goal: `tank u v (k + 1)` → the body of that case (once) -/
noncomputable def tank (u v : ℝ) : ℕ → ℝ
  | 0 => u
  | k + 1 => tank u v k / 2 + v
example (u v : ℝ) (k : ℕ) (G : ℝ → Prop) (g : G (tank u v k / 2 + v)) : G (tank u v (k + 1)) := by
  rw [tank]
  exact g

/-! ### R20. `push_cast` · goal: the cast `↑(m + 1)` from `ℕ` to `ℝ` → `↑m + 1` -/
example (m : ℕ) (G : ℝ → Prop) (g : G ((m : ℝ) + 1)) : G ((m + 1 : ℕ) : ℝ) := by
  push_cast
  exact g

/-! ### R21. `Nat.le_ceil a` · context gains `a ≤ ↑⌈a⌉₊`: rounding up does not go below `a` -/
example (a : ℝ) (T : Prop) (t : a ≤ (⌈a⌉₊ : ℝ) → T) : T := by
  have h := Nat.le_ceil a
  exact t h

/-! ### R22. `one_div_pos.mpr hc` · context: from `hc : 0 < c`, the fact `0 < 1 / c` -/
example (c : ℝ) (T : Prop) (hc : 0 < c) (t : 0 < 1 / c → T) : T := by
  have h := one_div_pos.mpr hc
  exact t h

/-! ### R23. `simpa using h` · closes the goal when goal and `h` simplify to the same statement -/
example (a : ℝ) (f : ℕ → ℝ) (m : ℕ) (h : f m ≤ a) : f (m + 0) = a ^ 0 * f m ∧ f (m + 0) ≤ a := by
  simpa using h

/-! ### R24. `rw [← Nat.add_assoc]` · goal: `m + (j + 1)` → `m + j + 1`, the form `… + 1` that R19 needs -/
example (m j : ℕ) (G : ℕ → Prop) (g : G (m + j + 1)) : G (m + (j + 1)) := by
  rw [← Nat.add_assoc]
  exact g

/-! ## Limits -/

/-! ### R25. `obtain ⟨n, _, h⟩ := e` · context: `∃ n ≤ m, G n` → a number `n` and `h : G n`; `_` drops `n ≤ m` -/
example (G : ℕ → Prop) (T : Prop) (m : ℕ) (e : ∃ n ≤ m, G n) (t : ∀ n, G n → T) : T := by
  obtain ⟨n, _, h⟩ := e
  exact t n h

/-! ### R26. `rw [← tendsto_add_atTop_iff_nat m]` · goal: `s → 0` → the sequence without its first `m` terms -/
example (s : ℕ → ℝ) (m : ℕ) (g : Tendsto (fun n => s (n + m)) atTop (𝓝 0)) :
    Tendsto s atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat m]
  exact g

/-! ### R27. `funext n` · goal: two sequences are equal → their terms at `n` are equal -/
example (s r : ℕ → ℝ) (g : ∀ n, s n = r n) : (fun n => s n) = fun n => r n := by
  funext n
  exact g n

/-! ### R28. `rw [Nat.add_comm n m]` · goal: `n + m` → `m + n` -/
example (m n : ℕ) (G : ℕ → Prop) (g : G (m + n)) : G (n + m) := by
  rw [Nat.add_comm n m]
  exact g

/-! ### R29. `tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1` · the fact `r ^ n → 0`, for `0 ≤ r < 1` -/
example (r : ℝ) (T : Prop) (h0 : 0 ≤ r) (h1 : r < 1)
    (t : Tendsto (fun n : ℕ => r ^ n) atTop (𝓝 0) → T) : T := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1
  exact t h

/-! ### R30. `h.mul_const c` · from `h : s → 0`, the fact `s n * c → 0 * c` -/
example (s : ℕ → ℝ) (c : ℝ) (T : Prop) (h : Tendsto s atTop (𝓝 0))
    (t : Tendsto (fun n => s n * c) atTop (𝓝 (0 * c)) → T) : T := by
  have h' := h.mul_const c
  exact t h'

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A price kept between 0 and 10: decide the inner `max`, then the outer `min` (R3, R8, R7, R9) -/
def clip (x : ℝ) : ℝ := min 10 (max 0 x)
example (x : ℝ) (h : 12 < x) : clip x - x = 10 - x := by
  unfold clip
  rw [max_eq_right (by linarith)]
  rw [min_eq_left (by linarith)]

/-! ### W2. An equation with `|…|`, by the sign of `x` (R4, R5, R6) -/
example (x : ℝ) (h : 4 < |x|) : |x - x / 2| = |x| / 2 := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx] at h ⊢
    rw [abs_of_nonneg (by linarith)]
    ring
  · rw [abs_of_nonpos hx] at h ⊢
    rw [abs_of_nonpos (by linarith)]
    ring
example (x : ℝ) (h : 4 < |x|) (hx : 0 ≤ x) : |x - x / 2| = |x| / 2 := by
  rw [abs_of_nonneg hx] at h ⊢
  rw [abs_of_nonneg (by linarith)]
  ring

/-! ### W3. From a bound on `|x|` to one on `c * x`, without `|…|` and without the division (R10, R11, R9, R12) -/
example (x c : ℝ) (hc : 0 < c) (h : |x| ≤ 2 / c) : -2 ≤ c * x := by
  have h1 := (le_div_iff₀ hc).mp h
  have h2 : |c * x| ≤ 2 := by
    rw [abs_mul, abs_of_pos hc]
    linarith
  obtain ⟨hl, hr⟩ := abs_le.mp h2
  exact hl

/-! ### W4. "Done already, or one unit closer per step": a countdown reaches 0 (R14–R18) -/
example (s : ℕ → ℕ) (hs : ∀ k, s k ≠ 0 → s (k + 1) < s k) (m : ℕ) :
    (∃ n ≤ m, s n = 0) ∨ s m + m ≤ s 0 := by
  induction m with
  | zero =>
    right
    omega
  | succ m ih =>
    rcases ih with ⟨n, hn, h⟩ | h
    · left
      exact ⟨n, by omega, h⟩
    · by_cases h0 : s m = 0
      · left
        exact ⟨m, by omega, h0⟩
      · right
        have := hs m h0
        omega

/-! ### W5. A formula that holds only below 10: prove the formula and the bound together (R14, R12) -/
example (s : ℕ → ℝ) (h0 : s 0 ≤ 10) (hs : ∀ k, s k ≤ 10 → s (k + 1) = 1 / 2 * s k) (k : ℕ) :
    s k = (1 / 2) ^ k * s 0 ∧ s k ≤ 10 := by
  induction k with
  | zero => simpa using h0
  | succ k ih =>
    obtain ⟨he, hb⟩ := ih
    have h1 := hs k hb
    constructor
    · rw [h1, he]
      ring
    · linarith

/-! ### W6. A formula from step 3 on is enough for a limit (R26–R30, R23) -/
example (s : ℕ → ℝ) (h : ∀ j, s (3 + j) = (1 / 2) ^ j * 7) : Tendsto s atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat 3]
  have hf : (fun n => s (n + 3)) = fun n => (1 / 2) ^ n * 7 := by
    funext n
    rw [Nat.add_comm n 3]
    exact h n
  rw [hf]
  have hp : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa using hp.mul_const 7

/-! ### W7. Offering a rounded-up number (R17, R21, R9) -/
example (a : ℝ) : ∃ n : ℕ, a - 3 * n ≤ 0 := by
  refine ⟨⌈a / 3⌉₊, ?_⟩
  have h := Nat.le_ceil (a / 3)
  linarith

end H180Guide
