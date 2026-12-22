/- Guide for H141 (M/M/1 has a stationary law iff λ < μ, and it is geometric).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. `G` is a goal
that the step does not touch. A hypothesis `g` or `h` in an entry is only there to finish the example.
Part W: worked combinations on objects that are NOT the exercise's (other recurrences, an arbitrary series).
Assumed: Lean basics (E001–E033).
-/
import Mathlib

open Filter Topology

namespace H141Guide

/-! # Part R · Reference entries -/

/-! ## Induction along a recurrence -/

/-- A toy definition with an `∧` inside: `a` starts at 1 and never goes down. -/
def Grows (a : ℕ → ℝ) : Prop := a 0 = 1 ∧ ∀ n, a n ≤ a (n + 1)

/-! ### R1. `obtain ⟨h0, hstep⟩ := h` · context: a hypothesis with parts → its parts
It looks through the definition `Grows`; no `unfold` is needed. Write `-` for a part you do not want. -/
example (a : ℕ → ℝ) (G : Prop) (g : a 0 = 1 → (∀ n, a n ≤ a (n + 1)) → G) (h : Grows a) : G := by
  obtain ⟨h0, hstep⟩ := h
  exact g h0 hstep

/-! ### R2. `induction n with` · goal → one goal for `0`, one for `n + 1` with `ih` in the context
In the exercise put each proof after its `=>` (W1). Here `?_` leaves the goal open, so that the infoview shows
both goals together. -/
example (Q : ℕ → Prop) (h0 : Q 0) (hs : ∀ n, Q n → Q (n + 1)) (n : ℕ) : Q n := by
  induction n with
  | zero => ?_
  | succ n ih => ?_
  · exact h0
  · exact hs n ih

/-! ### R3. `exact h.symm` · closes `b = a` when `h : a = b` -/
example (x y : ℝ) (h : x = y) : y = x := by
  exact h.symm

/-! ### R4. `linarith [h n]` · closes a goal that is a linear combination of the hypotheses and `h n`
A product such as `c * a 1` counts as one unknown, after multiplying out. -/
example (a : ℕ → ℝ) (c : ℝ) (h : ∀ n, (c + 1) * a n = a (n + 1)) (h0 : c * a 5 = 7) :
    a 6 = 7 + a 5 := by
  linarith [h 5]

/-! ## Fractions and powers -/

/-! ### R5. `rw [eq_div_iff hb.ne']` · goal: `x = a / b` → `x * b = a`
The lemma is `eq_div_iff : c ≠ 0 → (a = b / c ↔ a * c = b)`. From `hb : 0 < b`, `hb.ne'` is `b ≠ 0`. -/
example (x a b : ℝ) (hb : 0 < b) (h : x * b = a) : x = a / b := by
  rw [eq_div_iff hb.ne']
  exact h

/-! ### R6. `rw [pow_succ]` · goal: `r ^ (n + 1)` → `r ^ n * r` -/
example (r : ℝ) (n : ℕ) (P : ℝ → Prop) (h : P (r ^ n * r)) : P (r ^ (n + 1)) := by
  rw [pow_succ]
  exact h

/-! ### R7. `ring` · closes an equation that differs only in the order of `+`, `*` and in `/ b` -/
example (x y a b : ℝ) : a * (x * y) / b = x * (a / b) * y := by
  ring

/-! ### R8. `have h := (div_pos ha hb).le` · context gains `0 ≤ a / b`
`div_pos : 0 < a → 0 < b → 0 < a / b`, and `.le` weakens `<` to `≤`. -/
example (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (G : Prop) (g : 0 ≤ a / b → G) : G := by
  have h := (div_pos ha hb).le
  exact g h

/-! ### R9. `(div_lt_one hb).mpr h`, `(one_le_div hb).mpr h` · context gains `a / b < 1` or `1 ≤ a / b` -/
example (a b c : ℝ) (hb : 0 < b) (h : a < b) (h' : b ≤ c) (G : Prop)
    (g : a / b < 1 → 1 ≤ c / b → G) : G := by
  have h1 := (div_lt_one hb).mpr h
  have h2 := (one_le_div hb).mpr h'
  exact g h1 h2

/-! ### R10. `field_simp` · multiplies out denominators; closes the goal if both sides then agree
It must know that `b` is not 0: `hb : 0 < b` in the context is enough. -/
example (a b x : ℝ) (hb : 0 < b) : b * (x * (a / b)) = a * x := by
  field_simp

/-! ## Building a law -/

/-! ### R11. `refine ⟨?_, ?_⟩` · goal: a definition with `∧` inside → one goal per part -/
example (a : ℕ → ℝ) (h0 : a 0 = 1) (hs : ∀ n, a n ≤ a (n + 1)) : Grows a := by
  refine ⟨?_, ?_⟩
  · exact h0
  · exact hs

/-! ### R12. `exact mul_nonneg hx (pow_nonneg hr n)` · closes `0 ≤ x * r ^ n` -/
example (x r : ℝ) (hx : 0 ≤ x) (hr : 0 ≤ r) (n : ℕ) : 0 ≤ x * r ^ n := by
  exact mul_nonneg hx (pow_nonneg hr n)

/-! ### R13. `have h := hasSum_geometric_of_lt_one h0 h1` · context gains the geometric series -/
example (r : ℝ) (h0 : 0 ≤ r) (h1 : r < 1) (G : Prop)
    (g : HasSum (fun n : ℕ => r ^ n) (1 - r)⁻¹ → G) : G := by
  have h := hasSum_geometric_of_lt_one h0 h1
  exact g h

/-! ### R14. `have h := hf.mul_left c` · context gains the series with all terms and the sum times `c` -/
example (f : ℕ → ℝ) (s c : ℝ) (hf : HasSum f s) (G : Prop)
    (g : HasSum (fun n => c * f n) (c * s) → G) : G := by
  have h := hf.mul_left c
  exact g h

/-! ### R15. `rw [mul_inv_cancel₀ (by linarith)] at h` · hypothesis `h`: `a * a⁻¹` → `1`
The lemma needs `a ≠ 0`. `linarith` proves a `≠` from linear hypotheses. -/
example (r : ℝ) (P : ℝ → Prop) (G : Prop) (g : P 1 → G) (hr : r < 1) (h : P ((1 - r) * (1 - r)⁻¹)) :
    G := by
  rw [mul_inv_cancel₀ (by linarith)] at h
  exact g h

/-- The same `≠` as a named fact, for a lemma that is used later (R27). -/
example (r : ℝ) (G : Prop) (g : 1 - r ≠ 0 → G) (hr : r < 1) : G := by
  have hne : 1 - r ≠ 0 := by linarith
  exact g hne

/-! ## No law: a series whose terms do not go to 0 -/

/-! ### R16. `rintro ⟨x, hA, hB⟩` · goal `¬ ∃ x, …` → `False`; context gains `x` and its properties -/
example (A B : ℝ → Prop) (g : ∀ x, A x → B x → False) : ¬ ∃ x, A x ∧ B x := by
  rintro ⟨x, hA, hB⟩
  exact g x hA hB

/-! ### R17. `le_mul_of_one_le_left`, `one_le_pow₀` · `x ≤ c * x` when `0 ≤ x` and `1 ≤ c` -/
example (r x : ℝ) (n : ℕ) (hx : 0 ≤ x) (hr : 1 ≤ r) : x ≤ r ^ n * x := by
  apply le_mul_of_one_le_left hx
  exact one_le_pow₀ hr

/-! ### R18. `have h := hf.summable.tendsto_atTop_zero` · context gains "the terms tend to 0" -/
example (f : ℕ → ℝ) (s : ℝ) (hf : HasSum f s) (G : Prop) (g : Tendsto f atTop (𝓝 0) → G) : G := by
  have h := hf.summable.tendsto_atTop_zero
  exact g h

/-! ### R19. `have h := ge_of_tendsto' hlim hge` · context gains the lower bound for the limit
All terms are at least `b`, so the limit `l` is too. -/
example (f : ℕ → ℝ) (l b : ℝ) (hlim : Tendsto f atTop (𝓝 l)) (hge : ∀ n, b ≤ f n) (G : Prop)
    (g : b ≤ l → G) : G := by
  have h := ge_of_tendsto' hlim hge
  exact g h

/-! ### R20. `exact le_antisymm h1 h2` · closes `x = y` when `h1 : x ≤ y` and `h2 : y ≤ x` -/
example (x y : ℝ) (h1 : x ≤ y) (h2 : y ≤ x) : x = y := by
  exact le_antisymm h1 h2

/-! ### R21. `funext n` · goal: an equation of functions → the equation at one `n` -/
example (f : ℕ → ℝ) (c : ℝ) (h : ∀ n, f n = c) : f = fun _ => c := by
  funext n
  exact h n

/-! ### R22. `have h := h1.unique h2` · context gains the equation of two sums of one series
`hasSum_zero` is the series with all terms 0; its sum is 0. -/
example (f : ℕ → ℝ) (s t : ℝ) (h1 : HasSum f s) (h2 : HasSum f t) (G : Prop) (g : s = t → G) : G := by
  have h := h1.unique h2
  exact g h

example (s : ℝ) (h2 : HasSum (fun _ : ℕ => (0 : ℝ)) s) (G : Prop) (g : 0 = s → G) : G := by
  have h := hasSum_zero.unique h2
  exact g h

/-! ## The equivalence -/

/-! ### R23. `constructor` · goal `A ↔ B` → `A → B` and `B → A` -/
example (A B : Prop) (h1 : A → B) (h2 : B → A) : A ↔ B := by
  constructor
  · exact h1
  · exact h2

/-! ### R24. `by_contra hn` · goal → `False`; context gains the negated goal
`not_lt.mp hn` turns `hn : ¬x < y` into `y ≤ x`. -/
example (x y : ℝ) (g : y ≤ x → False) : x < y := by
  by_contra hn
  have h := not_lt.mp hn
  exact g h

/-! ### R25. `exact ⟨_, h⟩` · closes `∃ x, A x` when `h : A t`; Lean reads the witness `t` off `h` -/
example (A : ℝ → Prop) (h : A 3) : ∃ x, A x := by
  exact ⟨_, h⟩

/-! ## Solving for the unknown constant -/

/-! ### R26. `have h := hf.mul_right c` · like R14, with `c` on the right -/
example (f : ℕ → ℝ) (s c : ℝ) (hf : HasSum f s) (G : Prop)
    (g : HasSum (fun n => f n * c) (s * c) → G) : G := by
  have h := hf.mul_right c
  exact g h

/-! ### R27. `rw [eq_inv_mul_iff_mul_eq₀ hb] at h` · hypothesis `h`: `a = b⁻¹ * c` → `b * a = c` -/
example (a b c : ℝ) (hb : b ≠ 0) (G : Prop) (g : b * a = c → G) (h : a = b⁻¹ * c) : G := by
  rw [eq_inv_mul_iff_mul_eq₀ hb] at h
  exact g h

/-! ### R28. `rw [hf]` with `hf : f = fun n => …` · the name `f` → the whole function
The `f 0` inside the right side of `hf` stays: `rw` replaces every `f` of the goal once. -/
example (f u : ℕ → ℝ) (P : (ℕ → ℝ) → Prop) (hf : f = fun n => u n + f 0)
    (h : P (fun n => u n + f 0)) : P f := by
  rw [hf]
  exact h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A recurrence over three neighbours becomes one over two: R1, R2, R4
`a (n + 2) - 2 * a (n + 1) + a n = 0` says that the difference of neighbours never changes. -/
def Straight (a : ℕ → ℝ) : Prop := a 1 = a 0 + 5 ∧ ∀ n, a (n + 2) + a n = 2 * a (n + 1)

example (a : ℕ → ℝ) (h : Straight a) (n : ℕ) : a (n + 1) = a n + 5 := by
  obtain ⟨h0, hstep⟩ := h
  induction n with
  | zero => exact h0
  | succ n ih => linarith [hstep n]

/-! ### W2. Terms that stay at 2 or above have no finite sum: R16, R18, R19 -/
example (f : ℕ → ℝ) (hf : ∀ n, 2 ≤ f n) : ¬ ∃ s, HasSum f s := by
  rintro ⟨s, hs⟩
  have h := ge_of_tendsto' hs.summable.tendsto_atTop_zero hf
  linarith

/-! ### W3. Finding the constant that makes a sum equal to 6: R26, R22, R4 -/
example (f : ℕ → ℝ) (c : ℝ) (hf : HasSum f 3) (h : HasSum (fun n => f n * c) 6) : c = 2 := by
  have h' := hf.mul_right c
  have he := h.unique h'
  linarith

end H141Guide
