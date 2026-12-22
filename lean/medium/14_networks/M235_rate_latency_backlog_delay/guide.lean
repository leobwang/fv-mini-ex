/- Guide for M235 (Backlog and delay bounds for a rate-latency server).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Some entries use a toy: the late fee of a library. A book is free for `g` days, then costs `p` per day.
Part W: worked combinations on that toy (NOT the exercise's server).
Assumed: Lean basics.
-/
import Mathlib

namespace M235Guide

/-- Toy: the fee after `n` days, when the first `g` days are free and each later day costs `p`. -/
noncomputable def fee (p g : ℝ) (n : ℕ) : ℝ := p * max ((n : ℝ) - g) 0

/-- Toy: `bill x` is what a reader owes on day `x`. There was a day `k` on which a book was borrowed, and
the bill covers the fee since then. -/
def Billed (bill : ℕ → ℝ) (p g : ℝ) : Prop := ∀ x : ℕ, ∃ k ≤ x, fee p g (x - k) ≤ bill x

/-- Toy: a price `m` that rises by at most `c` per day. -/
def Slow (m : ℕ → ℝ) (c : ℝ) : Prop := ∀ k x : ℕ, k ≤ x → m x ≤ m k + c * ((x : ℝ) - k)

/-! # Part R · Reference entries -/

/-! ## Using the definitions -/

/-! ### R1. `obtain ⟨k, hk, hb⟩ := h x` · context gains the witness `k` and the facts about it
`h` is stated with a definition that unfolds to `∀ x, ∃ k ≤ x, …`; no `unfold` is needed. -/
example (bill : ℕ → ℝ) (p g : ℝ) (x : ℕ) (G : Prop)
    (e : ∀ k, k ≤ x → fee p g (x - k) ≤ bill x → G) (h : Billed bill p g) : G := by
  obtain ⟨k, hk, hb⟩ := h x
  exact e k hk hb

/-! ### R2. `have h1 := h k x hk` · context gains a "for every" fact, applied to your `k`, `x` -/
example (m : ℕ → ℝ) (c : ℝ) (k x : ℕ) (G : Prop) (e : m x ≤ m k + c * ((x : ℝ) - k) → G)
    (h : Slow m c) (hk : k ≤ x) : G := by
  have h1 := h k x hk
  exact e h1

/-! ### R3. `simp only [fee] at h` · context: a defined name inside `h` → its body -/
example (p g y : ℝ) (n : ℕ) (G : Prop) (e : p * max ((n : ℝ) - g) 0 ≤ y → G)
    (h : fee p g n ≤ y) : G := by
  simp only [fee] at h
  exact e h

/-! ### R4. `rw [Nat.cast_sub hk] at h` · context: `↑(n - k)` → `↑n - ↑k`
On `ℕ`, `n - k` stops at 0, so the lemma needs `hk : k ≤ n`. -/
example (n k : ℕ) (P : ℝ → Prop) (G : Prop) (e : P ((n : ℝ) - k) → G) (hk : k ≤ n)
    (h : P ((n - k : ℕ) : ℝ)) : G := by
  rw [Nat.cast_sub hk] at h
  exact e h

/-! ## Inequalities with `max` and with products -/

/-! ### R5. `le_max_left x y : x ≤ max x y` and `le_max_right x y : y ≤ max x y` · proof terms -/
example (x y : ℝ) (G : Prop) (e : x ≤ max x y → y ≤ max x y → G) : G := by
  have h1 := le_max_left x y
  have h2 := le_max_right x y
  exact e h1 h2

/-! ### R6. `mul_le_mul_of_nonneg_left h ha` · from `h : x ≤ y` and `ha : 0 ≤ a`: `a * x ≤ a * y` -/
example (a x y : ℝ) (G : Prop) (e : a * x ≤ a * y → G) (h : x ≤ y) (ha : 0 ≤ a) : G := by
  have h1 := mul_le_mul_of_nonneg_left h ha
  exact e h1

/-! From `ha : 0 < a` you get `0 ≤ a` with `ha.le`. -/
example (a x y : ℝ) (G : Prop) (e : a * x ≤ a * y → G) (h : x ≤ y) (ha : 0 < a) : G := by
  have h1 := mul_le_mul_of_nonneg_left h ha.le
  exact e h1

/-! ### R7. `mul_le_mul_of_nonneg_right h hx` · from `h : a ≤ c` and `hx : 0 ≤ x`: `a * x ≤ c * x` -/
example (a c x : ℝ) (G : Prop) (e : a * x ≤ c * x → G) (h : a ≤ c) (hx : 0 ≤ x) : G := by
  have h1 := mul_le_mul_of_nonneg_right h hx
  exact e h1

/-! ### R8. `linarith` · closes a linear inequality that follows from the hypotheses
It multiplies products out, and then treats `a * x`, `a * y`, `max x 0`, `m k` as unknown numbers. -/
example (a x y z : ℝ) (h1 : a * (x - y) ≤ z) (h2 : a * y ≤ 5) : a * x ≤ z + 5 := by
  linarith

/-! ### R9. `rw [mul_add, mul_div_cancel₀ c hp] at h` · context: `p * (x + c / p)` → `p * x + c`
`mul_add : a * (b + c) = a * b + a * c`. `mul_div_cancel₀ c hp : p * (c / p) = c` for `hp : p ≠ 0`. -/
example (p x c y : ℝ) (G : Prop) (e : p * x + c ≤ y → G) (hp : p ≠ 0)
    (h : p * (x + c / p) ≤ y) : G := by
  rw [mul_add] at h
  rw [mul_div_cancel₀ c hp] at h
  exact e h

/-! From `hp : 0 < p` you get `p ≠ 0` with `hp.ne'`. Mind the prime: `hp.ne` is `0 ≠ p`. -/
example (p : ℝ) (G : Prop) (e : p ≠ 0 → G) (hp : 0 < p) : G := by
  have h1 := hp.ne'
  exact e h1

/-! ## The two positions of a time -/

/-! ### R10. `rw [Nat.cast_add] at h` · context: `↑(n + k)` → `↑n + ↑k`; no side condition -/
example (n k : ℕ) (P : ℝ → Prop) (G : Prop) (e : P ((n : ℝ) + k) → G)
    (h : P ((n + k : ℕ) : ℝ)) : G := by
  rw [Nat.cast_add] at h
  exact e h

/-! ### R11. `rcases le_total k n with h | h` · goal → two goals, with `h : k ≤ n` and with `h : n ≤ k` -/
example (k n : ℕ) (G : Prop) (e1 : k ≤ n → G) (e2 : n ≤ k → G) : G := by
  rcases le_total k n with h | h
  · exact e1 h
  · exact e2 h

/-! ### R12. `have h1 := hm h` · from `hm : Monotone m` and `h : k ≤ n`: `m k ≤ m n` -/
example (m : ℕ → ℝ) (k n : ℕ) (G : Prop) (e : m k ≤ m n → G) (hm : Monotone m) (h : k ≤ n) : G := by
  have h1 := hm h
  exact e h1

/-! ### R13. `mul_nonneg ha hx` · from `ha : 0 ≤ a` and `hx : 0 ≤ x`: `0 ≤ a * x` -/
example (a x : ℝ) (G : Prop) (e : 0 ≤ a * x → G) (ha : 0 ≤ a) (hx : 0 ≤ x) : G := by
  have h1 := mul_nonneg ha hx
  exact e h1

/-! ### R14. `sub_nonneg.2 (Nat.cast_le.2 h)` · from `h : k ≤ n` in `ℕ`: `0 ≤ ↑n - ↑k` in `ℝ`
`Nat.cast_le : ↑k ≤ ↑n ↔ k ≤ n` and `sub_nonneg : 0 ≤ a - b ↔ b ≤ a`; `.2` is the direction `←`. -/
example (k n : ℕ) (h : k ≤ n) : (0 : ℝ) ≤ n - k := by
  apply sub_nonneg.2
  apply Nat.cast_le.2
  exact h

example (k n : ℕ) (G : Prop) (e : (0 : ℝ) ≤ n - k → G) (h : k ≤ n) : G := by
  have h1 : (0 : ℝ) ≤ n - k := sub_nonneg.2 (Nat.cast_le.2 h)
  exact e h1

/-! # Part W · Worked combinations (the library, not the exercise's server) -/

/-! ### W1. From the definition to real numbers: R1, R3, R4, then R5, R6, R8
The bill is at least `p` for every day beyond the free ones. -/
example (bill : ℕ → ℝ) (p g : ℝ) (hp : 0 ≤ p) (h : Billed bill p g) (x : ℕ) :
    ∃ k : ℕ, p * ((x : ℝ) - k - g) ≤ bill x := by
  obtain ⟨k, hk, hb⟩ := h x
  simp only [fee] at hb
  rw [Nat.cast_sub hk] at hb
  have h1 := mul_le_mul_of_nonneg_left (le_max_left ((x : ℝ) - k - g) 0) hp
  refine ⟨k, ?_⟩
  linarith

/-! ### W2. A cheaper library never charges more: R3, R5, R7
`fee` stands on both sides, so `simp only` unfolds it in the goal. -/
example (p q g : ℝ) (n : ℕ) (hpq : p ≤ q) : fee p g n ≤ fee q g n := by
  simp only [fee]
  have h1 := mul_le_mul_of_nonneg_right hpq (le_max_right ((n : ℝ) - g) 0)
  exact h1

/-! ### W3. When does the fee reach a deposit `c`? After `g + c / p` days: R6, R9, then R5, R6, R8 -/
example (p g c : ℝ) (n : ℕ) (hp : 0 < p) (hn : g + c / p ≤ n) : c ≤ fee p g n := by
  have h1 := mul_le_mul_of_nonneg_left hn hp.le
  rw [mul_add, mul_div_cancel₀ c hp.ne'] at h1
  have h2 := mul_le_mul_of_nonneg_left (le_max_left ((n : ℝ) - g) 0) hp.le
  simp only [fee]
  linarith

end M235Guide
