/- Guide for H140 (Network calculus: tandem servers pay the burst only once).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Some entries use a toy: the late fee of a library, and prices that change from day to day.
Part W: worked combinations on that toy (NOT the exercise's servers).
Assumed: Lean basics.
-/
import Mathlib

open Finset

namespace H140Guide

/-- Toy: the fee after `n` days, when the first `g` days are free and each later day costs `p`. -/
noncomputable def fee (p g : ℝ) (n : ℕ) : ℝ := p * max ((n : ℝ) - g) 0

/-- Toy: `bill x` is what a reader owes on day `x`. There was a day `k` on which a book was borrowed, and
the bill covers the fee since then. -/
def Billed (bill : ℕ → ℝ) (p g : ℝ) : Prop := ∀ x : ℕ, ∃ k ≤ x, fee p g (x - k) ≤ bill x

/-- Toy: a price `m` that rises by at most `c` per day. -/
def Slow (m : ℕ → ℝ) (c : ℝ) : Prop := ∀ k x : ℕ, k ≤ x → m x ≤ m k + c * ((x : ℝ) - k)

/-- Toy: on every day `x`, the price `q x` is at least what `m` was on some day `k ≤ x`. -/
def Trails (m q : ℕ → ℝ) : Prop := ∀ x : ℕ, ∃ k ≤ x, m k ≤ q x

/-- Toy: the lowest price on the days `0, 1, …, n`. -/
noncomputable def low (m : ℕ → ℝ) (n : ℕ) : ℝ := (range (n + 1)).inf' nonempty_range_add_one m

/-! # Part R · Reference entries -/

/-! ## Promises of the form `∀ x, ∃ k ≤ x, …` -/

/-! ### R1. `obtain ⟨k, hk, hb⟩ := h x` · context gains the witness `k` and the facts about it
`h` is stated with a definition that unfolds to `∀ x, ∃ k ≤ x, …`; no `unfold` is needed. -/
example (bill : ℕ → ℝ) (p g : ℝ) (x : ℕ) (G : Prop)
    (e : ∀ k, k ≤ x → fee p g (x - k) ≤ bill x → G) (h : Billed bill p g) : G := by
  obtain ⟨k, hk, hb⟩ := h x
  exact e k hk hb

/-! ### R2. `refine ⟨k, hk, ?_⟩` · goal: `∃ k ≤ x, Q k` → `Q k`, for the `k` you name
The second part must be a proof of `k ≤ x`. -/
example (Q : ℕ → Prop) (k x : ℕ) (hk : k ≤ x) (h : Q k) : ∃ j ≤ x, Q j := by
  refine ⟨k, hk, ?_⟩
  exact h

/-! ### R3. `hk.trans hj` · from `hk : k ≤ j` and `hj : j ≤ x`: `k ≤ x` -/
example (k j x : ℕ) (G : Prop) (e : k ≤ x → G) (hk : k ≤ j) (hj : j ≤ x) : G := by
  have h1 := hk.trans hj
  exact e h1

/-! ## A minimum over `0, 1, …, n` -/

/-! ### R4. `rw [Finset.mem_range]` · goal: `k ∈ range n` → `k < n`; with `at h` in the context -/
example (k n : ℕ) (h : k < n) : k ∈ range n := by
  rw [Finset.mem_range]
  exact h

example (k n : ℕ) (G : Prop) (e : k < n → G) (h : k ∈ range n) : G := by
  rw [Finset.mem_range] at h
  exact e h

/-! ### R5. `omega` · closes linear `=`, `<`, `≤` in `ℕ`, subtraction included, from the hypotheses
`a - b` stops at 0, so `omega` needs the facts that say which number is larger. -/
example (k j n : ℕ) (hk : k ≤ j) (hj : j ≤ n) : n - j + (j - k) = n - k := by
  omega

/-! ### R6. `Finset.inf'_le _ hk` · the minimum is at most the entry at `k`, for `hk : k ∈ range (n + 1)`
Write the inequality out in the `have`; then Lean finds the function (the `_`) and looks inside `low`. -/
example (m : ℕ → ℝ) (k n : ℕ) (G : Prop) (e : low m n ≤ m k → G) (hk : k ∈ range (n + 1)) : G := by
  have h1 : low m n ≤ m k := Finset.inf'_le _ hk
  exact e h1

/-! ### R7. `linarith` · closes a linear inequality that follows from the hypotheses
It multiplies products out, and then treats `a * x`, `a * y`, `max x 0`, `m k` as unknown numbers. -/
example (a x y z : ℝ) (h1 : a * (x - y) ≤ z) (h2 : a * y ≤ 5) : a * x ≤ z + 5 := by
  linarith

/-! ## Inequalities with `max` -/

/-! ### R8. `apply max_le` · goal: `max x y ≤ z` → two goals, `x ≤ z` and `y ≤ z` -/
example (x y z : ℝ) (h1 : x ≤ z) (h2 : y ≤ z) : max x y ≤ z := by
  apply max_le
  · exact h1
  · exact h2

/-! ### R9. `le_max_left x y : x ≤ max x y` and `le_max_right x y : y ≤ max x y` · proof terms -/
example (x y : ℝ) (G : Prop) (e : x ≤ max x y → y ≤ max x y → G) : G := by
  have h1 := le_max_left x y
  have h2 := le_max_right x y
  exact e h1 h2

/-! ### R10. `add_le_add h1 h2` and `add_nonneg h1 h2` · add two inequalities; add two numbers `≥ 0` -/
example (a c x y : ℝ) (G : Prop) (e : a + c ≤ x + y → G) (h1 : a ≤ x) (h2 : c ≤ y) : G := by
  have h := add_le_add h1 h2
  exact e h

example (x y : ℝ) (G : Prop) (e : 0 ≤ x + y → G) (h1 : 0 ≤ x) (h2 : 0 ≤ y) : G := by
  have h := add_nonneg h1 h2
  exact e h

/-! ## Below a minimum; from cycle numbers to real numbers -/

/-! ### R11. `unfold low`, then `apply Finset.le_inf'` · goal: `z ≤ low m n` → `z ≤` every entry
`apply` would find the minimum inside `low` by itself; `unfold` lets you see it first. -/
example (m : ℕ → ℝ) (n : ℕ) (z : ℝ) (h : ∀ k, k ∈ range (n + 1) → z ≤ m k) : z ≤ low m n := by
  unfold low
  apply Finset.le_inf'
  intro k hk
  exact h k hk

/-! ### R12. `simp only [fee]` · goal: a defined name → its body; `simp only [fee] at h` does it in `h` -/
example (p g : ℝ) (n : ℕ) (P : ℝ → Prop) (h : P (p * max ((n : ℝ) - g) 0)) : P (fee p g n) := by
  simp only [fee]
  exact h

example (p g y : ℝ) (n : ℕ) (G : Prop) (e : p * max ((n : ℝ) - g) 0 ≤ y → G)
    (h : fee p g n ≤ y) : G := by
  simp only [fee] at h
  exact e h

/-! ### R13. `rw [Nat.cast_sub hk]` · goal or, with `at h`, context: `↑(n - k)` → `↑n - ↑k`
On `ℕ`, `n - k` stops at 0, so the lemma needs `hk : k ≤ n`. -/
example (n k : ℕ) (P : ℝ → Prop) (G : Prop) (e : P ((n : ℝ) - k) → G) (hk : k ≤ n)
    (h : P ((n - k : ℕ) : ℝ)) : G := by
  rw [Nat.cast_sub hk] at h
  exact e h

/-! With `hk : k < n + 1` instead, let `omega` make the proof of `k ≤ n` on the spot. -/
example (n k : ℕ) (P : ℝ → Prop) (hk : k < n + 1) (h : P ((n : ℝ) - k)) : P ((n - k : ℕ) : ℝ) := by
  rw [Nat.cast_sub (by omega)]
  exact h

/-! ### R14. `have he : a = b := by ring`, then `rw [he]` · goal: an expression → a rearranged one -/
example (x y z : ℝ) (P : ℝ → Prop) (h : P (x + (y - z))) : P (x + y - z) := by
  have he : x + y - z = x + (y - z) := by ring
  rw [he]
  exact h

/-! ## Inequalities with `min` and with products -/

/-! ### R15. `min_le_left`, `min_le_right`, `le_min` · proof terms
`min_le_left x y : min x y ≤ x`, `min_le_right x y : min x y ≤ y`, and `z ≤ min x y` from two bounds. -/
example (x y z : ℝ) (G : Prop) (e : min x y ≤ x → min x y ≤ y → z ≤ min x y → G)
    (hx : z ≤ x) (hy : z ≤ y) : G := by
  have h1 := min_le_left x y
  have h2 := min_le_right x y
  have h3 := le_min hx hy
  exact e h1 h2 h3

/-! ### R16. `mul_le_mul_of_nonneg_left h ha` · from `h : x ≤ y` and `ha : 0 ≤ a`: `a * x ≤ a * y` -/
example (a x y : ℝ) (G : Prop) (e : a * x ≤ a * y → G) (h : x ≤ y) (ha : 0 ≤ a) : G := by
  have h1 := mul_le_mul_of_nonneg_left h ha
  exact e h1

/-! From `ha : 0 < a` you get `0 ≤ a` with `ha.le`. -/
example (a x y : ℝ) (G : Prop) (e : a * x ≤ a * y → G) (h : x ≤ y) (ha : 0 < a) : G := by
  have h1 := mul_le_mul_of_nonneg_left h ha.le
  exact e h1

/-! ### R17. `mul_le_mul_of_nonneg_right h hx` · from `h : a ≤ c` and `hx : 0 ≤ x`: `a * x ≤ c * x` -/
example (a c x : ℝ) (G : Prop) (e : a * x ≤ c * x → G) (h : a ≤ c) (hx : 0 ≤ x) : G := by
  have h1 := mul_le_mul_of_nonneg_right h hx
  exact e h1

/-! ## The bound for one server -/

/-! ### R18. `have h1 := h k x hk` · context gains a "for every" fact, applied to your `k`, `x` -/
example (m : ℕ → ℝ) (c : ℝ) (k x : ℕ) (G : Prop) (e : m x ≤ m k + c * ((x : ℝ) - k) → G)
    (h : Slow m c) (hk : k ≤ x) : G := by
  have h1 := h k x hk
  exact e h1

/-! ### R19. `rw [mul_add, mul_div_cancel₀ c hp] at h` · context: `p * (x + c / p)` → `p * x + c`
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

/-! ### R20. `rw [Nat.cast_add] at h` · context: `↑(n + k)` → `↑n + ↑k`; no side condition -/
example (n k : ℕ) (P : ℝ → Prop) (G : Prop) (e : P ((n : ℝ) + k) → G)
    (h : P ((n + k : ℕ) : ℝ)) : G := by
  rw [Nat.cast_add] at h
  exact e h

/-! ### R21. `rcases le_total k n with h | h` · goal → two goals, with `h : k ≤ n` and with `h : n ≤ k` -/
example (k n : ℕ) (G : Prop) (e1 : k ≤ n → G) (e2 : n ≤ k → G) : G := by
  rcases le_total k n with h | h
  · exact e1 h
  · exact e2 h

/-! ### R22. `have h1 := hm h` · from `hm : Monotone m` and `h : k ≤ n`: `m k ≤ m n` -/
example (m : ℕ → ℝ) (k n : ℕ) (G : Prop) (e : m k ≤ m n → G) (hm : Monotone m) (h : k ≤ n) : G := by
  have h1 := hm h
  exact e h1

/-! ### R23. `mul_nonneg ha hx` · from `ha : 0 ≤ a` and `hx : 0 ≤ x`: `0 ≤ a * x` -/
example (a x : ℝ) (G : Prop) (e : 0 ≤ a * x → G) (ha : 0 ≤ a) (hx : 0 ≤ x) : G := by
  have h1 := mul_nonneg ha hx
  exact e h1

/-! ### R24. `sub_nonneg.2 (Nat.cast_le.2 h)` · from `h : k ≤ n` in `ℕ`: `0 ≤ ↑n - ↑k` in `ℝ`
`Nat.cast_le : ↑k ≤ ↑n ↔ k ≤ n` and `sub_nonneg : 0 ≤ a - b ↔ b ≤ a`; `.2` is the direction `←`. -/
example (k n : ℕ) (h : k ≤ n) : (0 : ℝ) ≤ n - k := by
  apply sub_nonneg.2
  apply Nat.cast_le.2
  exact h

example (k n : ℕ) (G : Prop) (e : (0 : ℝ) ≤ n - k → G) (h : k ≤ n) : G := by
  have h1 : (0 : ℝ) ≤ n - k := sub_nonneg.2 (Nat.cast_le.2 h)
  exact e h1

/-! ## Putting theorems together -/

/-! ### R25. `hp.le.trans h` · from `hp : 0 < x` and `h : x ≤ y`: `0 ≤ y`
`hp.le : 0 ≤ x`, and `.trans` chains two `≤` as in R3, here in `ℝ`. The first must end where the second starts. -/
example (x y : ℝ) (G : Prop) (e : 0 ≤ y → G) (hp : 0 < x) (h : x ≤ y) : G := by
  have h1 : 0 ≤ y := hp.le.trans h
  exact e h1

/-! ### R26. A theorem as an argument of a theorem · context gains the combined fact
`lem` proves `B x n` for every `n`. Leave out its last argument, and `lem x` is a proof of `∀ n, B x n`. -/
example (B : ℝ → ℕ → Prop) (C G : Prop) (e : C → G) (x : ℝ) (use : (∀ n, B x n) → C)
    (lem : ∀ (x : ℝ) (n : ℕ), B x n) : G := by
  have h1 := use (lem x)
  exact e h1

/-! # Part W · Worked combinations (the library and the prices, not the exercise's servers) -/

/-! ### W1. Two promises in a row: R1 twice, then R2, R3, R7
Start at the end: `h2` names the day `j`, and `h1` is asked about that day. -/
example (m q v : ℕ → ℝ) (h1 : Trails m q) (h2 : Trails q v) : Trails m v := by
  intro x
  obtain ⟨j, hj, hv⟩ := h2 x
  obtain ⟨k, hk, hq⟩ := h1 j
  refine ⟨k, hk.trans hj, ?_⟩
  linarith

/-! ### W2. Both directions of a minimum: R11, then R6 twice and R7
The lowest total of two prices is at least the sum of the two lowest prices. -/
example (m q : ℕ → ℝ) (n : ℕ) : low m n + low q n ≤ low (fun k => m k + q k) n := by
  have hm : ∀ k ∈ range (n + 1), low m n ≤ m k := fun k hk => Finset.inf'_le _ hk
  have hq : ∀ k ∈ range (n + 1), low q n ≤ q k := fun k hk => Finset.inf'_le _ hk
  unfold low at *
  apply Finset.le_inf'
  intro k hk
  have h1 := hm k hk
  have h2 := hq k hk
  linarith

/-! ### W3. The smaller of two prices: R12, then R15, R9 → R17 -/
example (p q g : ℝ) (n : ℕ) : fee (min p q) g n ≤ fee p g n := by
  simp only [fee]
  have h1 := mul_le_mul_of_nonneg_right (min_le_left p q) (le_max_right ((n : ℝ) - g) 0)
  exact h1

/-! ### W4. From the definition to real numbers: R1, R12, R13, then R9, R16, R7
The bill is at least `p` for every day beyond the free ones. -/
example (bill : ℕ → ℝ) (p g : ℝ) (hp : 0 ≤ p) (h : Billed bill p g) (x : ℕ) :
    ∃ k : ℕ, p * ((x : ℝ) - k - g) ≤ bill x := by
  obtain ⟨k, hk, hb⟩ := h x
  simp only [fee] at hb
  rw [Nat.cast_sub hk] at hb
  have h1 := mul_le_mul_of_nonneg_left (le_max_left ((x : ℝ) - k - g) 0) hp
  refine ⟨k, ?_⟩
  linarith

/-! ### W5. When does the fee reach a deposit `c`? After `g + c / p` days: R16, R19, then R9, R16, R7 -/
example (p g c : ℝ) (n : ℕ) (hp : 0 < p) (hn : g + c / p ≤ n) : c ≤ fee p g n := by
  have h1 := mul_le_mul_of_nonneg_left hn hp.le
  rw [mul_add, mul_div_cancel₀ c hp.ne'] at h1
  have h2 := mul_le_mul_of_nonneg_left (le_max_left ((n : ℝ) - g) 0) hp.le
  simp only [fee]
  linarith

end H140Guide
