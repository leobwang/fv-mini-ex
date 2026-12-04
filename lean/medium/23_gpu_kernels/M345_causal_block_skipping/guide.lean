/- Guide for M345 (Causal mask: skip, mask or pass each KV block).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (a 1-D window whose `if` always
holds, a sum whose tail is zero, a strict bound turned into `m = n + 1 + r`).
Assumed: Lean basics (E001–E033) and M338 (sums over `Finset.range`, `Finset.sum_congr`, `if_pos`).
-/
import Mathlib

namespace M345Guide

/-! # Part R · Reference entries -/

/-! ## Unfolding and comparing sums term by term -/

/-! ### R1. `rw [d]` · goal: a defined name `d x` → its body
`rw [d₁, d₂]` unfolds several names in one go. -/
def sq (x : ℤ) : ℤ := x * x
example (x : ℤ) (P : ℤ → Prop) (h : P (x * x)) : P (sq x) := by
  rw [sq]
  exact h

/-! ### R2. `apply Finset.sum_congr rfl`, then `intro x hx` · goal: equal sums → equal terms
`Finset.sum_congr : s₁ = s₂ → (∀ x ∈ s₂, f x = g x) → s₁.sum f = s₂.sum g`; `rfl` says the two sets
are the same. You get `hx : x ∈ s` to use. -/
example (s : Finset ℕ) (f g : ℕ → ℝ) (h : ∀ x ∈ s, f x = g x) :
    ∑ x ∈ s, f x = ∑ x ∈ s, g x := by
  apply Finset.sum_congr rfl
  intro x hx
  exact h x hx

/-! ### R3. `rw [Finset.mem_range] at hx` · context: `hx : x ∈ Finset.range n` → `hx : x < n` -/
example (x n : ℕ) (hx : x ∈ Finset.range n) (G : Prop) (h : x < n → G) : G := by
  rw [Finset.mem_range] at hx
  exact h hx

/-! ## Block bounds: products and quotients over ℕ -/

/-! ### R4. `Nat.mul_le_mul_left k h` · `a ≤ b → k * a ≤ k * b` · context gains the scaled bound
`a < b` means `a + 1 ≤ b` by definition, so `h : a < b` also gives `k * (a + 1) ≤ k * b`: write the
type you want after `have h1 :`. -/
example (k a b : ℕ) (h : a < b) (G : Prop) (hg : k * (a + 1) ≤ k * b → G) : G := by
  have h1 : k * (a + 1) ≤ k * b := Nat.mul_le_mul_left k h
  exact hg h1

/-! ### R5. `Nat.mul_div_le n k` · `k * (n / k) ≤ n` · rounding down: block `n / k` starts at or
before `n` -/
example (n k : ℕ) (G : Prop) (hg : k * (n / k) ≤ n → G) : G := by
  have h2 : k * (n / k) ≤ n := Nat.mul_div_le n k
  exact hg h2

/-! ### R6. `rw [Nat.mul_add_one] at h` · context: `k * (a + 1)` → `k * a + k` -/
example (k a b : ℕ) (h : k * (a + 1) ≤ k * b) (G : Prop) (hg : k * a + k ≤ k * b → G) : G := by
  rw [Nat.mul_add_one] at h
  exact hg h

/-! ### R7. `omega` · closes linear arithmetic over `ℕ`/`ℤ`, treating each product of variables
(`k * a`) and each quotient by a variable (`n / k`) as one unknown number
Two products are the same unknown only when they are written the same way: `k * (a + 1)` and
`k * a` are unrelated to `omega` until R6 distributes the first. -/
example (k a b n c : ℕ) (hc : c < k) (h1 : k * a + k ≤ k * b) (h2 : k * b ≤ n) :
    c + k * a < n + 1 := by
  omega

/-! ### R8. `if_pos hc`, `if_neg hc` · goal: `if c then a else b` → `a` (from `hc : c`) or `b`
(from `hc : ¬c`)
`rw [if_pos (by omega)]` proves the condition on the spot. -/
example (c : Prop) [Decidable c] (a b : ℝ) (hc : c) (P : ℝ → Prop) (h : P a) :
    P (if c then a else b) := by
  rw [if_pos hc]
  exact h

example (c : Prop) [Decidable c] (a b : ℝ) (hc : ¬c) (P : ℝ → Prop) (h : P b) :
    P (if c then a else b) := by
  rw [if_neg hc]
  exact h

/-! ## A sum that is zero -/

/-! ### R9. `apply Finset.sum_eq_zero`, then `intro x hx` · goal: a sum `= 0` → each term `= 0`
`Finset.sum_eq_zero : (∀ x ∈ s, f x = 0) → ∑ x ∈ s, f x = 0`. -/
example (s : Finset ℕ) (f : ℕ → ℝ) (h : ∀ x ∈ s, f x = 0) : ∑ x ∈ s, f x = 0 := by
  apply Finset.sum_eq_zero
  intro x hx
  exact h x hx

/-! ### R10. `Nat.lt_mul_div_succ n hk` · `0 < k → n < k * (n / k + 1)` · the block after block
`n / k` starts after `n` -/
example (n k : ℕ) (hk : 0 < k) (G : Prop) (hg : n < k * (n / k + 1) → G) : G := by
  have h1 : n < k * (n / k + 1) := Nat.lt_mul_div_succ n hk
  exact hg h1

/-! ## Splitting the block loop -/

/-! ### R11. `Nat.pos_of_mul_pos_left h0` · `0 < a * b → 0 < b` · context gains `0 < b`
`omega` turns `h : n < a * b` into `0 < a * b` first: to it `a * b` is one unknown. -/
example (a b n : ℕ) (h : n < a * b) (G : Prop) (hg : 0 < b → G) : G := by
  have h0 : 0 < a * b := by omega
  have hb : 0 < b := Nat.pos_of_mul_pos_left h0
  exact hg hb

/-! ### R12. `(Nat.div_lt_iff_lt_mul hk).2 h` · `0 < k → (n / k < m ↔ n < m * k)` · context gains
`n / k < m`
`.2` uses an `↔` from right to left (`.1` from left to right). `n / k < m` is `n / k + 1 ≤ m`. -/
example (n m k : ℕ) (hk : 0 < k) (h : n < m * k) (G : Prop) (hg : n / k + 1 ≤ m → G) : G := by
  have hq : n / k + 1 ≤ m := (Nat.div_lt_iff_lt_mul hk).2 h
  exact hg hq

/-! ### R13. `obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h` · context: `m` → `n + r` everywhere
`Nat.exists_eq_add_of_le : n ≤ m → ∃ r, m = n + r`. The pattern `rfl` substitutes the equation, so
`m` disappears from the context and the goal. -/
example (n m : ℕ) (h : n ≤ m) (P : ℕ → Prop) (hp : ∀ r, P (n + r)) : P m := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  exact hp r

/-! ### R14. `Finset.sum_range_add` · goal: a sum over `range (n + m)` → first `n` terms + last `m`
The second sum is re-indexed from 0: its terms are `f (n + x)`, with `n` on the LEFT. `rw` rewrites
the first sum whose range is written `range (_ + _)`. -/
example (f : ℕ → ℝ) (n m : ℕ) (P : ℝ → Prop)
    (h : P (∑ x ∈ Finset.range n, f x + ∑ x ∈ Finset.range m, f (n + x))) :
    P (∑ x ∈ Finset.range (n + m), f x) := by
  rw [Finset.sum_range_add]
  exact h

/-! ### R15. `Finset.sum_range_succ` · goal: a sum over `range (n + 1)` → the first `n` terms + the
last term `f n` -/
example (f : ℕ → ℝ) (n : ℕ) (P : ℝ → Prop) (h : P (∑ x ∈ Finset.range n, f x + f n)) :
    P (∑ x ∈ Finset.range (n + 1), f x) := by
  rw [Finset.sum_range_succ]
  exact h

/-! ### R16. `rw [Finset.sum_congr rfl h]` · goal: one sum → another, from `h : ∀ x ∈ s, f x = g x`
R2 as a rewrite: it changes only the sum over `s` of `f`, wherever it sits in the goal. -/
example (s : Finset ℕ) (f g : ℕ → ℝ) (h : ∀ x ∈ s, f x = g x) (P : ℝ → Prop)
    (hp : P (∑ x ∈ s, g x)) : P (∑ x ∈ s, f x) := by
  rw [Finset.sum_congr rfl h]
  exact hp

/-! ### R17. `rw [Finset.sum_eq_zero h]` · goal: a sum → `0`, from `h : ∀ x ∈ s, f x = 0` -/
example (s : Finset ℕ) (f : ℕ → ℝ) (h : ∀ x ∈ s, f x = 0) (P : ℝ → Prop) (hp : P 0) :
    P (∑ x ∈ s, f x) := by
  rw [Finset.sum_eq_zero h]
  exact hp

/-! ### R18. `add_zero` · goal: `a + 0` → `a` -/
example (a : ℝ) (P : ℝ → Prop) (h : P a) : P (a + 0) := by
  rw [add_zero]
  exact h

/-! ## A strict inequality between two sums -/

/-! ### R19. `apply ne_of_lt` · goal: `a ≠ b` → `a < b`
`ne_of_lt : a < b → a ≠ b`. -/
example (a b : ℝ) (h : a < b) : a ≠ b := by
  apply ne_of_lt
  exact h

/-! ### R20. `apply Finset.sum_lt_sum` · goal: `∑ f < ∑ g` → two goals: `f ≤ g` at every term
(`hle`) and `f < g` at one term (`hlt`) -/
example (s : Finset ℕ) (f g : ℕ → ℝ) (h1 : ∀ x ∈ s, f x ≤ g x) (h2 : ∃ x ∈ s, f x < g x) :
    ∑ x ∈ s, f x < ∑ x ∈ s, g x := by
  apply Finset.sum_lt_sum
  · exact h1
  · exact h2

/-! ### R21. `split_ifs with hc` · goal: one `if c then a else b` → two goals, one with `hc : c` and
`a`, one with `hc : ¬c` and `b`
`split_ifs with hc <;> norm_num` then closes both when each is a number fact. -/
example (c : Prop) [Decidable c] (P : ℝ → Prop) (h1 : c → P 1) (h0 : ¬c → P 0) :
    P (if c then 1 else 0) := by
  split_ifs with hc
  · exact h1 hc
  · exact h0 hc

/-! ### R22. `norm_num` · closes a number fact, applying a `fun` to its argument first -/
example (a : ℕ) : (0 : ℝ) < (fun _ => (1 : ℝ)) a := by
  norm_num

/-! ### R23. `refine ⟨x, ?_, ?_⟩` · goal: `∃ y ∈ s, Q y` → `x ∈ s`, then `Q x` -/
example (s : Finset ℕ) (Q : ℕ → Prop) (x : ℕ) (hx : x ∈ s) (hq : Q x) : ∃ y ∈ s, Q y := by
  refine ⟨x, ?_, ?_⟩
  · exact hx
  · exact hq

/-! ### R24. `Nat.mod_add_div n k` · `n % k + k * (n / k) = n` · offset + width * block -/
example (n k : ℕ) (G : Prop) (hg : n % k + k * (n / k) = n → G) : G := by
  have h1 : n % k + k * (n / k) = n := Nat.mod_add_div n k
  exact hg h1

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A window whose `if` always holds, when the bound is given (R2, R3, R8 + R7)
Every `c < k` is below `n`, since `k ≤ n`. -/
example (k n : ℕ) (f : ℕ → ℝ) (h : k ≤ n) :
    ∑ c ∈ Finset.range k, (if c < n then f c else 0) = ∑ c ∈ Finset.range k, f c := by
  apply Finset.sum_congr rfl
  intro c hc
  rw [Finset.mem_range] at hc
  rw [if_pos (by omega)]

/-! ### W2. A width given as a numeral: `omega` needs no help (no product of two variables) -/
example (a b c : ℕ) (hc : c < 32) (h : a < b) : c + 32 * a < 32 * b := by
  omega

/-! ### W3. A sum whose tail is zero (R14, R17, R18; the last rewrite closes the goal) -/
example (f : ℕ → ℝ) (n r : ℕ) (h2 : ∀ x ∈ Finset.range r, f (n + x) = 0) :
    ∑ x ∈ Finset.range (n + r), f x = ∑ x ∈ Finset.range n, f x := by
  rw [Finset.sum_range_add]
  rw [Finset.sum_eq_zero h2]
  rw [add_zero]

/-! ### W4. From `n < m` to `m = n + 1 + r` (R13)
`n < m` is `n + 1 ≤ m` by definition; restate it with `have` so that `m` becomes `n + 1 + r`. -/
example (n m : ℕ) (h : n < m) (P : ℕ → Prop) (hp : ∀ r, P (n + 1 + r)) : P m := by
  have hq : n + 1 ≤ m := h
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hq
  exact hp r

end M345Guide
