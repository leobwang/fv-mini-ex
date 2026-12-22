/- Guide for M311 (Periodic tasks with U ≤ 1 pass the processor-demand test).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`G` stands for "the rest of your goal": the step changes only the part shown inside `G (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (opening hours of a shop, budgets).
Assumed: Lean basics.
-/
import Mathlib

namespace M311Guide

/-! # Part R · Reference entries -/

/-! ## Naming the counted set -/

/-! ### R1. `unfold f` · goal: `f` applied to its arguments → its body -/
def evensBelow (m : ℕ) : ℕ := ((Finset.range m).filter (fun k => k % 2 = 0)).card
example (m : ℕ) (G : ℕ → Prop) (h : G ((Finset.range m).filter (fun k => k % 2 = 0)).card) :
    G (evensBelow m) := by
  unfold evensBelow
  exact h

/-! ### R2. `set S := e with hS` · context gains `S` and `hS : S = e`; goal: `e` → `S` -/
example (m : ℕ) (G : Finset ℕ → Prop) (h : ∀ S, G S) : G ((Finset.range m).filter (fun k => 3 ≤ k)) := by
  set S := (Finset.range m).filter (fun k => 3 ≤ k) with hS
  exact h S

/-! ## Intervals that share no element -/

/-! ### R3. `intro x hx y hy hxy` on `PairwiseDisjoint` · context gains two different indices
`Function.onFun Disjoint f x y` is how Lean prints `Disjoint (f x) (f y)`; `rw [Function.onFun]` opens it. -/
example (S : Finset ℕ) (f : ℕ → Finset ℕ) (h : ∀ x y, x ≠ y → Disjoint (f x) (f y)) :
    (S : Set ℕ).PairwiseDisjoint f := by
  intro x hx y hy hxy
  rw [Function.onFun]
  exact h x y hxy

/-! ### R4. `Finset.disjoint_left` · goal: disjoint → no element of `s` is in `t`
`intro z hs ht` then gives an element of both sets, and the goal is `False`. -/
example (s t : Finset ℕ) (h : ∀ z, z ∈ s → z ∈ t → False) : Disjoint s t := by
  rw [Finset.disjoint_left]
  intro z hs ht
  exact h z hs ht

/-! ### R5. `Finset.mem_Ico` · membership in `[x, y)` → two inequalities (here in a hypothesis) -/
example (x y z : ℕ) (G : Prop) (h : x ≤ z ∧ z < y → G) (hz : z ∈ Finset.Ico x y) : G := by
  rw [Finset.mem_Ico] at hz
  exact h hz

/-! ### R6. `lt_of_mul_lt_mul_right` · `x * c < y * c → 0 ≤ c → x < y`
With `apply`, the goal `x < y` becomes the inequality of products, plus the side goal `0 ≤ c`. The goal does not
mention the factor, so `(a := c)` names it; without it the new goals contain an unknown `?a`. -/
example (x y c : ℕ) (h : x * c < y * c) : x < y := by
  apply lt_of_mul_lt_mul_right (a := c)
  exact h
  exact Nat.zero_le c

/-! ### R7. `omega` · closes linear facts about `ℕ` and `ℤ`, using the context (`≠` included) -/
example (x y : ℕ) (hxy : x ≠ y) (h1 : x < y + 1) (h2 : y < x + 1) : False := by
  omega

/-! ## Counting a union -/

/-! ### R8. `Finset.card_biUnion` · goal: size of a disjoint union → sum of the sizes
`S.biUnion f` is the union of the sets `f x` for `x ∈ S`. -/
example (S : Finset ℕ) (f : ℕ → Finset ℕ) (hd : (S : Set ℕ).PairwiseDisjoint f) (G : ℕ → Prop)
    (h : G (∑ x ∈ S, (f x).card)) : G (S.biUnion f).card := by
  rw [Finset.card_biUnion hd]
  exact h

/-! ### R9. `Nat.card_Ico` · goal: the size of `[x, y)` → `y - x`
Under a `∑`, use `simp only [Nat.card_Ico]`: `rw` cannot rewrite a term that uses the summation variable. -/
example (S : Finset ℕ) (l r : ℕ → ℕ) (G : ℕ → Prop) (h : G (∑ x ∈ S, (r x - l x))) :
    G (∑ x ∈ S, (Finset.Ico (l x) (r x)).card) := by
  simp only [Nat.card_Ico]
  exact h

/-! ### R10. `Nat.add_mul`, `Nat.one_mul`, `Nat.add_sub_cancel_left` · goal: `(x + 1) * c - x * c` → `c` -/
example (x c : ℕ) (G : ℕ → Prop) (h : G c) : G ((x + 1) * c - x * c) := by
  rw [Nat.add_mul]
  rw [Nat.one_mul]
  rw [Nat.add_sub_cancel_left]
  exact h

/-! ### R11. `Finset.sum_const`, `smul_eq_mul` · goal: sum of a constant → number of terms times it -/
example (S : Finset ℕ) (c : ℕ) (G : ℕ → Prop) (h : G (S.card * c)) : G (∑ _x ∈ S, c) := by
  rw [Finset.sum_const]
  rw [smul_eq_mul]
  exact h

/-! ## Comparing sets -/

/-! ### R12. `Finset.biUnion_subset` · goal: a union is in `t` → each piece is in `t` -/
example (S t : Finset ℕ) (f : ℕ → Finset ℕ) (h : ∀ x ∈ S, f x ⊆ t) : S.biUnion f ⊆ t := by
  rw [Finset.biUnion_subset]
  exact h

/-! ### R13. `Finset.mem_filter` · membership in a filtered set → membership and the condition -/
example (m x : ℕ) (q : ℕ → Prop) [DecidablePred q] (G : Prop) (h : x ∈ Finset.range m ∧ q x → G)
    (hx : x ∈ (Finset.range m).filter q) : G := by
  rw [Finset.mem_filter] at hx
  exact h hx

/-! ### R14. `Finset.Ico_subset_Ico` · goal: `[x, y) ⊆ [x', y')` → `x' ≤ x` and `y ≤ y'` -/
example (x y x' y' : ℕ) (hl : x' ≤ x) (hr : y ≤ y') : Finset.Ico x y ⊆ Finset.Ico x' y' := by
  apply Finset.Ico_subset_Ico
  exact hl
  exact hr

/-! ### R15. `Finset.card_le_card` · `s ⊆ t → s.card ≤ t.card` · context gains the inequality -/
example (s t : Finset ℕ) (hst : s ⊆ t) (G : Prop) (g : s.card ≤ t.card → G) : G := by
  have h := Finset.card_le_card hst
  exact g h

/-! ## From ℕ to ℚ and back -/

/-! ### R16. `exact_mod_cast h` · closes a goal that is `h` up to casts, in both directions -/
example (x y z : ℕ) (h : x * y ≤ z) : (x * y : ℚ) ≤ z := by
  exact_mod_cast h
example {n : ℕ} (f : Fin n → ℕ) (z : ℕ) (h : (∑ i, (f i : ℚ)) ≤ z) : ∑ i, f i ≤ z := by
  exact_mod_cast h

/-! ### R17. `div_mul_eq_mul_div` · goal: `x / y * z` → `x * z / y` -/
example (x y z : ℚ) (G : ℚ → Prop) (h : G (x * z / y)) : G (x / y * z) := by
  rw [div_mul_eq_mul_div]
  exact h

/-! ### R18. `le_div_iff₀` · `0 < y → (x ≤ z / y ↔ x * y ≤ z)` · goal: the division is gone -/
example (x y z : ℚ) (hy : 0 < y) (h : x * y ≤ z) : x ≤ z / y := by
  rw [le_div_iff₀ hy]
  exact h

/-! ### R19. `mul_le_mul_of_nonneg_left`, `…_right` · multiply an inequality by a number `0 ≤ c`
`Nat.cast_nonneg k` proves `0 ≤ (k : ℚ)`. `linarith` matches products up to their order. -/
example (x y : ℚ) (k : ℕ) (h : x ≤ y) (G : Prop) (g : k * x ≤ k * y → x * k ≤ y * k → G) : G := by
  have h1 := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℚ) k)
  have h2 := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℚ) k)
  exact g h1 h2

/-! ## Chains and sums -/

/-! ### R20. `calc` · closes a goal by a chain; `_` repeats the previous right side -/
example (x y z : ℚ) (h1 : x ≤ y) (h2 : y = z) : x ≤ z := by
  calc x ≤ y := h1
    _ = z := h2

/-! ### R21. `Finset.sum_le_sum` · goal: compare two sums → compare them term by term -/
example {n : ℕ} (f g : Fin n → ℚ) (h : ∀ i, f i ≤ g i) : ∑ i, f i ≤ ∑ i, g i := by
  apply Finset.sum_le_sum
  intro i hi
  exact h i

/-! ### R22. `Finset.sum_mul` · goal: `(∑ i, f i) * c` → `∑ i, f i * c` -/
example {n : ℕ} (f : Fin n → ℚ) (c : ℚ) (G : ℚ → Prop) (h : G (∑ i, f i * c)) :
    G ((∑ i, f i) * c) := by
  rw [Finset.sum_mul]
  exact h

/-! # Part W · Worked combinations (not the exercise's objects)
A shop is open on day `d` during the hours `[24 * d + 9, 24 * d + 17)`. -/

/-! ### W1. Pieces that share no element: R3, R4, R5, R7
The factor 24 is a numeral here, so `omega` needs no help. With a variable factor, use R6 first. -/
example (S : Finset ℕ) :
    (S : Set ℕ).PairwiseDisjoint (fun d => Finset.Ico (24 * d + 9) (24 * d + 17)) := by
  intro d _ e _ hde
  rw [Function.onFun, Finset.disjoint_left]
  intro z hd he
  rw [Finset.mem_Ico] at hd he
  omega

/-! R6 on two chained inequalities: `hx.trans_lt hy` is `x * c < y * c`. -/
example (x y c z : ℕ) (hx : x * c ≤ z) (hy : z < y * c) : x < y :=
  lt_of_mul_lt_mul_right (hx.trans_lt hy) (Nat.zero_le _)

/-! ### W2. The size of the union: R8, R9, R11 -/
example (S : Finset ℕ)
    (hd : (S : Set ℕ).PairwiseDisjoint (fun d => Finset.Ico (24 * d + 9) (24 * d + 17))) :
    (S.biUnion (fun d => Finset.Ico (24 * d + 9) (24 * d + 17))).card = S.card * 8 := by
  rw [Finset.card_biUnion hd]
  simp only [Nat.card_Ico]
  simp only [Nat.add_sub_add_left]
  rw [Finset.sum_const, smul_eq_mul]

/-! ### W3. The union lies in one interval: R12, R13, R14 -/
example (S : Finset ℕ) (hS : S = (Finset.range 7).filter (fun d => 2 ≤ d)) :
    S.biUnion (fun d => Finset.Ico (24 * d + 9) (24 * d + 17)) ⊆ Finset.Ico 48 168 := by
  rw [Finset.biUnion_subset]
  intro d hd
  rw [hS, Finset.mem_filter, Finset.mem_range] at hd
  apply Finset.Ico_subset_Ico
  · omega
  · omega

/-! ### W4. A bound in ℕ used in ℚ, with a division: R16, R18, R19
`k` boxes of `w` kilograms weigh at most `m`. Each box costs `c`. -/
example (k w m c : ℕ) (hw : 0 < w) (h : k * w ≤ m) : (c * k : ℚ) ≤ c * m / w := by
  have hw' : (0 : ℚ) < w := by exact_mod_cast hw
  have h' : (k * w : ℚ) ≤ m := by exact_mod_cast h
  rw [le_div_iff₀ hw']
  linarith [mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg (α := ℚ) c)]

/-! ### W5. Shares of a budget, added up in a `calc`: R20, R21, R22, R19 -/
example {n : ℕ} (spent share : Fin n → ℚ) (m : ℚ) (hm : 0 ≤ m) (h : ∀ i, spent i ≤ share i * m)
    (hs : ∑ i, share i ≤ 1 / 2) : ∑ i, spent i ≤ 1 / 2 * m := by
  calc ∑ i, spent i ≤ ∑ i, share i * m := Finset.sum_le_sum (fun i _ => h i)
    _ = (∑ i, share i) * m := by rw [Finset.sum_mul]
    _ ≤ 1 / 2 * m := mul_le_mul_of_nonneg_right hs hm

/-! ### W6. Where the cast sits: `((y - x : ℕ) : ℚ)` is not `(y : ℚ) - x`
In `ℕ`, `3 - 5 = 0`; in `ℚ`, `3 - 5 = -2`. -/
example : ((3 - 5 : ℕ) : ℚ) = 0 ∧ (3 : ℚ) - 5 = -2 := by
  constructor
  · norm_num
  · norm_num

end M311Guide
