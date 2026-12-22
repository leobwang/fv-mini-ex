/- Guide for M236 (Lindley's recursion and Reich's backlog formula).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Some entries use a toy: the best score `best x n` that a player has reached in the games `0, …, n`.
Part W: worked combinations on that toy and on a plain sum (NOT the exercise's queue).
Assumed: Lean basics.
-/
import Mathlib

open Finset

namespace M236Guide

/-- Toy: `x i` is the score of game `i`, and `best x n` is the highest score of the games `0, …, n`. -/
def best (x : ℕ → ℤ) : ℕ → ℤ
  | 0 => x 0
  | n + 1 => max (best x n) (x (n + 1))

/-- Given for the toy: the score of game `n` is at most the best score up to `n`. -/
theorem le_best_self (x : ℕ → ℤ) (n : ℕ) : x n ≤ best x n := by
  cases n with
  | zero => exact le_rfl
  | succ n =>
    rw [best]
    exact le_max_right _ _

/-! # Part R · Reference entries -/

/-! ## A recursive function that ends in a `max` -/

/-! ### R1. `rw [f]` for a recursive `f` · goal: `f (n + 1)` → the right side of its second equation -/
example (x : ℕ → ℤ) (n : ℕ) (P : ℤ → Prop) (h : P (max (best x n) (x (n + 1)))) :
    P (best x (n + 1)) := by
  rw [best]
  exact h

/-! ## Windows: sums over `Ico s n` -/

/-! ### R2. `induction n, hsn using Nat.le_induction with | base => … | succ n hsn ih => …`
goal with `hsn : s ≤ n` → two goals: `n = s`, and the step from `n` to `n + 1`, where `s ≤ n` still holds
After each `=>` you can write the tactics for that case. The guide writes `?_` there instead: "prove
this case next". -/
example (Q : ℕ → Prop) (s n : ℕ) (hsn : s ≤ n) (h0 : Q s) (h1 : ∀ k, s ≤ k → Q k → Q (k + 1)) :
    Q n := by
  induction n, hsn using Nat.le_induction with
  | base => ?_
  | succ n hsn ih => ?_
  · exact h0
  · exact h1 n hsn ih

/-! ### R3. `Finset.Ico_self`, `Finset.sum_empty` · goal: a sum over the empty window `Ico s s` → `0` -/
example (f : ℕ → ℤ) (s : ℕ) (P : ℤ → Prop) (h : P 0) : P (∑ i ∈ Ico s s, f i) := by
  rw [Finset.Ico_self]
  rw [Finset.sum_empty]
  exact h

/-! ### R4. `Finset.sum_Ico_succ_top hsn` · goal: splits the last term off a sum over `Ico s (n + 1)`
It needs `hsn : s ≤ n`. Without it the window `Ico s (n + 1)` could be empty and have no last term. -/
example (f : ℕ → ℤ) (s n : ℕ) (hsn : s ≤ n) (P : ℤ → Prop) (h : P (∑ i ∈ Ico s n, f i + f n)) :
    P (∑ i ∈ Ico s (n + 1), f i) := by
  rw [Finset.sum_Ico_succ_top hsn]
  exact h

/-! ## Inequalities -/

/-! ### R5. `apply le_max_of_le_left` · goal: `a ≤ max b c` → `a ≤ b` (`le_max_of_le_right`: `a ≤ c`) -/
example (a b c : ℤ) (h : a ≤ b) : a ≤ max b c := by
  apply le_max_of_le_left
  exact h

/-! ### R6. `linarith` · closes a linear `≤`, `<` or `=` that follows from the hypotheses
It treats a whole sum, or a value such as `best x n`, as one unknown number. A product of two unknowns
is one unknown too, once both sides are multiplied out: `p * (q - s)` and `p * q - p * s` agree. -/
example (f : ℕ → ℤ) (s n : ℕ) (y d : ℤ) (h : ∑ i ∈ Ico s n, f i ≤ y) :
    ∑ i ∈ Ico s n, f i + (d - 1) ≤ y + d - 1 := by
  linarith

example (p q s u v : ℤ) (h1 : u ≤ v + p * (q - s)) (h2 : p * (q - s) ≤ 3) : u - 3 ≤ v := by
  linarith

/-! ### R7. `omega` · closes linear facts about `ℕ` and `ℤ`, casts `(n : ℤ)` included -/
example (s n : ℕ) (h : s < n + 1) : s ≤ n := by
  omega

example (s n : ℕ) (h : s ≤ n) : (0 : ℤ) ≤ (n : ℤ) - s := by
  omega

/-! ## "Some window …": `∃ s ≤ n, …` -/

/-! ### R8. `induction n with | zero => … | succ n ih => …` · goal → two goals; `ih` is the claim for `n` -/
example (Q : ℕ → Prop) (h0 : Q 0) (h1 : ∀ k, Q k → Q (k + 1)) (n : ℕ) : Q n := by
  induction n with
  | zero => ?_
  | succ n ih => ?_
  · exact h0
  · exact h1 n ih

/-! ### R9. `refine ⟨a, ?_, ?_⟩` · goal: `∃ s ≤ n, Q s` → `a ≤ n` and `Q a`
A short proof can go in place of a `?_`: `⟨a, by omega, ?_⟩`, or `⟨n, le_rfl, ?_⟩` when `a` is `n`. -/
example (Q : ℕ → Prop) (a n : ℕ) (ha : a ≤ n) (h : Q a) : ∃ s ≤ n, Q s := by
  refine ⟨a, ?_, ?_⟩
  · exact ha
  · exact h

example (Q : ℕ → Prop) (n : ℕ) (h : Q n) : ∃ s ≤ n, Q s := by
  refine ⟨n, le_rfl, ?_⟩
  exact h

/-! ### R10. `obtain ⟨s, hs, h⟩ := h0` · context: `h0 : ∃ s ≤ n, Q s` → `s`, `hs : s ≤ n`, `h : Q s` -/
example (Q : ℕ → Prop) (n : ℕ) (G : Prop) (g : ∀ k, k ≤ n → Q k → G) (h0 : ∃ s ≤ n, Q s) : G := by
  obtain ⟨s, hs, h⟩ := h0
  exact g s hs h

/-! ### R11. `rcases le_total a b with h | h` · goal → two goals, with `h : a ≤ b` and with `h : b ≤ a` -/
example (a b : ℤ) (G : Prop) (g1 : a ≤ b → G) (g2 : b ≤ a → G) : G := by
  rcases le_total a b with h | h
  · exact g1 h
  · exact g2 h

/-! ### R12. `max_eq_left h`, `max_eq_right h` · goal: `max a b` → the larger one
`max_eq_left` needs `h : b ≤ a`; `max_eq_right` needs `h : a ≤ b`. -/
example (a b : ℤ) (hba : b ≤ a) (P : ℤ → Prop) (h : P a) : P (max a b) := by
  rw [max_eq_left hba]
  exact h

example (a b : ℤ) (hab : a ≤ b) (P : ℤ → Prop) (h : P b) : P (max a b) := by
  rw [max_eq_right hab]
  exact h

/-! ## The maximum over a finite set: `Finset.sup'` -/

/-! ### R13. `apply le_antisymm` · goal: `a = b` → `a ≤ b` and `b ≤ a` -/
example (a b : ℤ) (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  apply le_antisymm
  · exact h1
  · exact h2

/-! ### R14. `Finset.mem_range` · goal or context: `s ∈ range n` → `s < n` -/
example (s n : ℕ) (h : s < n) : s ∈ range n := by
  rw [Finset.mem_range]
  exact h

example (s n : ℕ) (G : Prop) (g : s < n → G) (hs : s ∈ range n) : G := by
  rw [Finset.mem_range] at hs
  exact g hs

/-! ### R15. `exact Finset.le_sup' f hk` · closes `f k ≤ S.sup' hS f`, from `hk : k ∈ S`
When the function is a `fun`, write it out in place of `f`; the goal then shows its value at `k`. -/
example (S : Finset ℕ) (hS : S.Nonempty) (f : ℕ → ℤ) (k : ℕ) (hk : k ∈ S) : f k ≤ S.sup' hS f := by
  exact Finset.le_sup' f hk

example (S : Finset ℕ) (hS : S.Nonempty) (f : ℕ → ℤ) (k : ℕ) (hk : k ∈ S) :
    f k + 1 ≤ S.sup' hS (fun s => f s + 1) := by
  exact Finset.le_sup' (fun s => f s + 1) hk

/-! ### R16. `apply Finset.sup'_le` · goal: `S.sup' hS f ≤ y` → `∀ b ∈ S, f b ≤ y`; then `intro s hs` -/
example (S : Finset ℕ) (hS : S.Nonempty) (f : ℕ → ℤ) (y : ℤ) (h : ∀ s ∈ S, f s ≤ y) :
    S.sup' hS f ≤ y := by
  apply Finset.sup'_le
  intro s hs
  exact h s hs

/-! ## A sum with a constant in every term -/

/-! ### R17. `Finset.sum_sub_distrib` · goal: a sum of differences → a difference of sums -/
example (S : Finset ℕ) (f g : ℕ → ℤ) (P : ℤ → Prop) (h : P (∑ i ∈ S, f i - ∑ i ∈ S, g i)) :
    P (∑ i ∈ S, (f i - g i)) := by
  rw [Finset.sum_sub_distrib]
  exact h

/-! ### R18. `Finset.sum_const`, `Nat.card_Ico`, `nsmul_eq_mul` · goal: a sum of `n - s` copies of `d` → a product
`#S` is the number of elements of `S`, and `k • d` is `d + … + d` with `k` terms. -/
example (s n : ℕ) (d : ℤ) (P : ℤ → Prop) (h : P (↑(n - s) * d)) : P (∑ _i ∈ Ico s n, d) := by
  rw [Finset.sum_const]
  rw [Nat.card_Ico]
  rw [nsmul_eq_mul]
  exact h

/-! ### R19. `Nat.cast_sub hsn` · goal: `↑(n - s)` → `↑n - ↑s`, given `hsn : s ≤ n`
Subtraction in `ℕ` stops at 0, so without `s ≤ n` the two sides can differ. -/
example (s n : ℕ) (hsn : s ≤ n) (P : ℤ → Prop) (h : P (↑n - ↑s)) : P ↑(n - s) := by
  rw [Nat.cast_sub hsn]
  exact h

/-! ### R20. `have h := mul_le_mul_of_nonneg_right hpq hl` · context gains `p * l ≤ q * l`
It needs `hpq : p ≤ q` and `hl : 0 ≤ l`. -/
example (p q l : ℤ) (G : Prop) (g : p * l ≤ q * l → G) (hpq : p ≤ q) (hl : 0 ≤ l) : G := by
  have h := mul_le_mul_of_nonneg_right hpq hl
  exact g h

/-! # Part W · Worked combinations (scores and a plain sum, not the exercise's queue) -/

/-! ### W1. No game beats the best score. Induction from `s` upwards: R2, R1, R5 -/
example (x : ℕ → ℤ) (s n : ℕ) (hsn : s ≤ n) : x s ≤ best x n := by
  induction n, hsn using Nat.le_induction with
  | base => ?_
  | succ n hsn ih => ?_
  · exact le_best_self x s
  rw [best]
  apply le_max_of_le_left
  exact ih

/-! ### W2. Some game has the best score: R8, R9, R10, R11, R1, R12 -/
example (x : ℕ → ℤ) (n : ℕ) : ∃ s ≤ n, best x n = x s := by
  induction n with
  | zero => ?_
  | succ n ih => ?_
  · refine ⟨0, le_rfl, ?_⟩
    rfl
  obtain ⟨s, hs, h⟩ := ih
  rcases le_total (x (n + 1)) (best x n) with h0 | h0
  · refine ⟨s, by omega, ?_⟩
    rw [best, max_eq_left h0]
    exact h
  refine ⟨n + 1, le_rfl, ?_⟩
  rw [best, max_eq_right h0]

/-! ### W3. An upper bound that is attained is the maximum: R13, R10, R14, R7, R15, R16 -/
example (x : ℕ → ℤ) (n : ℕ) (y : ℤ) (h1 : ∀ s, s ≤ n → x s + 1 ≤ y) (h2 : ∃ s ≤ n, y = x s + 1) :
    y = (range (n + 1)).sup' nonempty_range_add_one (fun s => x s + 1) := by
  apply le_antisymm
  · obtain ⟨s, hs, h⟩ := h2
    rw [h]
    have hmem : s ∈ range (n + 1) := by
      rw [Finset.mem_range]
      omega
    exact Finset.le_sup' (fun s => x s + 1) hmem
  apply Finset.sup'_le
  intro s hs
  rw [Finset.mem_range] at hs
  exact h1 s (by omega)

/-! ### W4. A sum with a constant in every term: R17, R18, R19, R6 -/
example (f : ℕ → ℤ) (s n : ℕ) (hsn : s ≤ n) (h : ∑ i ∈ Ico s n, f i ≤ 7 * ((n : ℤ) - s) + 2) :
    ∑ i ∈ Ico s n, (f i - 7) ≤ 2 := by
  rw [Finset.sum_sub_distrib]
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  rw [Nat.cast_sub hsn]
  linarith

end M236Guide
