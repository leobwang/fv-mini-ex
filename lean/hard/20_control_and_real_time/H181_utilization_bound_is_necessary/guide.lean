/- Guide for H181 (No schedule beats utilization 1).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`G` stands for "the rest of your goal": the step changes only the part shown inside `G (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (even numbers, weekdays, rent, sharing a
bill, a common multiple of two numbers).
Assumed: Lean basics.
-/
import Mathlib

namespace H181Guide

/-! # Part R · Reference entries -/

/-! ## Joining two counted intervals -/

/-! ### R1. `induction k with | zero => ?_ | succ k ih => ?_` · goal list: one goal → two goals
Case `succ` gains the induction hypothesis `ih`. The entry writes `=> ?_` so that both cases show up as
goals; in the exercise you may put the tactics right after each `=>` instead. -/
example (G : ℕ → Prop) (h0 : G 0) (hs : ∀ k, G k → G (k + 1)) (k : ℕ) : G k := by
  induction k with | zero => ?_ | succ k ih => ?_
  exact h0
  exact hs k ih

/-! ### R2. `Finset.sum_range_succ` · goal: the last term leaves the sum -/
example (f : ℕ → ℕ) (k : ℕ) (G : ℕ → Prop) (h : G (∑ x ∈ Finset.range k, f x + f k)) :
    G (∑ x ∈ Finset.range (k + 1), f x) := by
  rw [Finset.sum_range_succ]
  exact h

/-! ### R3. `unfold f` · goal: `f` applied to its arguments → its body -/
def evensIn (a b : ℕ) : ℕ := ((Finset.Ico a b).filter (fun x => x % 2 = 0)).card
example (a b : ℕ) (G : ℕ → Prop) (h : G ((Finset.Ico a b).filter (fun x => x % 2 = 0)).card) :
    G (evensIn a b) := by
  unfold evensIn
  exact h

/-! ### R4. `rw [← Finset.card_union_of_disjoint]` · goal: two sizes added → the size of the union
A second goal asks that the two sets share no element. -/
example (s t : Finset ℕ) (G : ℕ → Prop) (h : G (s ∪ t).card) (hd : Disjoint s t) :
    G (s.card + t.card) := by
  rw [← Finset.card_union_of_disjoint]
  exact h
  exact hd

/-! ### R5. `rw [← Finset.filter_union]` · goal: two filters with the same condition → one filter -/
example (s t : Finset ℕ) (q : ℕ → Prop) [DecidablePred q] (G : Finset ℕ → Prop)
    (h : G ((s ∪ t).filter q)) : G (s.filter q ∪ t.filter q) := by
  rw [← Finset.filter_union]
  exact h

/-! ### R6. `Finset.Ico_union_Ico_eq_Ico` · `a ≤ b → b ≤ c → Ico a b ∪ Ico b c = Ico a c` · goal -/
example (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) (G : Finset ℕ → Prop) (h : G (Finset.Ico a c)) :
    G (Finset.Ico a b ∪ Finset.Ico b c) := by
  rw [Finset.Ico_union_Ico_eq_Ico hab hbc]
  exact h

/-! ### R7. `Nat.mul_le_mul_right c h` · `x ≤ y → x * c ≤ y * c` · context gains the inequality -/
example (x y c : ℕ) (hxy : x ≤ y) (G : Prop) (g : x * c ≤ y * c → G) : G := by
  have h := Nat.mul_le_mul_right c hxy
  exact g h

/-! ### R8. `apply Finset.disjoint_filter_filter` · goal: the filters go away -/
example (s t : Finset ℕ) (q r : ℕ → Prop) [DecidablePred q] [DecidablePred r] (h : Disjoint s t) :
    Disjoint (s.filter q) (t.filter r) := by
  apply Finset.disjoint_filter_filter
  exact h

/-! ### R9. `Finset.Ico_disjoint_Ico_consecutive a b c` · closes `Disjoint [a, b) [b, c)` -/
example (a b c : ℕ) : Disjoint (Finset.Ico a b) (Finset.Ico b c) := by
  exact Finset.Ico_disjoint_Ico_consecutive a b c

/-! ## One disjoint piece per index -/

/-! ### R10. `rw [← Finset.card_biUnion]` · goal: a sum of sizes → the size of one union
`Finset.univ.biUnion f` is the union of the sets `f i` over all `i`. A second goal asks that different
indices give disjoint sets. `Function.onFun Disjoint f i j` is how Lean prints `Disjoint (f i) (f j)`;
`rw [Function.onFun]` opens it. -/
example {n : ℕ} (f : Fin n → Finset ℕ) (G : ℕ → Prop) (h : G (Finset.univ.biUnion f).card)
    (hd : ∀ i j, i ≠ j → Disjoint (f i) (f j)) : G (∑ i, (f i).card) := by
  rw [← Finset.card_biUnion]
  exact h
  intro i _ j _ hij
  rw [Function.onFun]
  exact hd i j hij

/-! ### R11. `Finset.biUnion_subset` · goal: a union is in `t` → each piece is in `t` -/
example {n : ℕ} (f : Fin n → Finset ℕ) (t : Finset ℕ) (h : ∀ i, f i ⊆ t) :
    Finset.univ.biUnion f ⊆ t := by
  rw [Finset.biUnion_subset]
  intro i _
  exact h i

/-! ### R12. `Finset.filter_subset q s` · closes `s.filter q ⊆ s` -/
example (s : Finset ℕ) (q : ℕ → Prop) [DecidablePred q] : s.filter q ⊆ s := by
  exact Finset.filter_subset q s

/-! ### R13. `Finset.card_le_card` · `s ⊆ t → s.card ≤ t.card` · context gains the inequality -/
example (s t : Finset ℕ) (hst : s ⊆ t) (G : Prop) (g : s.card ≤ t.card → G) : G := by
  have h := Finset.card_le_card hst
  exact g h

/-! ### R14. `Nat.card_Ico`, `Nat.sub_zero` · the size of `[0, b)` → `b` -/
example (b : ℕ) (G : ℕ → Prop) (h : G b) : G (Finset.Ico 0 b).card := by
  rw [Nat.card_Ico]
  rw [Nat.sub_zero]
  exact h

/-! ### R15. `Finset.disjoint_filter` · goal: two filters of one set are disjoint → no element passes both
`intro x _ hq hr` then gives an element that passes both, and the goal is `False`. -/
example (s : Finset ℕ) (q r : ℕ → Prop) [DecidablePred q] [DecidablePred r]
    (h : ∀ x, q x → r x → False) : Disjoint (s.filter q) (s.filter r) := by
  rw [Finset.disjoint_filter]
  intro x _ hq hr
  exact h x hq hr

/-! ### R16. `Option.some.inj` · `some a = some b → a = b` · context gains the equation -/
example {α : Type} (a b : α) (hab : some a = some b) (G : Prop) (g : a = b → G) : G := by
  have h := Option.some.inj hab
  exact g h

/-! ## Chains and sums in ℕ -/

/-! ### R17. `calc` · closes a goal by a chain; `_` repeats the previous right side -/
example (x y z : ℕ) (h1 : x = y) (h2 : y ≤ z) : x ≤ z := by
  calc x = y := h1
    _ ≤ z := h2

/-! ### R18. `Finset.sum_const`, `Finset.card_range`, `smul_eq_mul` · goal: sum of a constant → product -/
example (k c : ℕ) (G : ℕ → Prop) (h : G (k * c)) : G (∑ _x ∈ Finset.range k, c) := by
  rw [Finset.sum_const]
  rw [Finset.card_range]
  rw [smul_eq_mul]
  exact h

/-! ### R19. `Finset.sum_le_sum` · goal: compare two sums → compare them term by term -/
example (s : Finset ℕ) (f g : ℕ → ℕ) (h : ∀ x, f x ≤ g x) : ∑ x ∈ s, f x ≤ ∑ x ∈ s, g x := by
  apply Finset.sum_le_sum
  intro x hx
  exact h x

/-! ### R20. `Nat.div_mul_cancel` · `d ∣ m → m / d * d = m` · goal -/
example (d m : ℕ) (hd : d ∣ m) (G : ℕ → Prop) (h : G m) : G (m / d * d) := by
  rw [Nat.div_mul_cancel hd]
  exact h

/-! ## From ℕ to ℚ -/

/-! ### R21. `Nat.cast_mul`, `Nat.cast_sum` · goal: the cast moves inside a product or a sum -/
example (x y : ℕ) (G : ℚ → Prop) (h : G (x * y)) : G ((x * y : ℕ) : ℚ) := by
  rw [Nat.cast_mul]
  exact h
example {n : ℕ} (f : Fin n → ℕ) (G : ℚ → Prop) (h : G (∑ i, (f i : ℚ))) :
    G ((∑ i, f i : ℕ) : ℚ) := by
  rw [Nat.cast_sum]
  exact h

/-! ### R22. `Nat.cast_div` · `d ∣ m → (d : ℚ) ≠ 0 → ↑(m / d) = ↑m / ↑d` · goal
`Nat.cast_ne_zero.2` turns `d ≠ 0` into `(d : ℚ) ≠ 0`, and `hd.ne'` is `d ≠ 0` for `hd : 0 < d`. -/
example (d m : ℕ) (hd : 0 < d) (hdvd : d ∣ m) (G : ℚ → Prop) (h : G ((m : ℚ) / d)) :
    G ((m / d : ℕ) : ℚ) := by
  rw [Nat.cast_div hdvd (Nat.cast_ne_zero.2 hd.ne')]
  exact h

/-! ### R23. `obtain ⟨x, hx, hy⟩ : ∃ x, … := proof` · context gains `x` and its properties -/
example (q r : ℕ → Prop) (a : ℕ) (ha : q a) (hb : r a) (G : Prop) (g : ∀ x, q x → r x → G) : G := by
  obtain ⟨x, hx, hy⟩ : ∃ x, q x ∧ r x := ⟨a, ha, hb⟩
  exact g x hx hy

/-! ### R24. `Nat.cast_le.2`, `Nat.cast_pos.2` · an inequality in ℕ → the same in ℚ · context -/
example (x y : ℕ) (hxy : x ≤ y) (hy : 0 < y) (G : Prop) (g : (x : ℚ) ≤ y → (0 : ℚ) < y → G) : G := by
  have h1 : (x : ℚ) ≤ y := Nat.cast_le.2 hxy
  have h2 : (0 : ℚ) < y := Nat.cast_pos.2 hy
  exact g h1 h2

/-! ### R25. `rw [Finset.sum_congr rfl fun i _ => h i]` · goal: rewrite every term of a sum
`h i` may use the summation variable `i`. Plain `rw [h]` cannot do this. -/
example {n : ℕ} (f g : Fin n → ℚ) (c : ℚ) (h : ∀ i, f i = c * g i) (G : ℚ → Prop)
    (hg : G (∑ i, c * g i)) : G (∑ i, f i) := by
  rw [Finset.sum_congr rfl fun i _ => h i]
  exact hg

/-! ### R26. `rw [← Finset.mul_sum]` · goal: a common left factor leaves the sum -/
example {n : ℕ} (c : ℚ) (f : Fin n → ℚ) (G : ℚ → Prop) (h : G (c * ∑ i, f i)) :
    G (∑ i, c * f i) := by
  rw [← Finset.mul_sum]
  exact h

/-! ### R27. `refine le_of_mul_le_mul_left ?_ hc` · goal: both sides get the factor `c`, where `0 < c` -/
example (x y c : ℚ) (hc : 0 < c) (h : c * x ≤ c * y) : x ≤ y := by
  refine le_of_mul_le_mul_left ?_ hc
  exact h

/-! ## Products over an index -/

/-! ### R28. `Finset.prod_pos` · goal: a product is positive → every factor is -/
example {n : ℕ} (f : Fin n → ℕ) (h : ∀ i, 0 < f i) : 0 < ∏ i, f i := by
  apply Finset.prod_pos
  intro i _
  exact h i

/-! ### R29. `Finset.dvd_prod_of_mem f hi` · `i ∈ s → f i ∣ ∏ j ∈ s, f j` · closes
`Finset.mem_univ i` proves `i ∈ Finset.univ`. -/
example {n : ℕ} (f : Fin n → ℕ) (i : Fin n) : f i ∣ ∏ j, f j := by
  exact Finset.dvd_prod_of_mem f (Finset.mem_univ i)

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. Counts over `[0, a)` and `[a, a + b)` add up: R3, R4, R5, R6, R8, R9 -/
example (a b : ℕ) : evensIn 0 a + evensIn a (a + b) = evensIn 0 (a + b) := by
  unfold evensIn
  rw [← Finset.card_union_of_disjoint]
  · rw [← Finset.filter_union]
    rw [Finset.Ico_union_Ico_eq_Ico (Nat.zero_le a) (Nat.le_add_right a b)]
  · apply Finset.disjoint_filter_filter
    exact Finset.Ico_disjoint_Ico_consecutive 0 a (a + b)

/-! ### W2. Every day `d` has one weekday `d % 7`, so the seven counts add up to at most `m`: R10–R15 -/
example (m : ℕ) :
    ∑ w : Fin 7, ((Finset.Ico 0 m).filter (fun d => d % 7 = w.val)).card ≤ m := by
  rw [← Finset.card_biUnion]
  · have hsub : (Finset.univ.biUnion fun w : Fin 7 =>
        (Finset.Ico 0 m).filter (fun d => d % 7 = w.val)) ⊆ Finset.Ico 0 m := by
      rw [Finset.biUnion_subset]
      intro w _
      exact Finset.filter_subset _ _
    have hle := Finset.card_le_card hsub
    rw [Nat.card_Ico, Nat.sub_zero] at hle
    exact hle
  · intro v _ w _ hvw
    rw [Function.onFun, Finset.disjoint_filter]
    intro d _ hv hw
    rw [hv] at hw
    exact hvw (Fin.ext hw)

/-! The second goal of W2 on its own, so that each step shows in the infoview: R15, `rw … at`, `Fin.ext`
(two elements of `Fin 7` with the same value are equal). -/
example (m : ℕ) (v w : Fin 7) (hvw : v ≠ w) :
    Disjoint ((Finset.Ico 0 m).filter (fun d => d % 7 = v.val))
      ((Finset.Ico 0 m).filter (fun d => d % 7 = w.val)) := by
  rw [Finset.disjoint_filter]
  intro d _ hv hw
  rw [hv] at hw
  exact hvw (Fin.ext hw)

/-! ### W3. Rent: at least `c` coins come in every month, so `k` months bring at least `k * c`: R17, R18, R19 -/
example (rent : ℕ → ℕ) (c k : ℕ) (h : ∀ m, c ≤ rent m) : k * c ≤ ∑ m ∈ Finset.range k, rent m := by
  calc k * c = ∑ _m ∈ Finset.range k, c := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    _ ≤ ∑ m ∈ Finset.range k, rent m := Finset.sum_le_sum fun m _ => h m

/-! ### W4. Everybody pays `k` equal parts of a bill; divide by `k` in ℚ: R24, R21, R25, R26, R27 -/
example {n : ℕ} (pay : Fin n → ℕ) (k b : ℕ) (hk : 0 < k) (h : ∑ i, k * pay i ≤ k * b) :
    ∑ i, (pay i : ℚ) ≤ b := by
  have hq : ((∑ i, k * pay i : ℕ) : ℚ) ≤ (k * b : ℕ) := Nat.cast_le.2 h
  rw [Nat.cast_sum, Nat.cast_mul] at hq
  rw [Finset.sum_congr rfl fun i _ => Nat.cast_mul k (pay i)] at hq
  rw [← Finset.mul_sum] at hq
  refine le_of_mul_le_mul_left ?_ (Nat.cast_pos.2 hk : (0 : ℚ) < k)
  exact hq

/-! ### W5. State that a number exists, prove it, and use it at once: R23
Here: a positive number that both `a` and `b` divide. -/
example (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (G : Prop) (g : ∀ m, 0 < m → a ∣ m → b ∣ m → G) : G := by
  obtain ⟨m, hm, h1, h2⟩ : ∃ m, 0 < m ∧ a ∣ m ∧ b ∣ m :=
    ⟨a * b, Nat.mul_pos ha hb, Nat.dvd_mul_right a b, Nat.dvd_mul_left b a⟩
  exact g m hm h1 h2

end H181Guide
