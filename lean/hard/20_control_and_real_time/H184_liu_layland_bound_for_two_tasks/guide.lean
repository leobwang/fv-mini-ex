/- Guide for H184 (The Liu-Layland bound for two tasks under rate-monotonic).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`G` stands for "the rest of your goal": the step changes only the part shown inside `G (…)`. A
hypothesis `h` or `g` in an entry is only there to finish the example; it shows what the goal or the context became.
Part W: worked combinations on objects that are NOT the exercise's (`threesBelow`, `√3`, a shared bill).
Assumed: Lean basics.
-/
import Mathlib

namespace H184Guide

/-- how many of the numbers `0, …, n - 1` are divisible by 3 -/
def threesBelow (n : ℕ) : ℕ := ((Finset.range n).filter (fun a => a % 3 = 0)).card

/-! # Part R · Reference entries -/

/-! ## Counting one more element -/

/-! ### R1. `induction n with | zero => … | succ n ih => …` · goal → one goal for `0`, one for `n + 1` with `ih`
The entry writes `=> ?_` so that both cases show up as goals; in the exercise you may put the tactics right
after each `=>` instead. -/
example (G : ℕ → Prop) (n : ℕ) (h0 : G 0) (hs : ∀ m, G m → G (m + 1)) : G n := by
  induction n with | zero => ?_ | succ n ih => ?_
  exact h0
  exact hs n ih

/-! ### R2. `Finset.range_add_one` · goal: the last number `n` is taken out of `range (n + 1)` -/
example (n : ℕ) (G : Finset ℕ → Prop) (h : G (insert n (Finset.range n))) : G (Finset.range (n + 1)) := by
  rw [Finset.range_add_one]
  exact h

/-! ### R3. `Finset.filter_insert` · goal: does the inserted element pass the filter? It becomes an `if` -/
example (s : Finset ℕ) (a : ℕ) (q : ℕ → Prop) [DecidablePred q] (G : Finset ℕ → Prop)
    (h : G (if q a then insert a (s.filter q) else s.filter q)) : G ((insert a s).filter q) := by
  rw [Finset.filter_insert]
  exact h

/-! ### R4. `split_ifs with h` · goal → one goal per case of the `if`; context gains the case `h` -/
example (b : Prop) [Decidable b] (x y : ℕ) (G : ℕ → Prop) (h1 : b → G x) (h2 : ¬b → G y) :
    G (if b then x else y) := by
  split_ifs with h
  · exact h1 h
  · exact h2 h

/-! ### R5. `Finset.card_insert_of_notMem` · `a ∉ s → (insert a s).card = s.card + 1` · goal
For an `s` built from `range a`, the condition `a ∉ s` is proved by `simp`. -/
example (s : Finset ℕ) (a : ℕ) (ha : a ∉ s) (G : ℕ → Prop) (h : G (s.card + 1)) : G (insert a s).card := by
  rw [Finset.card_insert_of_notMem ha]
  exact h
example (a : ℕ) (q : ℕ → Prop) [DecidablePred q] : a ∉ (Finset.range a).filter q := by
  simp

/-! ## Quotient and remainder -/

/-! ### R6. `Nat.mod_lt n hd`, `Nat.div_add_mod n d` · context gains the two facts that define `/` and `%`
`Nat.div_add_mod'` is the same with the product written `n / d * d`. -/
example (n d : ℕ) (hd : 0 < d) (G : Prop)
    (g : n % d < d → d * (n / d) + n % d = n → n / d * d + n % d = n → G) : G := by
  have h1 := Nat.mod_lt n hd
  have h2 := Nat.div_add_mod n d
  have h3 := Nat.div_add_mod' n d
  exact g h1 h2 h3

/-! ### R7. `by_cases h : b` · goal → the same goal twice, with `h : b` and with `h : ¬b` -/
example (b G : Prop) (h1 : b → G) (h2 : ¬b → G) : G := by
  by_cases h : b
  · exact h1 h
  · exact h2 h

/-! ### R8. `(Nat.div_mod_unique hd).2 ⟨_, _⟩` · proves what `n / d` and `n % d` are
To show quotient `u` and remainder `v`, show that they add up to `n` and that `v` is small enough. -/
example (n d u v : ℕ) (hd : 0 < d) (h : v + d * u = n ∧ v < d) : n / d = u ∧ n % d = v := by
  rw [Nat.div_mod_unique hd]
  exact h

/-! ### R9. `omega` · closes linear goals over `ℕ`, with `min`; a product of two variables is one unknown
It also understands `/` and `%` by a fixed number. -/
example (a b u v : ℕ) (h : a < b) : u * v + min b a + 1 = u * v + min b (a + 1) := by
  omega
example (n : ℕ) (h : n % 3 = 0) : n / 3 * 3 = n := by
  omega

/-! ### R10. `Finset.card_filter_add_card_filter_not`, `Finset.card_range` · goal: "yes" plus "no" is all -/
example (n : ℕ) (q : ℕ → Prop) [DecidablePred q] (G : ℕ → Prop) (h : G n) :
    G (((Finset.range n).filter q).card + ((Finset.range n).filter (fun a => ¬ q a)).card) := by
  rw [Finset.card_filter_add_card_filter_not]
  rw [Finset.card_range]
  exact h

/-! ## Inequalities over `ℝ` -/

/-! ### R11. `Real.sq_sqrt` · `0 ≤ a → √a ^ 2 = a` · context
`linarith` and `nlinarith` know nothing about `√`. This fact is all they need. -/
example (a : ℝ) (ha : 0 ≤ a) (G : Prop) (g : √a ^ 2 = a → G) : G := by
  have hs : √a ^ 2 = a := Real.sq_sqrt ha
  exact g hs

/-! ### R12. `linarith` · closes an inequality or equation that is a linear combination of the hypotheses
Without a goal to use it closes `False`. `linarith [e]` also uses the fact `e`. -/
example (u v w : ℝ) (h1 : u ≤ v) (h2 : v < w) : 2 * u < 2 * w := by
  linarith
example (u v w : ℝ) (h1 : u ≤ v) (h2 : v ≤ w) (h3 : w < u) : False := by
  linarith

/-! ### R13. `le_sub_comm` · `u ≤ v - w ↔ w ≤ v - u` · goal: the subtracted part comes to the left -/
example (u v w : ℝ) (h : w ≤ v - u) : u ≤ v - w := by
  rw [le_sub_comm]
  exact h

/-! ### R14. `div_le_iff₀ hw` · `0 < w → (u / w ≤ v ↔ u ≤ v * w)` · goal: no fraction left -/
example (u v w : ℝ) (hw : 0 < w) (h : u ≤ v * w) : u / w ≤ v := by
  rw [div_le_iff₀ hw]
  exact h

/-! ### R15. `nlinarith [e₁, e₂]` · closes an inequality with products, given the right facts `e₁, e₂`
`sq_nonneg a : 0 ≤ a ^ 2`, `mul_nonneg ha hb : 0 ≤ a * b`, `sub_nonneg.2 h : 0 ≤ v - u` for `h : u ≤ v`. -/
example (u v : ℝ) : 2 * u * v ≤ u ^ 2 + v ^ 2 := by
  nlinarith [sq_nonneg (u - v)]
example (u v w : ℝ) (h : u ≤ v) (hw : 0 ≤ w) : w * u ≤ w * v := by
  nlinarith [mul_nonneg hw (sub_nonneg.2 h)]

/-! ### R16. `rcases le_total u v with h | h` · goal → the same goal twice, with `h : u ≤ v` and `h : v ≤ u` -/
example (u v : ℝ) (G : Prop) (h1 : u ≤ v → G) (h2 : v ≤ u → G) : G := by
  rcases le_total u v with h | h
  · exact h1 h
  · exact h2 h

/-! ### R17. `min_eq_left h`, `min_eq_right h` · goal: `min u v` → the smaller one -/
example (u v : ℝ) (huv : u ≤ v) (G : ℝ → Prop) (h : G u) : G (min u v) := by
  rw [min_eq_left huv]
  exact h
example (u v : ℝ) (hvu : v ≤ u) (G : ℝ → Prop) (h : G v) : G (min u v) := by
  rw [min_eq_right hvu]
  exact h

/-! ## Fractions -/

/-! ### R18. `field_simp`, then `ring` · goal: an equation of fractions → an equation without them → closed
`field_simp` must know that the denominators are not 0; `hw : 0 < w` in the context is enough.
For a sum such as `k + x`, `1 ≤ k` and `0 ≤ x` are enough. -/
example (u v w : ℝ) (hw : 0 < w) : u + (v - w * u) / w = v / w := by
  field_simp
  ring

/-! ### R19. `div_le_div₀ hc hac hd hdb` · bigger top, smaller bottom, bigger fraction · goal → four goals -/
example (a b c d : ℝ) (hc : 0 ≤ c) (hac : a ≤ c) (hd : 0 < d) (hdb : d ≤ b) : a / b ≤ c / d := by
  apply div_le_div₀
  · exact hc
  · exact hac
  · exact hd
  · exact hdb

/-! ### R20. `div_nonneg hu hw.le`, `(div_le_one hw).2 h` · context: a part `u` of `w` is a number in `[0, 1]`
`hw.le` turns `0 < w` into `0 ≤ w`. -/
example (u w : ℝ) (hw : 0 < w) (hu : 0 ≤ u) (huw : u ≤ w) (G : Prop) (g : 0 ≤ u / w → u / w ≤ 1 → G) : G := by
  have h1 : 0 ≤ u / w := div_nonneg hu hw.le
  have h2 : u / w ≤ 1 := (div_le_one hw).2 huw
  exact g h1 h2

/-! ### R21. `have h := f (v := e) hu` · context: use a theorem and choose an implicit argument by name -/
example (q : ℝ → ℝ → Prop) (f : ∀ {u v : ℝ}, 0 ≤ u → q u v) (a b : ℝ) (ha : 0 ≤ a) (G : Prop)
    (g : q a (b / 2) → G) : G := by
  have h := f (v := b / 2) ha
  exact g h

/-! ### R22. `min_div_div_right hw u v` · `0 ≤ w → min (u / w) (v / w) = min u v / w` · goal -/
example (u v w : ℝ) (hw : 0 < w) (G : ℝ → Prop) (h : G (min u v / w)) : G (min (u / w) (v / w)) := by
  rw [min_div_div_right hw.le]
  exact h

/-! ## The contradiction, and from `ℕ` to `ℝ` -/

/-! ### R23. `by_contra h`, then `rw [not_le] at h` · goal → `False`; context gains the opposite of the goal -/
example (a b : ℕ) (g : b < a → False) : a ≤ b := by
  by_contra h
  rw [not_le] at h
  exact g h

/-! ### R24. `have h : (fact in ℝ) := by exact_mod_cast hn` · context: a fact about `ℕ`, now in `ℝ`
Write `((n / d : ℕ) : ℝ)` for the rounded quotient. `(n : ℝ) / d` is the exact quotient, another number. -/
example (n d m a : ℕ) (hn : n / d * a + min a m = n) (G : Prop)
    (g : ((n / d : ℕ) : ℝ) * a + min (a : ℝ) m = n → G) : G := by
  have h : ((n / d : ℕ) : ℝ) * a + min (a : ℝ) m = n := by exact_mod_cast hn
  exact g h
example (a b : ℕ) (hn : a < b) : (a : ℝ) < b := by
  exact_mod_cast hn
example (n d : ℕ) (hd : 0 < d) (hdn : d ≤ n) : (1 : ℝ) ≤ (n / d : ℕ) := by
  exact_mod_cast Nat.div_pos hdn hd
example (n d : ℕ) : (0 : ℝ) ≤ (n % d : ℕ) := by
  exact_mod_cast Nat.zero_le (n % d)

/-! ### R25. `(div_lt_div_iff_of_pos_right hw).2 h` · `0 < w → (u / w < v / w ↔ u < v)` · goal -/
example (u v w : ℝ) (hw : 0 < w) (h : u < v) : u / w < v / w := by
  rw [div_lt_div_iff_of_pos_right hw]
  exact h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A closed form for a count, by induction: R1, R2, R3, R4, R5, R9 -/
example (n : ℕ) : threesBelow n = (n + 2) / 3 := by
  induction n with | zero => ?_ | succ n ih => ?_
  · rfl
  unfold threesBelow at ih ⊢
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  -- the case `h : n % 3 = 0`
  rw [Finset.card_insert_of_notMem (by simp)]
  rw [ih]
  omega
  -- the case `h : ¬n % 3 = 0`
  rw [ih]
  omega

/-! ### W2. Adding a whole `d` raises the quotient by 1 and keeps the remainder: R6, R8, R9
`omega` sees `d * (n / d)` as one unknown, so `Nat.mul_add` must open `d * (n / d + 1)` first. -/
example (n d : ℕ) (hd : 0 < d) : (n + d) / d = n / d + 1 ∧ (n + d) % d = n % d := by
  have hlt := Nat.mod_lt n hd
  have hsplit := Nat.div_add_mod n d
  rw [Nat.div_mod_unique hd]
  constructor
  rw [Nat.mul_add]
  omega
  exact hlt

/-! ### W3. A bound with `√3` and a fraction: R11, R14, R15
On paper: right side minus left side is `y ^ 2 - 2 * √3 * y + 3 = (y - √3) ^ 2`. -/
example (y : ℝ) (hy : 0 < y) : (2 * √3 * y - 3) / y ≤ y := by
  have hs : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [div_le_iff₀ hy]
  nlinarith [sq_nonneg (y - √3)]

/-! ### W4. Two parts of 1: the product is at most the smaller one: R16, R17, R15 -/
example (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hu1 : u ≤ 1) (hv1 : v ≤ 1) : u * v ≤ min u v := by
  rcases le_total u v with h | h
  -- the case `h : u ≤ v`
  rw [min_eq_left h]
  nlinarith [mul_nonneg hu (sub_nonneg.2 hv1)]
  -- the case `h : v ≤ u`
  rw [min_eq_right h]
  nlinarith [mul_nonneg hv (sub_nonneg.2 hu1)]

/-! ### W5. `m` people share a bill `b` in ℕ; a price limit in ℝ gives a limit in ℕ: R23, R24, R25, R12 -/
example (b lim m : ℕ) (hm : 0 < m) (h : (b : ℝ) / m ≤ lim / m) : b ≤ lim := by
  by_contra hbig
  rw [not_le] at hbig
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hlt : (lim : ℝ) / m < b / m := (div_lt_div_iff_of_pos_right hm').2 (by exact_mod_cast hbig)
  linarith

end H184Guide
