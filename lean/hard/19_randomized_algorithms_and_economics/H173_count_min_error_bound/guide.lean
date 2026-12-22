/- Guide for H173 (Count-min error bound with a random hash).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (pairs, dice, bills).
Assumed: Lean basics.
-/
import Mathlib

namespace H173Guide

/-! # Part R · Reference entries -/

/-! ## Lists, one item at a time -/

/-! ### R1. `unfold D` · goal: the name `D` → its body -/
def countSmall (l : List ℕ) : ℕ := l.countP fun a => a < 10
example (l : List ℕ) (P : ℕ → Prop) (h : P (l.countP fun a => a < 10)) : P (countSmall l) := by
  unfold countSmall
  exact h

/-! ### R2. `induction l with` · goal list: one goal for `[]`, one for `a :: l` with `ih` in the context
The arms here are `?_`, so both goals stay open; in a proof you write tactics after `=>`. -/
example {α : Type} (Q : List α → Prop) (h0 : Q []) (h1 : ∀ a l, Q l → Q (a :: l)) (l : List α) :
    Q l := by
  induction l with | nil => ?_ | cons a l ih => ?_
  · exact h0
  · exact h1 a l ih

/-! ### R3. `List.countP_cons` · goal: count over `a :: l` → count over `l`, plus 1 or 0 for `a` -/
example {α : Type} (p : α → Bool) (a : α) (l : List α) (P : ℕ → Prop)
    (h : P (l.countP p + if p a = true then 1 else 0)) : P ((a :: l).countP p) := by
  rw [List.countP_cons]
  exact h

/-! ### R4. `List.count_cons` · goal: occurrences of `b` in `a :: l` → those in `l`, plus 1 or 0 -/
example {α : Type} [DecidableEq α] (a b : α) (l : List α) (P : ℕ → Prop)
    (h : P (l.count b + if (a == b) = true then 1 else 0)) : P ((a :: l).count b) := by
  rw [List.count_cons]
  exact h

/-! ### R5. `by_cases hA : A` · goal list: one goal with `hA : A`, one with `hA : ¬A` -/
example (A G : Prop) (h1 : A → G) (h2 : ¬A → G) : G := by
  by_cases hA : A
  · exact h1 hA
  · exact h2 hA

/-! ### R6. `List.filter_cons_of_neg` · goal: the filter drops `a`; needs a proof that `p a` is not true -/
example {α : Type} (p : α → Bool) (a : α) (l : List α) (ha : ¬p a = true) (P : List α → Prop)
    (h : P (l.filter p)) : P ((a :: l).filter p) := by
  rw [List.filter_cons_of_neg ha]
  exact h

/-! ### R7. `List.filter_cons_of_pos` · goal: the filter keeps `a`; needs a proof of `p a = true` -/
example {α : Type} (p : α → Bool) (a : α) (l : List α) (ha : p a = true) (P : List α → Prop)
    (h : P (a :: l.filter p)) : P ((a :: l).filter p) := by
  rw [List.filter_cons_of_pos ha]
  exact h

/-! ### R8. `List.map_cons`, `List.sum_cons` · goal: take the first term out of a list sum -/
example {α : Type} (f : α → ℝ) (a : α) (l : List α) (P : ℝ → Prop) (h : P (f a + (l.map f).sum)) :
    P (((a :: l).map f).sum) := by
  rw [List.map_cons]
  rw [List.sum_cons]
  exact h

/-! ### R9. `simp [hA]` · goal: computes every `if A`, removes `decide`, pushes the cast `ℕ → ℝ` inwards -/
example (A : Prop) [Decidable A] (n : ℕ) (hA : A) (P : ℝ → Prop) (h : P (n + 1)) :
    P (↑(n + if decide A = true then 1 else 0)) := by
  simp [hA]
  exact h

/-! ## Counting by a bijection -/

/-! ### R10. `Finset.card_nbij'` · goal: equal sizes → four goals about maps `i` and `j` -/
example {α β : Type} (s : Finset α) (t : Finset β) (i : α → β) (j : β → α)
    (h1 : Set.MapsTo i ↑s ↑t) (h2 : Set.MapsTo j ↑t ↑s) (h3 : Set.LeftInvOn j i ↑s)
    (h4 : Set.RightInvOn j i ↑t) : s.card = t.card := by
  refine Finset.card_nbij' i j ?_ ?_ ?_ ?_
  exacts [h1, h2, h3, h4]

/-! ### R11. `intro b hb`, then `simp` · goal: `Set.MapsTo` → a membership → the condition itself -/
example {α β : Type} [Fintype α] [Fintype β] (p : α → Prop) [DecidablePred p] (t : Finset β)
    (j : β → α × β) (h : ∀ b ∈ t, p (j b).1) :
    Set.MapsTo j ↑t ↑((Finset.univ.filter p) ×ˢ (Finset.univ : Finset β)) := by
  intro b hb
  simp
  exact h b hb

/-! ### R12. `have h' : T := by simpa using hm` · context gains the condition hidden in a membership -/
example {α β : Type} [Fintype α] [Fintype β] (p : β → Prop) [DecidablePred p] (q : α × β) (G : Prop)
    (g : p q.2 → G) (hm : q ∈ (↑((Finset.univ : Finset α) ×ˢ (Finset.univ.filter p)) : Set (α × β))) :
    G := by
  have h' : p q.2 := by simpa using hm
  exact g h'

/-! ### R13. `Function.update_self` · goal: `update f a v` at the overwritten place `a` is `v` -/
example {α β : Type} [DecidableEq α] (f : α → β) (a : α) (v : β) (P : β → Prop) (h : P v) :
    P (Function.update f a v a) := by
  rw [Function.update_self]
  exact h

/-! ### R14. `Function.update_of_ne` · goal: at any other place `b` it is still `f b` -/
example {α β : Type} [DecidableEq α] (f : α → β) (a b : α) (v : β) (hb : b ≠ a) (P : β → Prop)
    (h : P (f b)) : P (Function.update f a v b) := by
  rw [Function.update_of_ne hb]
  exact h

/-! ### R15. `Function.update_idem`, `Function.update_eq_self` · goal: overwrite twice; write back the old value -/
example {α β : Type} [DecidableEq α] (f : α → β) (a : α) (v : β) (P : (α → β) → Prop) (h : P f) :
    P (Function.update (Function.update f a v) a (f a)) := by
  rw [Function.update_idem]
  rw [Function.update_eq_self]
  exact h

/-! ### R16. `Finset.card_product` · goal: size of a set of pairs → product of the sizes -/
example {α β : Type} (s : Finset α) (t : Finset β) (P : ℕ → Prop) (h : P (s.card * t.card)) :
    P (s ×ˢ t).card := by
  rw [Finset.card_product]
  exact h

/-! ### R17. `Finset.card_univ` · goal: size of the set of all elements → `Fintype.card` of the type -/
example {α : Type} [Fintype α] (P : ℕ → Prop) (h : P (Fintype.card α)) :
    P (Finset.univ : Finset α).card := by
  rw [Finset.card_univ]
  exact h

/-! ### R18. `Fintype.card_fin` · goal: `Fin n` has `n` elements -/
example (n : ℕ) (P : ℕ → Prop) (h : P n) : P (Fintype.card (Fin n)) := by
  rw [Fintype.card_fin]
  exact h

/-! ## Averages and linearity -/

/-! ### R19. `List.mem_cons_self`, `List.mem_cons_of_mem` · context: what `hl` says about `a` and about `l` -/
example {α : Type} (Q : α → Prop) (a : α) (l : List α) (hl : ∀ b ∈ a :: l, Q b) (G : Prop)
    (g : Q a → (∀ b ∈ l, Q b) → G) : G := by
  have ha : Q a := hl a List.mem_cons_self
  have hl' : ∀ b ∈ l, Q b := fun b hb => hl b (List.mem_cons_of_mem a hb)
  exact g ha hl'

/-! ### R20. `simp only [e]` · goal: rewrites with `e` also under `fun` and `∑`, where `rw` cannot -/
example {α : Type} [Fintype α] (f g : α → ℝ) (e : ∀ a, f a = g a) (P : ℝ → Prop)
    (h : P (∑ a, g a)) : P (∑ a, f a) := by
  simp only [e]
  exact h

/-! ### R21. `Finset.sum_add_distrib` · goal: sum of `f a + g a` → two sums -/
example {α : Type} [Fintype α] (f g : α → ℝ) (P : ℝ → Prop) (h : P (∑ a, f a + ∑ a, g a)) :
    P (∑ a, (f a + g a)) := by
  rw [Finset.sum_add_distrib]
  exact h

/-! ### R22. `add_div` · goal: `(a + b) / c` → `a / c + b / c` -/
example (a b c : ℝ) (P : ℝ → Prop) (h : P (a / c + b / c)) : P ((a + b) / c) := by
  rw [add_div]
  exact h

/-! ### R23. `Finset.sum_boole` · goal: a sum of 1s and 0s → the number of 1s, cast to `ℝ` -/
example {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] (P : ℝ → Prop)
    (h : P ((Finset.univ.filter p).card : ℝ)) : P (∑ a, if p a then (1 : ℝ) else 0) := by
  rw [Finset.sum_boole]
  exact h

/-! ### R24. `List.length_cons`, `Nat.cast_add_one` · goal: length of `a :: l`, with the cast moved inwards -/
example {α : Type} (a : α) (l : List α) (P : ℝ → Prop) (h : P (↑l.length + 1)) :
    P ((a :: l).length : ℝ) := by
  rw [List.length_cons]
  rw [Nat.cast_add_one]
  exact h

/-! ### R25. `add_comm` · goal: swaps the first sum that `rw` meets -/
example (a b c d : ℝ) (h : b + a = c + d) : a + b = c + d := by
  rw [add_comm]
  exact h

/-! ### R26. `congr 1` · goal: `f a = f b` → `a = b`; equal parts are closed by `rfl` -/
example (a b c : ℝ) (h : c = b) : a + b = a + c := by
  congr 1
  rw [h]

/-! ### R27. `exact_mod_cast e` · closes a goal in `ℝ` with the same fact `e` in `ℕ` -/
example (a b c : ℕ) (e : a * b = c) : (a : ℝ) * (b : ℝ) = (c : ℝ) := by
  exact_mod_cast e

/-! ### R28. `Nat.cast_ne_zero`, `Nat.cast_pos` · context: `≠ 0` and `0 <` facts moved from `ℕ` to `ℝ` -/
example (n : ℕ) [NeZero n] {α : Type} [Fintype α] [Nonempty α] (l : List α) (hl : l ≠ []) (G : Prop)
    (g : (n : ℝ) ≠ 0 → (Fintype.card α : ℝ) ≠ 0 → (0 : ℝ) < n → (0 : ℝ) < l.length → G) : G := by
  have h1 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have h2 : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h3 : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have h4 : (0 : ℝ) < l.length := Nat.cast_pos.2 (List.length_pos_iff.2 hl)
  exact g h1 h2 h3 h4

/-! ### R29. `div_eq_div_iff` · goal: an equation of fractions → cross-multiplied -/
example (a b c d : ℝ) (hb : b ≠ 0) (hd : d ≠ 0) (h : a * d = c * b) : a / b = c / d := by
  rw [div_eq_div_iff hb hd]
  exact h

/-! ## Bounding a sum from below -/

/-! ### R30. `← nsmul_eq_mul` · goal: `↑n * t` in `ℝ` → `n • t`, "n copies of t" -/
example (n : ℕ) (t : ℝ) (P : ℝ → Prop) (h : P (n • t)) : P (↑n * t) := by
  rw [← nsmul_eq_mul]
  exact h

/-! ### R31. `refine le_trans h1 ?_` · goal: `a ≤ c` → `b ≤ c`, given `h1 : a ≤ b` -/
example (a b c : ℝ) (h1 : a ≤ b) (h : b ≤ c) : a ≤ c := by
  refine le_trans h1 ?_
  exact h

/-! ### R32. `Finset.card_nsmul_le_sum` · goal: `size • t ≤ sum` → every term is at least `t` -/
example {α : Type} (s : Finset α) (f : α → ℝ) (t : ℝ) (h : ∀ a ∈ s, t ≤ f a) :
    s.card • t ≤ ∑ a ∈ s, f a := by
  refine Finset.card_nsmul_le_sum s f t ?_
  exact h

/-! ### R33. `Finset.mem_filter` · goal: membership in a filter → membership and the condition -/
example {α : Type} (s : Finset α) (p : α → Prop) [DecidablePred p] (a : α) (P : Prop → Prop)
    (h : P (a ∈ s ∧ p a)) : P (a ∈ s.filter p) := by
  rw [Finset.mem_filter]
  exact h

/-! ### R34. `Finset.sum_le_sum_of_subset_of_nonneg` · goal: compare sums over `s ⊆ t` → two goals -/
example {α : Type} (s t : Finset α) (f : α → ℝ) (h1 : s ⊆ t) (h2 : ∀ a ∈ t, a ∉ s → 0 ≤ f a) :
    ∑ a ∈ s, f a ≤ ∑ a ∈ t, f a := by
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  exacts [h1, h2]

/-! ### R35. `div_right_comm` · goal: `a / b / c` → `a / c / b` -/
example (a b c : ℝ) (P : ℝ → Prop) (h : P (a / c / b)) : P (a / b / c) := by
  rw [div_right_comm]
  exact h

/-! ### R36. `gcongr` · goal: `a / c ≤ b / c` → `a ≤ b`; it proves `0 ≤ c` by itself -/
example (a b : ℝ) (n : ℕ) (h : ¬b < a) : a / (n : ℝ) ≤ b / (n : ℝ) := by
  gcongr
  exact not_lt.1 h

/-! ### R37. `le_div_iff₀` · goal: `a ≤ b / c` → `a * c ≤ b`, for `0 < c` -/
example (a b c : ℝ) (hc : 0 < c) (h : a * c ≤ b) : a ≤ b / c := by
  rw [le_div_iff₀ hc]
  exact h

/-! ## The length of a filtered list -/

/-! ### R38. `← List.countP_eq_length_filter` · goal: length of a filtered list → a count -/
example {α : Type} (p : α → Bool) (l : List α) (P : ℕ → Prop) (h : P (l.countP p)) :
    P (l.filter p).length := by
  rw [← List.countP_eq_length_filter]
  exact h

/-! ### R39. `List.length_eq_countP_add_countP p` · goal: length → count of `p` plus count of `¬ p` -/
example {α : Type} (p : α → Bool) (l : List α) (P : ℕ → Prop)
    (h : P (l.countP p + l.countP fun a => decide ¬p a = true)) : P l.length := by
  rw [List.length_eq_countP_add_countP p]
  exact h

/-! ### R40. `List.count` · goal: `count b` → `countP` of "equals b" -/
example {α : Type} [DecidableEq α] (b : α) (l : List α) (P : ℕ → Prop)
    (h : P (l.countP fun a => a == b)) : P (l.count b) := by
  rw [List.count]
  exact h

/-! ### R41. `Nat.cast_add`, `add_sub_cancel_left` · goal: `↑(m + n) - ↑m` → `↑n` -/
example (m n : ℕ) (P : ℝ → Prop) (h : P ↑n) : P (↑(m + n) - ↑m) := by
  rw [Nat.cast_add]
  rw [add_sub_cancel_left]
  exact h

/-! ## Signs and fractions -/

/-! ### R42. `List.sum_nonneg` · goal: `0 ≤` a list sum → every term is `≥ 0` -/
example (l : List ℝ) (h : ∀ a ∈ l, 0 ≤ a) : 0 ≤ l.sum := by
  apply List.sum_nonneg
  exact h

/-! ### R43. `obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha` · context and goal: `a` becomes `f b` with `b ∈ l` -/
example {β : Type} (f : β → ℝ) (l : List β) (P : ℝ → Prop) (h : ∀ b ∈ l, P (f b)) (a : ℝ)
    (ha : a ∈ l.map f) : P a := by
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
  exact h b hb

/-! ### R44. `split_ifs with hA` · goal list: one goal per branch of the `if` -/
example (A : Prop) [Decidable A] (P : ℝ → Prop) (h1 : P 1) (h0 : P 0) :
    P (if A then 1 else 0) := by
  split_ifs with hA
  · exact h1
  · exact h0

/-! ### R45. `div_div` · goal: `a / b / c` → `a / (b * c)` -/
example (a b c : ℝ) (P : ℝ → Prop) (h : P (a / (b * c))) : P (a / b / c) := by
  rw [div_div]
  exact h

/-! ### R46. `div_le_div_iff₀` · goal: an inequality of fractions → cross-multiplied, for `0 < b`, `0 < d` -/
example (a b c d : ℝ) (hb : 0 < b) (hd : 0 < d) (h : a * d ≤ c * b) : a / b ≤ c / d := by
  rw [div_le_div_iff₀ hb hd]
  exact h

/-! ### R47. `have h : 0 ≤ a * b := by positivity` · context gains a sign fact that `linarith` cannot find -/
example (n : ℕ) (a c : ℝ) (ha : 0 < a) : (c - n) * a ≤ a * c := by
  have h : 0 ≤ (n : ℝ) * a := by positivity
  linarith

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. Sizes by a bijection (R10, R11, R12): the pairs `(a, a)` are as many as the elements -/
example (n : ℕ) : (Finset.univ.filter fun p : Fin n × Fin n => p.1 = p.2).card = n := by
  have h1 : (Finset.univ.filter fun p : Fin n × Fin n => p.1 = p.2).card
      = (Finset.univ : Finset (Fin n)).card := by
    refine Finset.card_nbij' (fun p => p.1) (fun a => (a, a)) ?_ ?_ ?_ ?_
    · intro p _
      simp
    · intro a _
      simp
    · intro p hp
      have hp' : p.1 = p.2 := by simpa using hp
      exact Prod.ext rfl hp'
    · intro a _
      simp
  rw [Finset.card_univ, Fintype.card_fin] at h1
  exact h1

/-! ### W2. The size of a set of pairs (R16 → R17 → R18): the type after `:` says which `univ` is meant -/
example {β : Type} [Fintype β] (n : ℕ) (p : β → Prop) [DecidablePred p] :
    ((Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ.filter p)).card
      = n * (Finset.univ.filter p).card := by
  rw [Finset.card_product]
  rw [Finset.card_univ]
  rw [Fintype.card_fin]

/-! ### W3. Overwriting a function (R13–R15): `simp` needs the `≠` in the direction `b ≠ a` -/
example {β : Type} (a b : ℕ) (hab : a ≠ b) (f : ℕ → β) (v : β) :
    Function.update (Function.update f a v) a (f a) = f ∧ Function.update f a v b = f b := by
  constructor
  · simp
  · simp [hab.symm]

/-! ### W4. Linearity (R2, R8, R20–R22): each of the bills `l`, split among `n` guests by shares `c g` -/
example (n : ℕ) (c : Fin n → ℝ) (l : List ℝ) :
    (∑ g, (l.map fun b => b * c g).sum) / n = l.sum * ((∑ g, c g) / n) := by
  induction l with
  | nil => simp
  | cons b l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [Finset.sum_add_distrib, add_div, ih]
    rw [← Finset.mul_sum]
    ring

/-! ### W5. A lemma with a condition, used by `rw`: `_` for the list, `(by simp)` for the condition -/
example (f : List ℕ → ℝ) (c : ℝ) (lem : ∀ l : List ℕ, (∀ a ∈ l, a < 10) → f l = c * l.length)
    (l : List ℕ) (P : ℝ → Prop) (h : P (c * (l.filter (· < 10)).length)) :
    P (f (l.filter (· < 10))) := by
  rw [lem _ (by simp)]
  exact h

/-! ### W6. A lemma about a function `X`, used in R31: `_` for `X`, which Lean reads off `hX` -/
example (A : (ℕ → ℝ) → ℝ → ℝ) (B : (ℕ → ℝ) → ℝ)
    (lem : ∀ X : ℕ → ℝ, (∀ n, 0 ≤ X n) → ∀ t : ℝ, 0 < t → A X t ≤ B X / t)
    (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hX : ∀ n : ℕ, 0 ≤ (n : ℝ) * a)
    (h : B (fun n => (n : ℝ) * a) / (a * b) ≤ c) : A (fun n => (n : ℝ) * a) (a * b) ≤ c := by
  refine le_trans (lem _ hX (a * b) (by positivity)) ?_
  exact h

/-! ### W7. Cross-multiply, then supply the missing product (R45 → R46 → R47) -/
example (a b c : ℝ) (n : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (c - n) / a / (b * c) ≤ 1 / (a * b) := by
  rw [div_div]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h : 0 ≤ (n : ℝ) * (a * b) := by positivity
  linarith

end H173Guide
