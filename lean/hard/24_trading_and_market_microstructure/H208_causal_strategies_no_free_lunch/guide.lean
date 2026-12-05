/- Guide for H208 (Causal strategies earn nothing on a fair coin (and the discrete Ito isometry)).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (one ±1 coin `up`, two coins on
`Bool × Bool`, a 3×3 table).
Assumed: Lean basics.
-/
import Mathlib

namespace H208Guide

/-! # Part R · Reference entries (grouped as the Parts of cheatsheet.md) -/

/-! ## Part 1 · `pre_flipAt`: functions, `Function.update` and `Fin` indices -/

/-! ### R1. `funext i` · goal `f = g` (functions) → context gains `i`, goal `f i = g i` -/
example {α β : Type} (f g : α → β) (h : ∀ i, f i = g i) : f = g := by
  funext i
  exact h i

/-! ### R2. `Function.update_of_ne` · `b ≠ a → Function.update f a v b = f b` · goal rewritten,
plus side goal `b ≠ a`. `Function.update f a v` is `f` with the value at `a` replaced by `v`. -/
example {α β : Type} [DecidableEq α] (f : α → β) (a b : α) (v : β) (P : β → Prop)
    (h : P (f b)) (hne : b ≠ a) : P (Function.update f a v b) := by
  rw [Function.update_of_ne]
  exact h
  exact hne

/-! ### R3. `ne_eq`, `Fin.ext_iff`, `Fin.val_mk` · goal: `⟨k, hk⟩ ≠ t` in `Fin n` → `¬k = ↑t` in `ℕ`
`⟨k, hk⟩ : Fin n` is the number `k` packed with a proof `hk : k < n`; `↑t` is `t`'s number. -/
example (n k : ℕ) (hk : k < n) (t : Fin n) (h : ¬k = ↑t) : (⟨k, hk⟩ : Fin n) ≠ t := by
  rw [ne_eq]
  rw [Fin.ext_iff]
  rw [Fin.val_mk]
  exact h

/-! ### R4. `omega` on `Fin` facts · closes linear goals over `ℕ`/`ℤ`; it knows `↑i < ↑s` for every
`i : Fin ↑s` in the context, and reads `s ≤ t` on `Fin n` as `↑s ≤ ↑t`. -/
example (n : ℕ) (s t : Fin n) (h : s ≤ t) (i : Fin s) : ¬(i : ℕ) = t := by
  omega

/-! ## Part 2 · `X_flipAt`: case splits -/

/-! ### R5. `by_cases h : p` · goal list: one goal → two, with `h : p` and with `h : ¬p` -/
example (p G : Prop) (h1 : p → G) (h2 : ¬p → G) : G := by
  by_cases h : p
  exact h1 h
  exact h2 h

/-! ### R6. `subst h` · context: `h : a = b` with `b` a variable → `b` replaced by `a` everywhere -/
example {α : Type} (a b : α) (P : α → α → Prop) (h : a = b) (hp : P a a) : P a b := by
  subst h
  exact hp

/-! ### R7. `cases hb : b` · goal list: one goal per value of the `Bool` `b`, with `hb` recording it -/
example (b : Bool) (P : Bool → Prop) (hf : P false) (ht : P true) : P b := by
  cases hb : b
  exact hf
  exact ht

/-! ### R8. `Function.update_self` · `Function.update f a v a = v` · goal -/
example {α β : Type} [DecidableEq α] (f : α → β) (a : α) (v : β) (P : β → Prop) (h : P v) :
    P (Function.update f a v a) := by
  rw [Function.update_self]
  exact h

/-! ## Part 3 · `X_mul_X`: unfolding and `if` -/

/-! ### R9. `unfold d` · goal: the name `d` → its body -/
def up (b : Bool) : ℤ := if b then 1 else -1

example (b : Bool) (P : ℤ → Prop) (h : P (if b then 1 else -1)) : P (up b) := by
  unfold up
  exact h

/-! ### R10. `split` · goal list: a goal containing `if c then x else y` → one goal per branch,
with `h✝ : c` or `h✝ : ¬c` -/
example (b : Bool) (P : ℤ → Prop) (h1 : P 1) (h2 : P (-1)) : P (if b then 1 else -1) := by
  split
  exact h1
  exact h2

/-! ## Part 4 · `sum_mul_X_eq_zero`: pairing the terms of a sum (`∑ x, f x` sums over `Finset.univ`) -/

/-! ### R11. `Finset.sum_involution` · goal `∑ a, f a = 0` → four goals, given a pairing `g`:
the pair cancels, `g` moves every `a` with `f a ≠ 0`, `g` stays in the set, `g (g a) = a`. -/
example {α : Type} [Fintype α] (f : α → ℤ) (g : α → α) (h1 : ∀ a, f a + f (g a) = 0)
    (h2 : ∀ a, f a ≠ 0 → g a ≠ a) (h4 : ∀ a, g (g a) = a) : ∑ a, f a = 0 := by
  refine Finset.sum_involution (fun a _ => g a) ?_ ?_ ?_ ?_
  exact fun a _ => h1 a
  exact fun a _ => h2 a
  exact fun a _ => Finset.mem_univ (g a)
  exact fun a _ => h4 a

/-! ### R12. `if_pos hc`, `if_neg hc` · goal: `if c then x else y` → `x` (given `hc : c`) or `y`
(given `hc : ¬c`). For `if a = a then …`, write `if_pos rfl`. -/
example {α : Type} (c : Prop) [Decidable c] (x y : α) (P : α → Prop) (hc : c) (h : P x) :
    P (if c then x else y) := by
  rw [if_pos hc]
  exact h

example {α : Type} (c : Prop) [Decidable c] (x y : α) (P : α → Prop) (hc : ¬c) (h : P y) :
    P (if c then x else y) := by
  rw [if_neg hc]
  exact h

/-! ### R13. `have := congrFun he a`, `have := congrArg f he` · context: from `he : x = y` gain
`this` saying the two sides agree after a step. `congrFun he a` applies both sides (functions) to `a`;
`congrArg f he` puts both sides into `f`, e.g. `Prod.snd` to take the second coordinate of a pair. -/
example {α β : Type} (f g : α → β) (a : α) (he : f = g) (G : Prop) (k : f a = g a → G) : G := by
  have := congrFun he a
  exact k this

example {α β : Type} (x y : α × β) (he : x = y) (G : Prop) (k : x.2 = y.2 → G) : G := by
  have := congrArg Prod.snd he
  exact k this

/-! ### R14. `simp at h` · when `h` simplifies to `False`, the goal is closed, whatever it is -/
example (b : Bool) (G : Prop) (h : (!b) = b) : G := by
  simp at h

/-! ### R15. `Finset.mem_univ a` · `a ∈ Finset.univ`: every value lies in the full set -/
example {α : Type} [Fintype α] (a : α) : a ∈ Finset.univ := by
  exact Finset.mem_univ a

/-! ### R16. `Function.update_idem`, `Function.update_eq_self` · goal: update twice at the same
place → once; update at `a` with the old value `f a` → `f`. `simp` uses both by itself. -/
example {α β : Type} [DecidableEq α] (f : α → β) (a : α) (v w : β) (P : (α → β) → Prop)
    (h : P (Function.update f a w)) : P (Function.update (Function.update f a v) a w) := by
  rw [Function.update_idem]
  exact h

example {α β : Type} [DecidableEq α] (f : α → β) (a : α) (P : (α → β) → Prop) (h : P f) :
    P (Function.update f a (f a)) := by
  rw [Function.update_eq_self]
  exact h

/-! ## Part 5 · `cross_zero`: ready-made order facts, sums term by term -/

/-! ### R17. `hst.le`, `hst.ne`, `le_rfl` · ready-made facts: from `hst : s < t` the terms
`hst.le : s ≤ t` and `hst.ne : s ≠ t`; and `le_rfl : t ≤ t`. Pass them as lemma arguments. -/
example {α : Type} [PartialOrder α] (s t : α) (hst : s < t) : s ≤ t ∧ s ≠ t ∧ t ≤ t := by
  exact ⟨hst.le, hst.ne, le_rfl⟩

/-! ### R18. `apply Finset.sum_congr rfl` · goal: two sums over the same set → equal term by term -/
example {α : Type} (s : Finset α) (f g : α → ℤ) (h : ∀ x ∈ s, f x = g x) :
    ∑ x ∈ s, f x = ∑ x ∈ s, g x := by
  apply Finset.sum_congr rfl
  exact h

/-! ## Part 6 · `pnl_sum_zero`: double sums -/

/-! ### R19. `Finset.sum_comm` · goal: swap the two sums of a double sum
`rw` rewrites the FIRST double sum it finds, and every identical copy, but no other one. -/
example {α β : Type} [Fintype α] [Fintype β] (f : α → β → ℤ) (P : ℤ → Prop)
    (h : P (∑ y, ∑ x, f x y)) : P (∑ x, ∑ y, f x y) := by
  rw [Finset.sum_comm]
  exact h

/-! ### R20. `apply Finset.sum_eq_zero` · goal `∑ i ∈ s, f i = 0` → every term is `0` -/
example {α : Type} (s : Finset α) (f : α → ℤ) (h : ∀ i ∈ s, f i = 0) : ∑ i ∈ s, f i = 0 := by
  apply Finset.sum_eq_zero
  exact h

/-! ## Part 7 · `ito_isometry`: squares of sums, keeping one term -/

/-! ### R21. `sq` · `a ^ 2 = a * a` · goal -/
example (a : ℤ) (P : ℤ → Prop) (h : P (a * a)) : P (a ^ 2) := by
  rw [sq]
  exact h

/-! ### R22. `Finset.sum_mul_sum` · goal: a product of two sums → one double sum -/
example {α β : Type} (s : Finset α) (t : Finset β) (f : α → ℤ) (g : β → ℤ) (P : ℤ → Prop)
    (h : P (∑ i ∈ s, ∑ j ∈ t, f i * g j)) : P ((∑ i ∈ s, f i) * ∑ j ∈ t, g j) := by
  rw [Finset.sum_mul_sum]
  exact h

/-! ### R23. `Finset.sum_eq_single a` · goal: a sum → its term at `a`, plus two side goals:
every other term is `0`, and `a ∉ s → f a = 0` -/
example {α : Type} [Fintype α] (f : α → ℤ) (a : α) (P : ℤ → Prop) (h : P (f a))
    (h0 : ∀ b ∈ Finset.univ, b ≠ a → f b = 0) : P (∑ x, f x) := by
  rw [Finset.sum_eq_single a]
  exact h
  exact h0
  intro ha
  exact absurd (Finset.mem_univ a) ha

/-! ### R24. `mul_mul_mul_comm` · `a * b * (c * d) = a * c * (b * d)` · goal -/
example (a b c d : ℤ) (P : ℤ → Prop) (h : P (a * c * (b * d))) : P (a * b * (c * d)) := by
  rw [mul_mul_mul_comm]
  exact h

/-! ### R25. `rcases lt_or_gt_of_ne hab with h | h` · goal list: from `hab : a ≠ b` two goals,
with `h : a < b` and with `h : b < a` -/
example {α : Type} [LinearOrder α] (a b : α) (hab : a ≠ b) (G : Prop) (h1 : a < b → G)
    (h2 : b < a → G) : G := by
  rcases lt_or_gt_of_ne hab with h | h
  exact h1 h
  exact h2 h

/-! ### R26. `absurd hp hn` · closes any goal from `hp : p` and `hn : ¬p` -/
example (p G : Prop) (hp : p) (hn : ¬p) : G := by
  exact absurd hp hn

/-! ## Part 8 · `lookahead_vs_causal`: splitting and unpacking, positive sums -/

/-! ### R27. `refine ⟨fun a => ?_, ?_⟩` · goal `(∀ a, P a) ∧ Q` → `a : α ⊢ P a` and `⊢ Q` -/
example {α : Type} (P : α → Prop) (Q : Prop) (hp : ∀ a, P a) (hq : Q) : (∀ a, P a) ∧ Q := by
  refine ⟨fun a => ?_, ?_⟩
  exact hp a
  exact hq

/-! ### R28. `Finset.sum_const`, `Finset.card_univ`, `Fintype.card_fin` · goal: a sum of a constant
over `Fin n` → `n • c` (`•` is "`n` copies of", here `n * c`). `simp` does all of it. -/
example (n : ℕ) (c : ℤ) (P : ℤ → Prop) (h : P (n • c)) : P (∑ _i : Fin n, c) := by
  rw [Finset.sum_const]
  rw [Finset.card_univ]
  rw [Fintype.card_fin]
  exact h

example (n : ℕ) : ∑ _i : Fin n, (1 : ℤ) = n := by
  simp

/-! ### R29. `rintro ⟨a, ha, b, hb⟩` · goal `¬∃ a, P a ∧ ∃ b, Q a b` → the pieces in the context,
goal `False` (`¬X` is `X → False`) -/
example {α β : Type} (P : α → Prop) (Q : α → β → Prop) (hno : ∀ a b, P a → Q a b → False) :
    ¬∃ a, P a ∧ ∃ b, Q a b := by
  rintro ⟨a, ha, b, hb⟩
  exact hno a b ha hb

/-! ### R30. `Finset.sum_pos'` · goal `0 < ∑ i ∈ s, f i` → all terms `≥ 0`, and one term `> 0` -/
example {α : Type} (s : Finset α) (f : α → ℤ) (h0 : ∀ i ∈ s, 0 ≤ f i) (a : α) (ha : a ∈ s)
    (hpos : 0 < f a) : 0 < ∑ i ∈ s, f i := by
  apply Finset.sum_pos'
  exact h0
  exact ⟨a, ha, hpos⟩

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. Pairing outcomes: two coins on `Bool × Bool`; `g` sees only the first coin, so flipping
the second cancels `g ω.1 * up ω.2` in pairs (R11, then R12-style evaluation by `simp`;
the second goal uses R13's `congrArg Prod.snd`) -/
example (g : Bool → ℤ) : ∑ ω : Bool × Bool, g ω.1 * up ω.2 = 0 := by
  refine Finset.sum_involution (fun ω _ => (ω.1, !ω.2)) ?_ ?_ ?_ ?_
  · intro ω _
    cases ω.2 <;> simp [up]
  · intro ω _ _ he
    have := congrArg Prod.snd he
    simp at this
  · intro ω _
    exact Finset.mem_univ _
  · intro ω _
    simp

/-! ### W2. Keep the diagonal of a double sum: R18, then R23 and its two side goals (R15, R26) -/
example (c : Fin 3 → Fin 3 → ℤ) (hoff : ∀ i j, i ≠ j → c i j = 0) :
    ∑ i, ∑ j, c i j = ∑ i, c i i := by
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · intro j _ hj
    exact hoff i j (Ne.symm hj)
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-! ### W3. A square of a sum as a double sum (R21, R22), then swap the order (R19) -/
example (b : Fin 3 → Fin 2 → ℤ) :
    ∑ k, (∑ i, b k i) ^ 2 = ∑ k, ∑ i, ∑ j, b k i * b k j := by
  simp only [sq, Finset.sum_mul_sum]

example (b : Fin 3 → Fin 2 → ℤ) : ∑ k, ∑ i, b k i = ∑ i, ∑ k, b k i := by
  rw [Finset.sum_comm]

end H208Guide
