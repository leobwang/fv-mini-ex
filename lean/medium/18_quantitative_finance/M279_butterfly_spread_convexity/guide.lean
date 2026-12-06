/- Guide for M279 (Call prices are convex in the strike).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
The guide's own objects, which are NOT the exercise's:
  `guaranteed L x`   a payout of `x` with a guaranteed minimum `L`;
  `PriceList`        unit prices for three items, `listOf p` the price list with prices `p`;
  `invoice L w`      the bill for buying `w i` units of item `i` from the price list `L`.
Part W: worked combinations on these objects.
Assumed: Lean basics (E001–E033), E154 (`max`, `le_max_left`), M277 (building an arbitrage by
contradiction; E156 for the one-period market of topic 18), and M278 (`![…]` portfolios, `simp` with
`Fin.sum_univ_four`).
-/
import Mathlib

namespace M279Guide

/-- A payout of `x` with a guaranteed minimum `L`: you receive `x`, but never less than `L`. -/
def guaranteed (L x : ℝ) : ℝ := max x L

/-- Unit prices for three items. -/
structure PriceList where
  unit : Fin 3 → ℝ

/-- The price list whose unit prices are `p`. -/
def listOf (p : Fin 3 → ℝ) : PriceList where
  unit := p

/-- The bill for buying `w i` units of item `i` from the price list `L`. -/
def invoice (L : PriceList) (w : Fin 3 → ℝ) : ℝ := ∑ i, w i * L.unit i

/-! # Part R · Reference entries -/

/-! ## Unfolding a definition -/

/-! ### R1. `unfold f` · goal: the name `f` applied to arguments → its body -/
example (L x : ℝ) (P : ℝ → Prop) (h : P (max x L)) : P (guaranteed L x) := by
  unfold guaranteed
  exact h

/-! ## Bounds on a `max` -/

/-! ### R2. `le_max_left a b : a ≤ max a b` · context: `have` gains the bound -/
example {α : Type} [LinearOrder α] (a b : α) (G : Prop) (hG : a ≤ max a b → G) : G := by
  have h : a ≤ max a b := le_max_left a b
  exact hG h

/-! ### R3. `le_max_right a b : b ≤ max a b` · context: `have` gains the bound -/
example {α : Type} [LinearOrder α] (a b : α) (G : Prop) (hG : b ≤ max a b → G) : G := by
  have h : b ≤ max a b := le_max_right a b
  exact hG h

/-! ### R4. `apply max_le` · goal list: `max a b ≤ c` → two goals `a ≤ c` and `b ≤ c`
`max_le : a ≤ c → b ≤ c → max a b ≤ c`: a `max` is below `c` when both its arguments are. -/
example {α : Type} [LinearOrder α] (a b c : α) (ha : a ≤ c) (hb : b ≤ c) : max a b ≤ c := by
  apply max_le
  · exact ha
  · exact hb

/-! ## Multiplying an inequality by a nonnegative number -/

/-! ### R5. `mul_le_mul_of_nonneg_left` · context: from `h : b ≤ c` and `ha : 0 ≤ a`, gains
`a * b ≤ a * c`. The lemma is `b ≤ c → 0 ≤ a → a * b ≤ a * c`. -/
example (a b c : ℝ) (h : b ≤ c) (ha : 0 ≤ a) (G : Prop) (hG : a * b ≤ a * c → G) : G := by
  have k := mul_le_mul_of_nonneg_left h ha
  exact hG k

/-! ### R6. `mul_nonneg` · context: from `ha : 0 ≤ a` and `hb : 0 ≤ b`, gains `0 ≤ a * b`
The lemma is `0 ≤ a → 0 ≤ b → 0 ≤ a * b`. -/
example (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (G : Prop) (hG : 0 ≤ a * b → G) : G := by
  have k := mul_nonneg ha hb
  exact hG k

/-! ### R7. `linarith` · closes a linear `<`, `≤`, `=` goal from the hypotheses
It multiplies out products such as `t * (a - b)` and then treats each product of two unknowns
(`t * a`, `t * b`) as one more unknown. It never multiplies two hypotheses together. -/
example (t a b c : ℝ) (h : t * (a - b) ≤ c) (hb : t * b = 1) : t * a ≤ c + 1 := by
  linarith

/-! ## Sums over three assets -/

/-! ### R8. `Fin.sum_univ_three` · goal: `∑ i, f i` over `Fin 3` → `f 0 + f 1 + f 2` -/
example (f : Fin 3 → ℝ) (P : ℝ → Prop) (h : P (f 0 + f 1 + f 2)) : P (∑ i, f i) := by
  rw [Fin.sum_univ_three]
  exact h

/-! ### R9. `simp` · goal: an entry `![a, b, c] 1` of a literal vector → `b`
`![a, b, c] : Fin 3 → α` is the vector with entries `a`, `b`, `c` at `0`, `1`, `2`. `simp`
evaluates its entries by itself (lemmas `Matrix.cons_val_zero`, `Matrix.cons_val_one`, …). -/
example {α : Type} (a b c : α) (P : α → Prop) (h : P b) : P (![a, b, c] 1) := by
  simp
  exact h

/-! ### R10. `simp [d]` · goal: a field of a structure built by `d` → the value `d` gives it
`(listOf p).unit` is the field `unit` of the price list `listOf p`; `simp [listOf]` replaces it
by `p`. The same works for `(callMarket …).price`. -/
example (p : Fin 3 → ℝ) (P : (Fin 3 → ℝ) → Prop) (h : P p) : P (listOf p).unit := by
  simp [listOf]
  exact h

/-! ## Facts for every state -/

/-! ### R11. `intro x` · goal `∀ x, Q x` → context gains `x`, goal `Q x` -/
example {α : Type} (Q : α → Prop) (h : ∀ y, Q y) : ∀ x, Q x := by
  intro x
  exact h x

/-! ## Contradiction: building an arbitrage -/

/-! ### R12. `by_contra h` · goal `G` → context gains `h : ¬G`, goal `False` -/
example (G : Prop) (hG : ¬¬G) : G := by
  by_contra h
  exact hG h

/-! ### R13. `rw [not_le] at h` · context: `h : ¬a ≤ b` → `h : b < a`
`not_le : ¬a ≤ b ↔ b < a`. The step only makes `h` easier to read: `linarith` accepts `¬a ≤ b`. -/
example (a b : ℝ) (h : ¬a ≤ b) : b < a := by
  rw [not_le] at h
  exact h

/-! ### R14. `apply hN x` · goal `False` → goal `A x`, when `hN : ∀ x, ¬A x`
This works when `hN`'s type is a `def` that unfolds to `∀ x, ¬A x`, such as `NoArbitrage M`. -/
example {α : Type} (A : α → Prop) (hN : ∀ x, ¬A x) (x : α) (hx : A x) : False := by
  apply hN x
  exact hx

/-! ### R15. `refine ⟨?_, fun ω => ?_, Or.inl ?_⟩` · goal `A ∧ (∀ ω, B ω) ∧ (C ∨ D)` → three goals
`fun ω => ?_` introduces `ω` in the second goal; `Or.inl ?_` picks the left side `C` of `∨`.
`refine` sees through a `def` whose body is such a conjunction, such as `IsArbitrage`. -/
example {Ω : Type} (A C D : Prop) (B : Ω → Prop) (ha : A) (hb : ∀ ω, B ω) (hc : C) :
    A ∧ (∀ ω, B ω) ∧ (C ∨ D) := by
  refine ⟨?_, fun ω => ?_, Or.inl ?_⟩
  exacts [ha, hb ω, hc]

/-! ### R16. `linarith [h x]` · closes a linear goal, with the instance `h x` added
`linarith` does not instantiate a `∀` hypothesis or a theorem by itself: pass the instance you need.
A theorem applied to its arguments, `thm a b ha`, works the same way. -/
example {α : Type} (f g : α → ℝ) (c : ℝ) (h : ∀ x, f x ≤ g x) (x : α) (hc : g x < c) :
    f x < c := by
  linarith [h x]

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A payout scaled by `w ≥ 0`: R2, R3, R4, then R5 in the first goal and R6 in the
second. -/
example (a w : ℝ) (hw : 0 ≤ w) : max (w * a) 0 ≤ w * max a 0 := by
  have h1 : a ≤ max a 0 := le_max_left a 0
  have h2 : 0 ≤ max a 0 := le_max_right a 0
  apply max_le
  · exact mul_le_mul_of_nonneg_left h1 hw
  · exact mul_nonneg hw h2

/-! ### W2. A guaranteed payout is at least the payout and at least the guarantee: R1, R2, R3. -/
example (L x : ℝ) : x ≤ guaranteed L x ∧ L ≤ guaranteed L x := by
  unfold guaranteed
  exact ⟨le_max_left x L, le_max_right x L⟩

/-! ### W3. The bill of "buy 2 of item 0, sell 1 of item 1, buy 3 of item 2": R8, R9, R10, `ring`. -/
example (p : Fin 3 → ℝ) : invoice (listOf p) ![2, -1, 3] = 2 * p 0 - p 1 + 3 * p 2 := by
  simp [invoice, listOf, Fin.sum_univ_three]
  ring

/-! ### W4. What `simp` leaves without R8 -/
example (p : Fin 3 → ℝ) : invoice (listOf p) ![2, -1, 3] = 2 * p 0 - p 1 + 3 * p 2 := by
  simp [invoice, listOf]
  rw [Fin.sum_univ_three]
  simp
  ring

end M279Guide
