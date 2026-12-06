/- Guide for M277 (Dominance pricing).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
The guide's own objects, which are NOT the exercise's:
  `bill q w`         the bill for buying `w x` units of item `x` at unit price `q x`, for every `x`;
  `FreeLunch c v`    a deal that costs `c` now and pays `v` later is free money.
Part W: worked combinations on these objects.
Assumed: Lean basics (E001–E033), and E156 (the one-period market of topic 18, `Or.inr` with a
witness).
-/
import Mathlib

namespace M277Guide

/-- The bill for buying `w x` units of each item `x : Fin n` at unit price `q x`. -/
def bill {n : ℕ} (q w : Fin n → ℝ) : ℝ := ∑ x, w x * q x

/-- A deal that costs `c` now and pays `v` later is a free lunch: it never costs anything,
never pays a negative amount, and is strictly good in one of the two. -/
def FreeLunch (c v : ℝ) : Prop := c ≤ 0 ∧ 0 ≤ v ∧ (c < 0 ∨ 0 < v)

/-! # Part R · Reference entries -/

/-! ## Unfolding definitions -/

/-! ### R1. `unfold f` · goal: the name `f` applied to arguments → its body -/
example {n : ℕ} (q w : Fin n → ℝ) (P : ℝ → Prop) (h : P (∑ x, w x * q x)) : P (bill q w) := by
  unfold bill
  exact h

/-! ## One-asset portfolios: `Pi.single` -/

/-! ### R2. `Pi.single_apply` · goal: `Pi.single i a k` → `if k = i then a else 0`
`Pi.single i a : ι → ℝ` is the function that is `a` at `i` and `0` everywhere else. -/
example {ι : Type} [DecidableEq ι] (i k : ι) (a : ℝ) (P : ℝ → Prop)
    (h : P (if k = i then a else 0)) : P ((Pi.single i a : ι → ℝ) k) := by
  rw [Pi.single_apply]
  exact h

/-! ### R3. `Pi.sub_apply` · goal: `(f - g) k` → `f k - g k` -/
example {ι : Type} (f g : ι → ℝ) (k : ι) (P : ℝ → Prop) (h : P (f k - g k)) : P ((f - g) k) := by
  rw [Pi.sub_apply]
  exact h

/-! ## Sums of differences and of `if`s -/

/-! ### R4. `sub_mul` · goal: `(a - b) * c` → `a * c - b * c` -/
example (a b c : ℝ) (P : ℝ → Prop) (h : P (a * c - b * c)) : P ((a - b) * c) := by
  rw [sub_mul]
  exact h

/-! ### R5. `Finset.sum_sub_distrib` · goal: a sum of differences → a difference of sums -/
example {n : ℕ} (f g : Fin n → ℝ) (P : ℝ → Prop) (h : P (∑ x, f x - ∑ x, g x)) :
    P (∑ x, (f x - g x)) := by
  rw [Finset.sum_sub_distrib]
  exact h

/-! ### R6. `ite_mul` · goal: `(if p then a else b) * c` → `if p then a * c else b * c` -/
example (p : Prop) [Decidable p] (a b c : ℝ) (P : ℝ → Prop)
    (h : P (if p then a * c else b * c)) : P ((if p then a else b) * c) := by
  rw [ite_mul]
  exact h

/-! ### R7. `Finset.sum_ite_eq'` · goal: a sum where only the term `x = i` survives → that term
After it, `Finset.mem_univ` and `if_pos` (or `simp`) turn `if i ∈ univ then f i else 0` into `f i`. -/
example {n : ℕ} (i : Fin n) (f : Fin n → ℝ) (P : ℝ → Prop) (h : P (f i)) :
    P (∑ x, if x = i then f x else 0) := by
  rw [Finset.sum_ite_eq']
  rw [if_pos (Finset.mem_univ i)]
  exact h

/-! ## Facts for every state -/

/-! ### R8. `intro x` · goal `∀ x, Q x` → context gains `x`, goal `Q x` -/
example {α : Type} (Q : α → Prop) (h : ∀ y, Q y) : ∀ x, Q x := by
  intro x
  exact h x

/-! ## Contradiction: building an arbitrage -/

/-! ### R9. `by_contra h` · goal `G` → context gains `h : ¬G`, goal `False` -/
example (G : Prop) (hG : ¬¬G) : G := by
  by_contra h
  exact hG h

/-! ### R10. `rw [not_le] at h` (`not_lt` likewise) · context: `h : ¬a ≤ b` → `h : b < a`
`not_le : ¬a ≤ b ↔ b < a` and `not_lt : ¬a < b ↔ b ≤ a`. The step only makes `h` easier to read:
`linarith` (R13) accepts `¬a ≤ b` and `¬a < b` as they are. -/
example (a b : ℝ) (h : ¬a ≤ b) : b < a := by
  rw [not_le] at h
  exact h

/-! ### R11. `apply hN x` · goal `False` → goal `A x`, when `hN : ∀ x, ¬A x`
`¬A x` means `A x → False`, so `hN x` turns a proof of `A x` into `False`. This works when
`hN`'s type is a `def` that unfolds to `∀ x, ¬A x`, too. -/
example {α : Type} (A : α → Prop) (hN : ∀ x, ¬A x) (x : α) (hx : A x) : False := by
  apply hN x
  exact hx

/-! ### R12. `refine ⟨?_, fun ω => ?_, Or.inl ?_⟩` · goal `A ∧ (∀ ω, B ω) ∧ (C ∨ D)` → three goals
`fun ω => ?_` introduces `ω` in the second goal; `Or.inl ?_` picks the left side `C` of `∨`.
`refine` sees through a `def` whose body is such a conjunction. -/
example {Ω : Type} (A C D : Prop) (B : Ω → Prop) (ha : A) (hb : ∀ ω, B ω) (hc : C) :
    A ∧ (∀ ω, B ω) ∧ (C ∨ D) := by
  refine ⟨?_, fun ω => ?_, Or.inl ?_⟩
  exacts [ha, hb ω, hc]

/-! ### R13. `linarith [h x]` · closes a linear `<`, `≤`, `=` goal from the hypotheses
`[h x]` adds the instance `h x` of a `∀` hypothesis, which `linarith` does not instantiate itself. -/
example {α : Type} (f g : α → ℝ) (c : ℝ) (h : ∀ x, f x ≤ g x) (x : α) (hc : g x < c) :
    f x < c := by
  linarith [h x]

/-! ## A state where the payoff is positive -/

/-! ### R14. `obtain ⟨w, hw⟩ := h` · context: `h : ∃ ω, D ω` → `w : Ω`, `hw : D w` -/
example {Ω : Type} (D : Ω → Prop) (G : Prop) (h : ∃ ω, D ω) (hG : ∀ ω, D ω → G) : G := by
  obtain ⟨w, hw⟩ := h
  exact hG w hw

/-! ### R15. `Or.inr ⟨w, ?_⟩` · goal `C ∨ ∃ ω, D ω` → goal `D w` (right side, witness `w`) -/
example {Ω : Type} (C : Prop) (D : Ω → Prop) (w : Ω) (hw : D w) : C ∨ ∃ ω, D ω := by
  refine Or.inr ⟨w, ?_⟩
  exact hw

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. The bill of "buy 3 of item `a`, sell 2 of item `b`" -/
example {n : ℕ} (q : Fin n → ℝ) (a b : Fin n) :
    bill q (Pi.single a 3 - Pi.single b 2) = 3 * q a - 2 * q b := by
  simp [bill, Pi.single_apply, sub_mul]

/-! ### W2. What `simp` leaves without R2, and without R4 -/
example {n : ℕ} (q : Fin n → ℝ) (a b : Fin n) :
    bill q (Pi.single a 3 - Pi.single b 2) = 3 * q a - 2 * q b := by
  simp [bill, sub_mul]
  simp [Pi.single_apply]

example {n : ℕ} (q : Fin n → ℝ) (a b : Fin n) :
    bill q (Pi.single a 3 - Pi.single b 2) = 3 * q a - 2 * q b := by
  simp [bill, Pi.single_apply]
  simp [sub_mul]

/-! ### W3. A violated inequality gives a free lunch: R9, R10, R11, R12, R13 -/
example (a b : ℝ) (hN : ∀ k : ℝ, ¬FreeLunch (k * (a - b)) 0) : b ≤ a := by
  by_contra h
  rw [not_le] at h
  apply hN 1
  refine ⟨?_, le_refl 0, Or.inl ?_⟩
  all_goals linarith

end M277Guide
