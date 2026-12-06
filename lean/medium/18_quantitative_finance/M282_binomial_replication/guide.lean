/- Guide for M282 (Replicating a claim in the binomial model).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
The guide's own objects, which are NOT the exercise's:
  `Stall`              a stall with two items: `tag i` is item `i`'s price today, `worth i w` its
                       worth tomorrow in weather `w : Bool` (`true` = rain);
  `rainStall p a b`    water (price 1, worth 1 in any weather) and umbrellas (price `p`, worth `a`
                       if it rains, `b` if not);
  `basket s k w`       what `k i` units of each item `i` are worth tomorrow in weather `w`;
  `Bargain c v`        a deal that costs `c` now and pays `v` later is free money.
Part W: worked combinations on these objects.
Assumed: Lean basics (E001–E033), E155 (`q`, `field_simp` with a nonzero denominator), and M277
(the market block of topic 18 and the "build an arbitrage" contradiction).
-/
import Mathlib

namespace M282Guide

/-- A stall with two items: item `i` costs `tag i` today and is worth `worth i w` tomorrow in
weather `w` (`true` = rain). -/
structure Stall where
  tag : Fin 2 → ℝ
  worth : Fin 2 → Bool → ℝ

/-- Water (item 0: price 1, worth 1 in any weather) and umbrellas (item 1: price `p`, worth `a`
if it rains, `b` if not). -/
def rainStall (p a b : ℝ) : Stall where
  tag := ![1, p]
  worth := ![fun _ => 1, fun w => if w then a else b]

/-- What the basket with `k i` units of each item `i` is worth tomorrow in weather `w`. -/
def basket (s : Stall) (k : Fin 2 → ℝ) (w : Bool) : ℝ := ∑ i, k i * s.worth i w

/-- A deal that costs `c` now and pays `v` later is a bargain: it never costs anything, never
pays a negative amount, and is strictly good in one of the two. -/
def Bargain (c v : ℝ) : Prop := c ≤ 0 ∧ 0 ≤ v ∧ (c < 0 ∨ 0 < v)

/-! # Part R · Reference entries -/

/-! ## Reading off a two-asset market -/

/-! ### R1. `Fin.sum_univ_two` · goal: a sum over `Fin 2` → its two terms
`simp` applies it by itself. -/
example (f : Fin 2 → ℝ) (P : ℝ → Prop) (h : P (f 0 + f 1)) : P (∑ i, f i) := by
  rw [Fin.sum_univ_two]
  exact h

/-! ### R2. `Matrix.cons_val_zero`, `Matrix.cons_val_one` · goal: `![a, b] 0` → `a`, `![a, b] 1` → `b`
`![a, b] : Fin 2 → ℝ` is the vector with entries `a` and `b`. `simp` applies both by itself. -/
example (a b : ℝ) (P : ℝ → Prop) (h : P (a + b)) : P (![a, b] 0 + ![a, b] 1) := by
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  exact h

/-! ### R3. `simp [d]` · goal: a field of a `def` built with `where` → that field's value
`simp` does not look inside `rainStall` unless you name it. -/
example (p a b : ℝ) (P : ℝ → Prop) (h : P p) : P ((rainStall p a b).tag 1) := by
  simp [rainStall]
  exact h

/-! ### R4. `cases b` · goal list: a goal about `b : Bool` → one goal for `false`, one for `true` -/
example (Q : Bool → Prop) (h0 : Q false) (h1 : Q true) (b : Bool) : Q b := by
  cases b
  exacts [h0, h1]

/-! ## Nonzero denominators -/

/-! ### R5. `h.ne'` · from `h : a < b`, the term `h.ne'` proves `b ≠ a`
So `hS0.ne' : S0 ≠ 0` when `hS0 : 0 < S0`, and `hdu.ne' : u ≠ d` when `hdu : d < u`. -/
example (a b : ℝ) (h : a < b) : b ≠ a := by
  exact h.ne'

/-! ### R6. `sub_ne_zero` · goal: `a - b ≠ 0` → `a ≠ b`
`sub_ne_zero : a - b ≠ 0 ↔ a ≠ b`; as a term, `sub_ne_zero.2 h : a - b ≠ 0` from `h : a ≠ b`. -/
example (a b : ℝ) (h : a ≠ b) : a - b ≠ 0 := by
  rw [sub_ne_zero]
  exact h

/-! ### R7. `linarith` · closes `x ≠ y` when `x = y` contradicts linear hypotheses -/
example (a x : ℝ) (h : a < x) : x - a ≠ 0 := by
  linarith

/-! ## Exactly one -/

/-! ### R8. `refine ⟨x, ?_, ?_⟩` · goal `∃! y, P y` → goals `P x` and `∀ y, P y → y = x`
`∃! y, P y` means: some `y` has `P y`, and every `y'` with `P y'` equals it. -/
example {α : Type} (P : α → Prop) (x : α) (hx : P x) (hu : ∀ y, P y → y = x) : ∃! y, P y := by
  refine ⟨x, ?_, ?_⟩
  exacts [hx, hu]

/-! ### R9. `funext i`, then `fin_cases i`, then `simp` · goal `f = ![a, b]` → `f 0 = a` and `f 1 = b`
Two functions on `Fin 2` are equal when their two entries are. `fin_cases` prints the indices as
`(fun i => i) ⟨0, ⋯⟩`; `simp` turns them back into `0` and `1` and reads off `![a, b]` (R2). -/
example (f : Fin 2 → ℝ) (a b : ℝ) (h0 : f 0 = a) (h1 : f 1 = b) : f = ![a, b] := by
  funext i
  fin_cases i
  all_goals simp
  exacts [h0, h1]

/-! ### R10. `field_simp` · goal with divisions → the same equation with the denominators multiplied out
It clears a denominator only when it can see that it is nonzero: put `hb : b ≠ 0` in the
context first (R5–R7). -/
example (a b x : ℝ) (hb : b ≠ 0) (h : x * b = a) : x = a / b := by
  field_simp
  exact h

/-! ### R11. `linear_combination e` · closes an equation that is a linear combination `e` of hypotheses
`linear_combination c₁ * h₁ - c₂ * h₂` checks with `ring` that goal minus `c₁ * h₁ - c₂ * h₂` is
`0 = 0` (sides subtracted). The coefficients may be any expressions, not only numbers. -/
example (x y a b : ℝ) (h₁ : x + y = a) (h₂ : x - y = b) : 2 * x = a + b := by
  linear_combination h₁ + h₂

/-! ## Using an earlier theorem; three assets -/

/-! ### R12. `obtain ⟨x, hx, -⟩ := h` · context: `h : ∃! x, P x` → `x`, `hx : P x`
The `-` throws away the uniqueness part. -/
example {α : Type} (P : α → Prop) (G : Prop) (h : ∃! x, P x) (hG : ∀ x, P x → G) : G := by
  obtain ⟨x, hx, -⟩ := h
  exact hG x hx

/-! ### R13. `Fin.sum_univ_three` · goal: a sum over `Fin 3` → its three terms
Unlike R1, `simp` does **not** apply it by itself: name it. -/
example (f : Fin 3 → ℝ) (P : ℝ → Prop) (h : P (f 0 + f 1 + f 2)) : P (∑ i, f i) := by
  rw [Fin.sum_univ_three]
  exact h

/-! ## Two inequalities, each by contradiction -/

/-! ### R14. `apply le_antisymm` · goal `a = b` → goals `a ≤ b` and `b ≤ a` -/
example (a b : ℝ) (h₁ : a ≤ b) (h₂ : b ≤ a) : a = b := by
  apply le_antisymm
  exacts [h₁, h₂]

/-! ### R15. `by_contra h` · goal `G` → context gains `h : ¬G`, goal `False` -/
example (G : Prop) (hG : ¬¬G) : G := by
  by_contra h
  exact hG h

/-! ### R16. `rw [not_le] at h` · context: `h : ¬a ≤ b` → `h : b < a` -/
example (a b : ℝ) (h : ¬a ≤ b) : b < a := by
  rw [not_le] at h
  exact h

/-! ### R17. `apply hN x` · goal `False` → goal `A x`, when `hN : ∀ x, ¬A x`
This works when `hN`'s type is a `def` that unfolds to `∀ x, ¬A x`, such as `NoArbitrage`. -/
example {α : Type} (A : α → Prop) (hN : ∀ x, ¬A x) (x : α) (hx : A x) : False := by
  apply hN x
  exact hx

/-! ### R18. `refine ⟨?_, fun ω => ?_, Or.inl ?_⟩` · goal `A ∧ (∀ ω, B ω) ∧ (C ∨ D)` → three goals
`refine` sees through a `def` whose body is such a conjunction, such as `IsArbitrage`. -/
example {Ω : Type} (A C D : Prop) (B : Ω → Prop) (ha : A) (hb : ∀ ω, B ω) (hc : C) :
    A ∧ (∀ ω, B ω) ∧ (C ∨ D) := by
  refine ⟨?_, fun ω => ?_, Or.inl ?_⟩
  exacts [ha, hb ω, hc]

/-! ### R19. `linarith` · closes a linear `<`, `≤`, `=` goal from the hypotheses -/
example (a b c : ℝ) (h : a < b) (hc : c = b - a) : 0 < c := by
  linarith

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. What a basket of the rain stall is worth if it rains: R1, R2, R3 -/
example (p a b : ℝ) (k : Fin 2 → ℝ) : basket (rainStall p a b) k true = k 0 + k 1 * a := by
  simp [basket, rainStall]

/-! Without `rainStall`, `simp` cannot read the stall's fields: -/
example (p a b : ℝ) (k : Fin 2 → ℝ) : basket (rainStall p a b) k true = k 0 + k 1 * a := by
  simp [basket]
  simp [rainStall]

/-! ### W2. A 2×2 linear system with exactly one solution: R8, R9, R10, R11 -/
example (a b s : ℝ) (hs : s ≠ 0) :
    ∃! x : Fin 2 → ℝ, x 0 + x 1 = a ∧ s * x 1 = b := by
  refine ⟨![a - b / s, b / s], ?_, ?_⟩
  · simp
    field_simp
  · intro x hx
    obtain ⟨h₁, h₂⟩ := hx
    funext i
    fin_cases i
    · simp
      field_simp
      linear_combination s * h₁ - h₂
    · simp
      field_simp
      linear_combination h₂

/-! ### W3. Both ways round a mispricing gives a bargain: R14–R19 -/
example (a b : ℝ) (hN : ∀ k : ℝ, ¬Bargain (k * (a - b)) 0) : a = b := by
  apply le_antisymm
  · by_contra h
    rw [not_le] at h
    apply hN (-1)
    refine ⟨?_, le_refl 0, Or.inl ?_⟩
    all_goals linarith
  · by_contra h
    rw [not_le] at h
    apply hN 1
    refine ⟨?_, le_refl 0, Or.inl ?_⟩
    all_goals linarith

end M282Guide
