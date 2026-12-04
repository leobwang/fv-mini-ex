/- Guide for E178 (Quotes in ticks: the spread is the round-trip cost).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (one price level of a book).
Assumed: Lean basics (E001–E033).
-/
import Mathlib

namespace E178Guide

/-- One price level of a book: a price in ticks and the quantity resting there in lots. -/
structure Level where
  px : ℤ
  qty : ℕ

/-- The level's notional value in ticks × lots. -/
def Level.notional (l : Level) : ℤ := (l.qty : ℤ) * l.px

/-! # Part R · Reference entries -/

/-! ## Unfolding definitions -/

/-! ### R1. `unfold D` · goal: the defined name `D` → its body
`unfold D₁ D₂` unfolds several names in one step. A def written `Level.notional` is printed
`l.notional` (dot notation); `unfold` wants the full name `Level.notional`. -/
example (l : Level) (P : ℤ → Prop) (h : P (↑l.qty * l.px)) : P l.notional := by
  unfold Level.notional
  exact h

/-! ### R2. `ring` · closes an identity of commutative rings
It treats anything that is not `+`, `*`, `-`, `^` or a numeral as an unknown: here the field
projections `a.px`, `b.px` and the cast `↑k`. It does not use hypotheses. -/
example (k : ℕ) (a b : Level) : ↑k * a.px - ↑k * b.px = ↑k * (a.px - b.px) := by ring

/-! ## Signs of products -/

/-! ### R3. `neg_lt_zero` · `-a < 0 ↔ 0 < a`; `rw [neg_lt_zero]` -/
example (a : ℤ) (h : 0 < a) : -a < 0 := by
  rw [neg_lt_zero]
  exact h

/-! ### R4. `apply mul_pos` · goal list: `0 < a * b` → `0 < a` and `0 < b`
`mul_pos : 0 < a → 0 < b → 0 < a * b`. The two new goals are named `ha` and `hb`. -/
example (a b : ℤ) (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  apply mul_pos
  exact ha
  exact hb

/-! ### R5. `exact_mod_cast h` · closes a goal that is `h` up to casts
`hn : 0 < n` is about `n : ℕ`; the goal `0 < ↑n` is about the integer `↑n`. Plain `exact hn`
fails; `exact_mod_cast` moves the cast out and then uses `hn`. -/
example (n : ℕ) (hn : 0 < n) : (0 : ℤ) < ↑n := by
  exact_mod_cast hn

/-! ### R6. `sub_pos` · `0 < a - b ↔ b < a`; `rw [sub_pos]` -/
example (a b : ℤ) (h : b < a) : 0 < a - b := by
  rw [sub_pos]
  exact h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. Two levels with the same quantity: the notionals differ by quantity × price gap.
R1 on the name, `rw [h]` to make both quantities the same, then R2. -/
example (a b : Level) (h : b.qty = a.qty) :
    a.notional - b.notional = ↑a.qty * (a.px - b.px) := by
  unfold Level.notional
  rw [h]
  ring

/-! ### W2. A level with a positive price and at least one lot has positive notional: R1, R4,
then R5 on the first goal. -/
example (l : Level) (hp : 0 < l.px) (hq : 0 < l.qty) : 0 < l.notional := by
  unfold Level.notional
  apply mul_pos
  · exact_mod_cast hq
  · exact hp

end E178Guide
