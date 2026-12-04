/- Guide for E179 (Trading at the mark does not change marked wealth).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (a two-field record `Pt`, a
cast of a difference, a generic change formula).
Assumed: Lean basics (E001–E033).
-/
import Mathlib

namespace E179Guide

/-! # Part R · Reference entries -/

/-! ## Unfolding definitions over a structure -/

/-- A record with a rational field and an integer field (not the exercise's `Account`). -/
structure Pt where
  x : ℚ
  n : ℤ

/-- Move `k` units from the integer field to the rational field. -/
def Pt.shift (p : Pt) (k : ℤ) : Pt := ⟨p.x + k, p.n - k⟩

/-- Both fields added up, as a rational number. -/
def total (p : Pt) : ℚ := p.x + p.n

/-! ### R1. `simp only [total, Pt.shift]` · goal: defined names → their bodies, field projections reduced
`simp only [d₁, d₂]` replaces each defined name by its body. When a body builds a record
`⟨u, v⟩` and the goal then reads one field of it, `{ x := u, n := v }.x`, `simp only` also reduces
that to `u`. -/
example (p : Pt) (k : ℤ) (P : ℚ → Prop) (h : P (p.x + ↑k + ↑(p.n - k))) :
    P (total (p.shift k)) := by
  simp only [total, Pt.shift]
  exact h

/-! ## Casts from ℤ to ℚ -/

/-! ### R2. `push_cast` · goal: `↑(a + b)` → `↑a + ↑b` (also `-`, `*`, numerals)
`↑a` is the integer `a` cast to `ℚ` (`Int.cast`). `push_cast` moves casts inward, towards the
variables, with lemmas such as `Int.cast_add : ↑(a + b) = ↑a + ↑b` and `Int.cast_sub`. -/
example (a b : ℤ) (P : ℚ → Prop) (h : P (↑a + ↑b)) : P (↑(a + b)) := by
  push_cast
  exact h

/-! ## Simplifying `w + q * (m - m)` -/

/-! ### R3. `rw [sub_self]` · goal: `a - a` → `0`
`sub_self : a - a = 0` (in any additive group: `ℤ`, `ℚ`, `ℝ`). -/
example {α : Type} [AddGroup α] (a : α) (P : α → Prop) (h : P 0) : P (a - a) := by
  rw [sub_self]
  exact h

/-! ### R4. `rw [mul_zero]` · goal: `a * 0` → `0`
`mul_zero : a * 0 = 0` (`ℕ`, `ℤ`, `ℚ`, `ℝ`; for `0 * a` the lemma is `zero_mul`). -/
example (a : ℚ) (P : ℚ → Prop) (h : P 0) : P (a * 0) := by
  rw [mul_zero]
  exact h

/-! ### R5. `rw [add_zero]` · goal: `a + 0` → `a`
`add_zero : a + 0 = a`. If the goal becomes `t = t`, `rw` closes it by itself (it tries `rfl`). -/
example (a : ℚ) (P : ℚ → Prop) (h : P a) : P (a + 0) := by
  rw [add_zero]
  exact h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. `shift` keeps `total`: R1, R2, then `ring` -/
example (p : Pt) (k : ℤ) : total (p.shift k) = total p := by
  simp only [total, Pt.shift]
  push_cast
  ring

/-! ### W2. A change formula at a point where the change vanishes: `rw [h]`, then R3, R4, R5 -/
example (g : ℚ → ℚ → ℚ) (c d : ℚ) (h : ∀ y z, g y z = c + d * (y - z)) (y : ℚ) :
    g y y = c := by
  rw [h]
  rw [sub_self]
  rw [mul_zero]
  rw [add_zero]

end E179Guide
