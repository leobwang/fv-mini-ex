/- Guide for M278 (Put-call parity from no-arbitrage).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. (It is
not the put price of the exercise.) A hypothesis `h` in an entry is only there to finish the
example; it shows what the goal became.
The guide's own objects, which are NOT the exercise's:
  `lift x`, `sink x`  the floored amounts `max (x + 1) 1` and `max (1 - x) 1`;
  `Shop`, `till`      a shop with four items at prices `tag 0 … tag 3`, and the till total for a
                      basket `w` (`w x` units of item `x`; negative = returned);
  `corner a b`        a shop whose four items cost `2, a, b, 1`;
  `w t`               a family of baskets, named with `let` inside an example;
  `Windfall c v`      a deal that costs `c` now and pays `v` later is free money.
Part W: worked combinations on these objects.
Assumed: Lean basics (E001–E033), E154 (call and put payoffs, `le_total`, `max_eq_left`), E156
(the one-period market of topic 18) and M277 (building an arbitrage by contradiction).
-/
import Mathlib

namespace M278Guide

/-- `max (x + 1) 1`: `x + 1`, but never below 1. -/
def lift (x : ℝ) : ℝ := max (x + 1) 1

/-- `max (1 - x) 1`: `1 - x`, but never below 1. -/
def sink (x : ℝ) : ℝ := max (1 - x) 1

/-- A shop with four items; item `x` has price tag `tag x`. -/
structure Shop where
  tag : Fin 4 → ℝ

/-- The till total for a basket with `w x` units of each item `x` (negative: returned). -/
def till (sh : Shop) (w : Fin 4 → ℝ) : ℝ := ∑ x, w x * sh.tag x

/-- A shop whose four items cost `2`, `a`, `b` and `1`. -/
def corner (a b : ℝ) : Shop where
  tag := ![2, a, b, 1]

/-- A deal that costs `c` now and pays `v` later is a windfall: it never costs anything, never
pays a negative amount, and is strictly good in one of the two. -/
def Windfall (c v : ℝ) : Prop := c ≤ 0 ∧ 0 ≤ v ∧ (c < 0 ∨ 0 < v)

/-! # Part R · Reference entries -/

/-! ## Facts to prove first -/

/-! ### R1. `linarith` · closes a goal `a ≠ b` that follows from a strict inequality -/
example (a : ℝ) (ha : -1 < a) : 1 + a ≠ 0 := by
  linarith

/-! ### R2. `intro x y` · goal `∀ x y, Q x y` → context gains `x`, `y`, goal `Q x y` -/
example {α β : Type} (Q : α → β → Prop) (h : ∀ x y, Q x y) : ∀ x y, Q x y := by
  intro x y
  exact h x y

/-! ## Removing a `max` (as in E154) -/

/-! ### R3. `unfold f g` · goal: the names `f`, `g` applied to arguments → their bodies -/
example (x : ℝ) (P : ℝ → Prop) (h : P (max (x + 1) 1 - max (1 - x) 1)) :
    P (lift x - sink x) := by
  unfold lift sink
  exact h

/-! ### R4. `rcases le_total a b with h | h` · goal list: one goal with `h : a ≤ b`, one with
`h : b ≤ a` -/
example (a b : ℝ) (G : Prop) (h1 : a ≤ b → G) (h2 : b ≤ a → G) : G := by
  rcases le_total a b with h | h
  · exact h1 h
  · exact h2 h

/-! ### R5. `rw [max_eq_left (by linarith)]` · goal: `max a b` → `a`
`max_eq_left : b ≤ a → max a b = a`. `(by linarith)` proves the side condition `b ≤ a`. -/
example (a b : ℝ) (hab : b < a) (P : ℝ → Prop) (h : P a) : P (max a b) := by
  rw [max_eq_left (by linarith)]
  exact h

/-! ### R6. `rw [max_eq_right (by linarith)]` · goal: `max a b` → `b`
`max_eq_right : a ≤ b → max a b = b`. -/
example (a b : ℝ) (hab : a < b) (P : ℝ → Prop) (h : P b) : P (max a b) := by
  rw [max_eq_right (by linarith)]
  exact h

/-! ## Cost and value of a four-asset portfolio -/

/-! ### R7. `let g : α → β := fun x => e` · context gains `g` together with its body; goal unchanged
`simp` does not look inside `g` unless you name it: `simp [g]` (W2). -/
example (a : ℝ) (P : ℝ → Prop) (h : P (2 * a + 1)) : P (2 * a + 1) := by
  let g : ℝ → ℝ := fun x => 2 * x + 1
  exact h

/-! ### R8. `Fin.sum_univ_four` · goal: a sum over `Fin 4` → its four terms -/
example (f : Fin 4 → ℝ) (P : ℝ → Prop) (h : P (f 0 + f 1 + f 2 + f 3)) : P (∑ i, f i) := by
  rw [Fin.sum_univ_four]
  exact h

/-! ### R9. `simp [mk]` · goal: a field of a structure built by `mk`, at index `2` → that entry
`simp` unfolds `mk`, reads the field, and evaluates `![…] 2` (lemmas `Matrix.cons_val…`). -/
example (a b : ℝ) (P : ℝ → Prop) (h : P b) : P ((corner a b).tag 2) := by
  simp [corner]
  exact h

/-! ### R10. `field_simp` · goal: cancels `a / b * b`, when `hb : b ≠ 0` is in the context -/
example (a b t x : ℝ) (hb : b ≠ 0) (h : t * (a + -x) = 0) : t * (a / b) * b + -(t * x) = 0 := by
  field_simp
  exact h

/-! ### R11. `linear_combination e` · closes `lhs = rhs` when `lhs - rhs` equals `e`'s
`left - right` up to `ring`
Here `t * h` is the equation `h` multiplied by `t` on both sides. -/
example (t a b : ℝ) (h : a - b = 1) : t * (a - b - 1) = 0 := by
  linear_combination t * h

/-! ## Contradiction: building an arbitrage (as in M277) -/

/-! ### R12. `by_contra h` · goal `G` → context gains `h : ¬G`, goal `False` -/
example (G : Prop) (hG : ¬¬G) : G := by
  by_contra h
  exact hG h

/-! ### R13. `rw [not_le] at h` · context: `h : ¬a ≤ b` → `h : b < a` -/
example (a b : ℝ) (h : ¬a ≤ b) : b < a := by
  rw [not_le] at h
  exact h

/-! ### R14. `apply hN x` · goal `False` → goal `A x`, when `hN : ∀ x, ¬A x`
This works when `hN`'s type is a `def` that unfolds to `∀ x, ¬A x`, too. -/
example {α : Type} (A : α → Prop) (hN : ∀ x, ¬A x) (x : α) (hx : A x) : False := by
  apply hN x
  exact hx

/-! ### R15. `refine ⟨?_, fun ω => ?_, Or.inl ?_⟩` · goal `A ∧ (∀ ω, B ω) ∧ (C ∨ D)` → three goals
`refine` sees through a `def` whose body is such a conjunction. -/
example {Ω : Type} (A C D : Prop) (B : Ω → Prop) (ha : A) (hb : ∀ ω, B ω) (hc : C) :
    A ∧ (∀ ω, B ω) ∧ (C ∨ D) := by
  refine ⟨?_, fun ω => ?_, Or.inl ?_⟩
  exacts [ha, hb ω, hc]

/-! ### R16. `linarith [h 1, h 2]` · closes a linear goal, using two instances of a `∀` -/
example (g : ℝ → ℝ) (h : ∀ k, g k ≤ k) (c : ℝ) (hc : c ≤ g 1 + g 2) : c ≤ 3 := by
  linarith [h 1, h 2]

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. `lift x - sink x = x`: R2, R3, R4, R5, R6 -/
example : ∀ x, lift x - sink x = x := by
  intro x
  unfold lift sink
  rcases le_total 0 x with h | h
  · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
    ring
  · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
    ring

/-! ### W2. The till total of a family of baskets at `corner a b`: R7, R8, R9, then `ring`
`show` only restates the goal with the named basket `w t` (it is the same goal once `w` is
unfolded), as in the exercise, whose `hcost` is stated with `θ s`. -/
example (a b t : ℝ) : till (corner a b) ![t, -t, 2 * t, t] = t * (3 - a + 2 * b) := by
  let w : ℝ → Fin 4 → ℝ := fun t => ![t, -t, 2 * t, t]
  show till (corner a b) (w t) = t * (3 - a + 2 * b)
  simp [w, till, corner, Fin.sum_univ_four]
  ring

/-! What `simp` leaves without the basket's name `w`, without R8, and without the shop's name -/
example (a b t : ℝ) : till (corner a b) ![t, -t, 2 * t, t] = t * (3 - a + 2 * b) := by
  let w : ℝ → Fin 4 → ℝ := fun t => ![t, -t, 2 * t, t]
  show till (corner a b) (w t) = t * (3 - a + 2 * b)
  simp [till, corner, Fin.sum_univ_four]
  simp [w]
  ring

example (a b t : ℝ) : till (corner a b) ![t, -t, 2 * t, t] = t * (3 - a + 2 * b) := by
  simp [till, corner]
  simp [Fin.sum_univ_four]
  ring

example (a b t : ℝ) : till (corner a b) ![t, -t, 2 * t, t] = t * (3 - a + 2 * b) := by
  simp [till, Fin.sum_univ_four]
  simp [corner]
  ring

/-! ### W3. A division that cancels, then an equation times `t`: R10, R11 -/
example (a b t f g : ℝ) (hb : b ≠ 0) (hfg : f - g = a) : t * (a / b) * b - t * f + t * g = 0 := by
  field_simp
  linear_combination (-t) * hfg

/-! ### W4. A family of deals, used at `k = 1` and `k = -1`: R12–R16
First, for every `k`, the deal `k * x` is not a windfall unless `0 ≤ k * x`. -/
example (x : ℝ) (hN : ∀ k : ℝ, ¬Windfall (k * x) 0) (k : ℝ) : 0 ≤ k * x := by
  by_contra h
  rw [not_le] at h
  apply hN k
  refine ⟨?_, le_refl 0, Or.inl ?_⟩
  all_goals linarith

/-! Then the fact at `k = 1` and at `k = -1` pins `x` down. -/
example (x : ℝ) (key : ∀ k : ℝ, 0 ≤ k * x) : x = 0 := by
  linarith [key 1, key (-1)]

end M278Guide
