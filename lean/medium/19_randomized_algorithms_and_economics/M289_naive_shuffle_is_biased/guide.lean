/- Guide for M289 (The naive shuffle is biased).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
In the exercise most steps act on a hypothesis: write the same tactic with `at h1` at the end (R3).
Part W: worked combinations on objects that are NOT the exercise's (two coin flips, other numbers).
Assumed: Lean basics.
-/
import Mathlib

namespace M289Guide

/-! # Part R · Reference entries -/

/-! ## From "not equal" to one equation between probabilities -/

/-! ### R1. `intro h` on `≠` · context gains `h : a = b`; goal becomes `False` -/
example {α : Type} (a b : α) (hf : a = b → False) : a ≠ b := by
  intro h
  exact hf h

/-! ### R2. `have h1 := DFunLike.congr_fun h b` · context gains `h1 : p b = q b`; goal unchanged -/
example {β : Type} (p q : PMF β) (b : β) (h : p = q) (G : Prop) (g : p b = q b → G) : G := by
  have h1 := DFunLike.congr_fun h b
  exact g h1

/-! ## A probability as a finite sum -/

/-! ### R3. `rw [d] at h` · context: in `h`, the defined name `d` → its body; goal unchanged -/
noncomputable def coin : PMF Bool := PMF.uniformOfFintype Bool
example (P : PMF Bool → Prop) (G : Prop) (g : P (PMF.uniformOfFintype Bool) → G) (h : P coin) :
    G := by
  rw [coin] at h
  exact g h

/-! ### R4. `rw [PMF.map_apply]` · goal: probability of `b` under `p.map f` → sum over all inputs -/
open Classical in
example {α β : Type} (f : α → β) (p : PMF α) (b : β) (P : ENNReal → Prop)
    (h : P (∑' a, if b = f a then p a else 0)) : P ((p.map f) b) := by
  rw [PMF.map_apply]
  exact h

/-! ### R5. `rw [tsum_fintype]` · goal: infinite sum `∑'` over a finite type → finite sum `∑` -/
example {α : Type} [Fintype α] (f : α → ENNReal) (P : ENNReal → Prop) (h : P (∑ a, f a)) :
    P (∑' a, f a) := by
  rw [tsum_fintype]
  exact h

/-! ### R6. `simp only [PMF.uniformOfFintype_apply]` · goal: uniform probability → `1 / (number of values)`
`simp only`, not `rw`: the probability sits under `∑ a`, where `rw` cannot go. -/
example {α : Type} [Fintype α] [Nonempty α] (P : ENNReal → Prop) (s : α → Prop) [DecidablePred s]
    (h : P (∑ a, if s a then (↑(Fintype.card α))⁻¹ else 0)) :
    P (∑ a, if s a then PMF.uniformOfFintype α a else 0) := by
  simp only [PMF.uniformOfFintype_apply]
  exact h

/-! ## A sum with `if` as a count -/

/-! ### R7. `rw [← Finset.sum_filter]` · goal: sum with `if … else 0` → sum over the elements that satisfy `s` -/
example {α : Type} [Fintype α] (s : α → Prop) [DecidablePred s] (f : α → ENNReal)
    (P : ENNReal → Prop) (h : P (∑ a with s a, f a)) : P (∑ a, if s a then f a else 0) := by
  rw [← Finset.sum_filter]
  exact h

/-! ### R8. `rw [Finset.sum_const]` · goal: sum of a constant → (number of terms) • constant -/
example {α : Type} (S : Finset α) (c : ENNReal) (P : ENNReal → Prop) (h : P (S.card • c)) :
    P (∑ _a ∈ S, c) := by
  rw [Finset.sum_const]
  exact h

/-! ### R9. Count by brute force: `have hc : (Finset.univ.filter fun r => …).card = n := by decide`
· context gains the count; goal unchanged
To find the number, put `#eval (Finset.univ.filter fun r => …).card` on its own line outside the proof. -/
example (P : ℕ → Prop) (h : P 2) :
    P (Finset.univ.filter fun r : Fin 2 → Fin 2 => r 0 = r 1).card := by
  have hc : (Finset.univ.filter fun r : Fin 2 → Fin 2 => r 0 = r 1).card = 2 := by decide
  rw [hc]
  exact h

/-! ## Sizes of finite types -/

/-! ### R10. `rw [Fintype.card_fun]` · goal: number of functions `α → β` → a power -/
example {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] (P : ℕ → Prop)
    (h : P (Fintype.card β ^ Fintype.card α)) : P (Fintype.card (α → β)) := by
  rw [Fintype.card_fun]
  exact h

/-! ### R11. `rw [Fintype.card_perm]` · goal: number of permutations of `α` → a factorial -/
example {α : Type} [Fintype α] [DecidableEq α] (P : ℕ → Prop)
    (h : P (Nat.factorial (Fintype.card α))) : P (Fintype.card (Equiv.Perm α)) := by
  rw [Fintype.card_perm]
  exact h

/-! ### R12. `rw [Fintype.card_fin]` · goal: size of `Fin n` → `n` -/
example (n : ℕ) (P : ℕ → Prop) (h : P n) : P (Fintype.card (Fin n)) := by
  rw [Fintype.card_fin]
  exact h

/-! ## From `ℝ≥0∞` to `ℝ` -/

/-! ### R13. `have h2 := congrArg ENNReal.toReal h1` · context gains the equation in `ℝ`; goal unchanged -/
example (x y : ENNReal) (h1 : x = y) (G : Prop) (g : x.toReal = y.toReal → G) : G := by
  have h2 := congrArg ENNReal.toReal h1
  exact g h2

/-! ### R14. `norm_num at h2` · closes the goal when `h2` is a false equation between numbers
It also moves `toReal` inwards by itself, after rewriting `k • x` as `↑k * x` (second example). The third
example gets `toReal` to the same place by hand, one `rw` at a time, and keeps the `•`. -/
example (G : Prop) (h2 : (3 : ℝ) * 8⁻¹ = 2⁻¹) : G := by
  norm_num at h2

example (k n : ℕ) (P : ℝ → Prop) (h : P (k * (n : ℝ)⁻¹)) : P (k • (n : ENNReal)⁻¹).toReal := by
  norm_num
  exact h

example (k n : ℕ) (P : ℝ → Prop) (h : P (k • (n : ℝ)⁻¹)) : P (k • (n : ENNReal)⁻¹).toReal := by
  rw [ENNReal.toReal_nsmul]
  rw [ENNReal.toReal_inv]
  rw [ENNReal.toReal_natCast]
  exact h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. The probability that two fair coin flips are both `true`, as a count: R4 → R5 → R6 → R7 → R8, R9 -/
example (P : ENNReal → Prop) (h : P (1 • (↑(Fintype.card (Bool × Bool)))⁻¹)) :
    P (((PMF.uniformOfFintype (Bool × Bool)).map fun x => x.1 && x.2) true) := by
  rw [PMF.map_apply]
  rw [tsum_fintype]
  simp only [PMF.uniformOfFintype_apply]
  rw [← Finset.sum_filter]
  rw [Finset.sum_const]
  have hc : (Finset.univ.filter fun x : Bool × Bool => true = (x.1 && x.2)).card = 1 := by decide
  rw [hc]
  exact h

/-! ### W2. Refuting an equation in `ℝ≥0∞`: 3 of 16 is not 1 of 2 (R13 → R14) -/
example (h1 : 3 • (↑(2 ^ 4 : ℕ) : ENNReal)⁻¹ = (↑(Nat.factorial 2))⁻¹) : False := by
  have h2 := congrArg ENNReal.toReal h1
  norm_num at h2

/-! ### W3. Without R13, `norm_num` simplifies the equation in `ℝ≥0∞` but does not refute it -/
example (h1 : 3 • (↑(2 ^ 4 : ℕ) : ENNReal)⁻¹ = (↑(Nat.factorial 2))⁻¹) : False := by
  norm_num at h1
  have h2 := congrArg ENNReal.toReal h1
  norm_num at h2

end M289Guide
