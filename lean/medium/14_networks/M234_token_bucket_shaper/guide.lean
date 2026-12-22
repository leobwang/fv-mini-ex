/- Guide for M234 (A token-bucket shaper's output conforms to (b, r)).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (a cookie jar, a sum with bounded terms).
Assumed: Lean basics.
-/
import Mathlib

namespace M234Guide

/-! # Part R · Reference entries -/

/-! ## The level bound -/

/-! ### R1. `have h : ∀ x, T x := by …` · context gains `h`; goal unchanged -/
example (T : ℕ → Prop) (G : Prop) (t : ∀ x, T x) (g : (∀ x, T x) → G) : G := by
  have h : ∀ x, T x := by
    intro x
    exact t x
  exact g h

/-! ### R2. `cases t with` · goal → one goal for `0`, one for `t + 1` (no induction hypothesis)
`rename_i t` only gives the new number a name, so that the infoview shows it. -/
example (Q : ℕ → Prop) (h0 : Q 0) (h1 : ∀ n, Q (n + 1)) (t : ℕ) : Q t := by
  cases t
  · exact h0
  rename_i t
  exact h1 t

/-! The same with names given at once. This is the form to use in the exercise. -/
example (Q : ℕ → Prop) (h0 : Q 0) (h1 : ∀ n, Q (n + 1)) (t : ℕ) : Q t := by
  cases t with
  | zero => exact h0
  | succ t => exact h1 t

/-- A cookie jar: `n` cookies at the start; on day `t`, `ate t` cookies are eaten. -/
def jar (n : ℕ) (ate : ℕ → ℕ) : ℕ → ℕ
  | 0 => n
  | t + 1 => jar n ate t - ate t

/-! ### R3. `exact le_rfl` · closes `a ≤ a`, also when one side only computes to the other -/
example (a : ℕ) : a ≤ a := by
  exact le_rfl

example (n : ℕ) (ate : ℕ → ℕ) : jar n ate 0 ≤ n := by
  exact le_rfl

/-! ### R4. `rw [f]` for a recursive `f` · goal: `f (t + 1)` → the body of that case -/
example (n : ℕ) (ate : ℕ → ℕ) (t : ℕ) (P : ℕ → Prop) (h : P (jar n ate t - ate t)) :
    P (jar n ate (t + 1)) := by
  rw [jar]
  exact h

/-! ### R5. `Nat.min_le_left` · closes `min a b ≤ a` -/
example (a b : ℕ) : min a b ≤ a := by
  exact Nat.min_le_left _ _

/-! ## Induction that starts at `s` -/

/-! ### R6. `induction t, hst using Nat.le_induction with` · goal → `t = s`, and the step `t → t + 1`
`rename_i t hst ih` only names the new variable and facts, so that the infoview shows them. -/
example (Q : ℕ → Prop) (s t : ℕ) (hst : s ≤ t) (h0 : Q s) (h1 : ∀ n, s ≤ n → Q n → Q (n + 1)) :
    Q t := by
  induction t, hst using Nat.le_induction
  · exact h0
  rename_i t hst ih
  exact h1 t hst ih

/-! The same with names given at once. This is the form to use in the exercise. -/
example (Q : ℕ → Prop) (s t : ℕ) (hst : s ≤ t) (h0 : Q s) (h1 : ∀ n, s ≤ n → Q n → Q (n + 1)) :
    Q t := by
  induction t, hst using Nat.le_induction with
  | base => exact h0
  | succ t hst ih => exact h1 t hst ih

/-! ### R7. `Finset.Ico_self`, `Finset.sum_empty`, `Nat.sub_self` · goal: the empty window (`simp` does it) -/
example (f : ℕ → ℕ) (s : ℕ) (P : ℕ → Prop) (h : P 0) : P (∑ i ∈ Finset.Ico s s, f i) := by
  rw [Finset.Ico_self]
  rw [Finset.sum_empty]
  exact h

example (f : ℕ → ℕ) (s a c : ℕ) : ∑ i ∈ Finset.Ico s s, f i + a ≤ a + c * (s - s) := by
  simp

/-! ### R8. `Finset.sum_Ico_succ_top` · goal: the last term of the sum is split off -/
example (f : ℕ → ℕ) (s t : ℕ) (hst : s ≤ t) (P : ℕ → Prop)
    (h : P (∑ i ∈ Finset.Ico s t, f i + f t)) : P (∑ i ∈ Finset.Ico s (t + 1), f i) := by
  rw [Finset.sum_Ico_succ_top hst]
  exact h

/-! ## The window length -/

/-! ### R9. `Nat.sub_add_comm` · goal: `t + 1 - s` → `t - s + 1`, given `s ≤ t` -/
example (s t : ℕ) (hst : s ≤ t) (P : ℕ → Prop) (h : P (t - s + 1)) : P (t + 1 - s) := by
  rw [Nat.sub_add_comm hst]
  exact h

/-! ### R10. `Nat.mul_add_one` · goal: `c * (n + 1)` → `c * n + c` -/
example (c n : ℕ) (P : ℕ → Prop) (h : P (c * n + c)) : P (c * (n + 1)) := by
  rw [Nat.mul_add_one]
  exact h

/-! ## Closing -/

/-! ### R11. `have hu := h a` · context gains the case `a` of a `∀` fact; goal unchanged -/
example (T : ℕ → Prop) (G : Prop) (h : ∀ x, T x) (a : ℕ) (g : T a → G) : G := by
  have hu := h a
  exact g hu

/-! ### R12. `omega` · closes linear facts over `ℕ`, with `-` and `min`
Anything else (a sum, a function value, a product of two variables) counts as one unknown number. -/
example (x u a c : ℕ) (hu : u ≤ x) : u + min c (x - u + a) ≤ x + a := by
  omega

example (f : ℕ → ℕ) (c n a : ℕ) (h : f a ≤ c * n) : f a + c ≤ c * n + c := by
  omega

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A stronger claim that counts what is left
From day `s` on, nobody can eat more than the jar held on day `s`. For the induction, also count the
cookies left on day `t`. First the step on its own: R8, R4, R11, R12. -/
example (n : ℕ) (ate : ℕ → ℕ) (h : ∀ t, ate t ≤ jar n ate t) (s t : ℕ) (hst : s ≤ t)
    (ih : ∑ i ∈ Finset.Ico s t, ate i + jar n ate t ≤ jar n ate s) :
    ∑ i ∈ Finset.Ico s (t + 1), ate i + jar n ate (t + 1) ≤ jar n ate s := by
  rw [Finset.sum_Ico_succ_top hst]
  rw [jar]
  have hu := h t
  omega

/-! Then the whole proof: `key` by induction (R6, R7, and the same step), and the claim from `key`. -/
example (n : ℕ) (ate : ℕ → ℕ) (h : ∀ t, ate t ≤ jar n ate t) (s t : ℕ) (hst : s ≤ t) :
    ∑ i ∈ Finset.Ico s t, ate i ≤ jar n ate s := by
  have key : ∑ i ∈ Finset.Ico s t, ate i + jar n ate t ≤ jar n ate s := by
    induction t, hst using Nat.le_induction with
    | base => simp
    | succ t hst ih =>
      rw [Finset.sum_Ico_succ_top hst, jar]
      have hu := h t
      omega
  omega

/-! ### W2. A bound that grows with the length of the window
First the step on its own: R8, R9, R10, R11, R12. -/
example (f : ℕ → ℕ) (c : ℕ) (h : ∀ i, f i ≤ c) (s t : ℕ) (hst : s ≤ t)
    (ih : ∑ i ∈ Finset.Ico s t, f i ≤ c * (t - s)) :
    ∑ i ∈ Finset.Ico s (t + 1), f i ≤ c * (t + 1 - s) := by
  rw [Finset.sum_Ico_succ_top hst]
  rw [Nat.sub_add_comm hst]
  rw [Nat.mul_add_one]
  have hu := h t
  omega

/-! Then the whole induction: R6, R7, and the same step. -/
example (f : ℕ → ℕ) (c : ℕ) (h : ∀ i, f i ≤ c) (s t : ℕ) (hst : s ≤ t) :
    ∑ i ∈ Finset.Ico s t, f i ≤ c * (t - s) := by
  induction t, hst using Nat.le_induction with
  | base => simp
  | succ t hst ih =>
    rw [Finset.sum_Ico_succ_top hst, Nat.sub_add_comm hst, Nat.mul_add_one]
    have hu := h t
    omega

end M234Guide
