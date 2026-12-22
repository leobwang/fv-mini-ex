/- Guide for M231 (Count to infinity, and poisoned reverse).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Entries that need a concrete function use a shop or a savings account (below), NOT the exercise's network.
Part W: worked combinations on those objects.
Assumed: Lean basics.
-/
import Mathlib

namespace M231Guide

/-- The shop has three items. Only item 2 can be delivered, for a fee of 4. -/
def fee (i : Fin 3) : ℕ∞ := if i.val = 2 then 4 else ⊤

/-- The least you can pay for a delivered item: its fee plus its price. -/
noncomputable def toPay (price : Fin 3 → ℕ∞) : ℕ∞ := Finset.univ.inf (fun i => fee i + price i)

/-- A savings account: every month 1 is added. -/
def save (x : ℕ∞) : ℕ∞ := 1 + x

/-- The balance after `k` months, starting from 5. -/
def balance (k : ℕ) : ℕ∞ := save^[k] 5

/-- A countdown: subtraction on `ℕ` stops at 0. -/
def tick (x : ℕ) : ℕ := x - 1

/-! # Part R · Reference entries -/

/-! ## One round as a formula -/

/-! ### R1. `have h : ∀ x, T x := by …` · context gains a formula that `rw` can use at any `x` -/
example {α : Type} (f g : α → α) (a : α) (P : α → Prop) (hfg : ∀ x, f x = g x) (h' : P (g a)) :
    P (f a) := by
  have h : ∀ x, f x = g x := by
    intro x
    exact hfg x
  rw [h]
  exact h'

/-! ### R2. `simp [Fin.univ_succ]` · goal: a minimum over `Fin 3` → `min` of three values -/
example (f : Fin 3 → ℕ∞) (P : ℕ∞ → Prop) (h : P (min (f 0) (min (f 1) (f 2)))) :
    P (Finset.univ.inf f) := by
  simp [Fin.univ_succ]
  exact h

/-! ### R3. `simp` on `⊤` · goal: `⊤ + a` → `⊤`, and `min ⊤ b` → `b` -/
example (a b : ℕ∞) (P : ℕ∞ → Prop) (h : P b) : P (min (⊤ + a) b) := by
  simp
  exact h

/-! ## Induction on the number of rounds -/

/-! ### R4. `induction k with | zero => … | succ k ih => …` · goal → one goal for 0, one for `k + 1` -/
example (Q : ℕ → Prop) (h0 : Q 0) (hstep : ∀ k, Q k → Q (k + 1)) (k : ℕ) : Q k := by
  induction k
  case zero => exact h0
  case succ k ih => exact hstep k ih

/-! The same with names given at once. This is the form to use in the exercise. -/
example (Q : ℕ → Prop) (h0 : Q 0) (hstep : ∀ k, Q k → Q (k + 1)) (k : ℕ) : Q k := by
  induction k with
  | zero => exact h0
  | succ k ih => exact hstep k ih

/-! ### R5. `decide` · closes a goal in which every value is concrete, `noncomputable` ones included -/
example : toPay ![1, 1, 6] = 10 := by
  decide

example : balance 0 ≠ ⊤ ∧ ((0 : ℕ) : ℕ∞) + 1 ≤ balance 0 := by
  decide

/-! ### R6. `obtain ⟨h1, h2⟩ := h` · context: `h : A ∧ B` → one hypothesis per part -/
example (A B G : Prop) (g : A → B → G) (h : A ∧ B) : G := by
  obtain ⟨h1, h2⟩ := h
  exact g h1 h2

/-! ### R7. `Function.iterate_succ_apply'` · `f^[k + 1] x = f (f^[k] x)`: take off the last application -/
example {α : Type} (f : α → α) (k : ℕ) (x : α) (P : α → Prop) (h : P (f (f^[k] x))) :
    P (f^[k + 1] x) := by
  rw [Function.iterate_succ_apply']
  exact h

example (k : ℕ) (P : ℕ∞ → Prop) (h : P (save (balance k))) : P (balance (k + 1)) := by
  have hs : balance (k + 1) = save (balance k) := Function.iterate_succ_apply' _ _ _
  rw [hs]
  exact h

/-! ### R8. `push_cast` · goal: the cast of a sum → the sum of the casts -/
example (k : ℕ) (P : ℕ∞ → Prop) (h : P ((k : ℕ∞) + 1)) : P ((k + 1 : ℕ) : ℕ∞) := by
  push_cast
  exact h

/-! ## Finite, and at least -/

/-! ### R9. `refine ⟨?_, ?_, ?_, ?_⟩` · goal → four goals -/
example (A B C D : Prop) (ha : A) (hb : B) (hc : C) (hd : D) : A ∧ B ∧ C ∧ D := by
  refine ⟨?_, ?_, ?_, ?_⟩
  exacts [ha, hb, hc, hd]

/-! ### R10. `apply WithTop.add_ne_top.2` · goal: a sum is finite → both parts are finite -/
example (a b : ℕ∞) (ha : a ≠ ⊤) (hb : b ≠ ⊤) : a + b ≠ ⊤ := by
  apply WithTop.add_ne_top.2
  exact ⟨ha, hb⟩

/-! ### R11. `exact ENat.one_ne_top` · closes `1 ≠ ⊤` in `ℕ∞` -/
example : (1 : ℕ∞) ≠ ⊤ := by
  exact ENat.one_ne_top

/-! ### R12. `rw [add_comm]` · goal: swaps the two sides of the first `+` that it finds -/
example (a b x : ℕ∞) (h : b + a ≤ x) : a + b ≤ x := by
  rw [add_comm]
  exact h

/-! ### R13. `gcongr` · goal: `c + a ≤ c + b` → `a ≤ b`, closed at once if `a ≤ b` is a hypothesis -/
example (a b c : ℕ∞) (hab : a ≤ b) : c + a ≤ c + b := by
  gcongr

/-! ## From round 2 on -/

/-! ### R14. `obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk` · context and goal: `k` → `m + n` -/
example (n k : ℕ) (Q : ℕ → Prop) (h : ∀ m, Q (m + n)) (hk : k ≥ n) : Q k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact h m

/-! ### R15. `rw [Function.iterate_add_apply]` · goal: `f^[m + n] x` → `f^[m] (f^[n] x)` -/
example {α : Type} (f : α → α) (m n : ℕ) (x : α) (P : α → Prop) (h : P (f^[m] (f^[n] x))) :
    P (f^[m + n] x) := by
  rw [Function.iterate_add_apply]
  exact h

/-! ### R16. `exact Function.iterate_fixed hf m` · closes `f^[m] x = x`, given `hf : f x = x` -/
example {α : Type} (f : α → α) (x : α) (hf : f x = x) (m : ℕ) : f^[m] x = x := by
  exact Function.iterate_fixed hf m

/-! ### R17. `induction k, hk using Nat.le_induction with` · goal → one goal for `n`, one for `k + 1` -/
example (n : ℕ) (Q : ℕ → Prop) (h0 : Q n) (hstep : ∀ k, n ≤ k → Q k → Q (k + 1)) (k : ℕ)
    (hk : n ≤ k) : Q k := by
  induction k, hk using Nat.le_induction
  case base => exact h0
  case succ k hk ih => exact hstep k hk ih

/-! The same with names given at once. -/
example (n : ℕ) (Q : ℕ → Prop) (h0 : Q n) (hstep : ∀ k, n ≤ k → Q k → Q (k + 1)) (k : ℕ)
    (hk : n ≤ k) : Q k := by
  induction k, hk using Nat.le_induction with
  | base => exact h0
  | succ k hk ih => exact hstep k hk ih

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A minimum with one finite offer: R2 and R3 in one `simp` -/
example (price : Fin 3 → ℕ∞) : toPay price = 4 + price 2 := by
  simp [toPay, fee, Fin.univ_succ]

/-! The same in two steps: first list `Fin 3`, then open `fee`. -/
example (price : Fin 3 → ℕ∞) : toPay price = 4 + price 2 := by
  simp [toPay, Fin.univ_succ]
  simp [fee]

/-! ### W2. The balance stays finite and grows. First one more month: R7, R1, R8–R13 -/
example (k : ℕ) (h : ∀ x, save x = 1 + x) (ht : balance k ≠ ⊤) (hl : (k : ℕ∞) ≤ balance k) :
    balance (k + 1) ≠ ⊤ ∧ ((k + 1 : ℕ) : ℕ∞) ≤ balance (k + 1) := by
  have hs : balance (k + 1) = save (balance k) := Function.iterate_succ_apply' _ _ _
  rw [hs, h]
  push_cast
  refine ⟨?_, ?_⟩
  exact WithTop.add_ne_top.2 ⟨ENat.one_ne_top, ht⟩
  rw [add_comm]
  gcongr

/-! Then the whole induction: R1, R4, R5 for month 0, R6, and the same step as above. -/
example (k : ℕ) : balance k ≠ ⊤ ∧ (k : ℕ∞) ≤ balance k := by
  have h : ∀ x, save x = 1 + x := by
    intro x
    simp [save]
  induction k with
  | zero => decide
  | succ k ih =>
    obtain ⟨ht, hl⟩ := ih
    have hs : balance (k + 1) = save (balance k) := Function.iterate_succ_apply' _ _ _
    rw [hs, h]
    push_cast
    refine ⟨?_, ?_⟩
    · exact WithTop.add_ne_top.2 ⟨ENat.one_ne_top, ht⟩
    · rw [add_comm]
      gcongr

/-! ### W3. A countdown from 4 is 0 from step 4 on: R5, R14, R15, R16 -/
example (k : ℕ) (hk : k ≥ 4) : tick^[k] 4 = 0 := by
  have h4 : tick^[4] 4 = 0 := by decide
  have hf : tick 0 = 0 := by decide
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Function.iterate_add_apply]
  rw [h4]
  exact Function.iterate_fixed hf m

end M231Guide
