/- Guide for E156 (Spot an arbitrage).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (a guide-only payoff table `pay`,
a predicate on `ℕ`).
Assumed: Lean basics (E001–E033).
-/
import Mathlib

namespace E156Guide

/-! # Part R · Reference entries -/

/-! ## Splitting a definition into goals -/

/-- A guide-only predicate (not the exercise's `IsArbitrage`). -/
def Both (A B : Prop) : Prop := A ∧ B

/-! ### R1. `unfold Both` · goal: a defined predicate → its body
Optional before `refine`, which sees through the definition by itself; it shows what to prove. -/
example (A B : Prop) (h : A ∧ B) : Both A B := by
  unfold Both
  exact h

/-! ### R2. `refine ⟨?_, ?_, Or.inr ⟨w, ?_⟩⟩` · goal list: one goal → three, the last one at `w`
`Or.inr` proves `C ∨ E` from a proof of `E` (the right side); `Or.inl` would need `C`. Inside it,
`⟨w, ?_⟩` proves `∃ x, D x` with the witness `w`, leaving `D w`. -/
example {α : Type} (A B C : Prop) (D : α → Prop) (w : α) (ha : A) (hb : B) (hd : D w) :
    A ∧ B ∧ (C ∨ ∃ x, D x) := by
  refine ⟨?_, ?_, Or.inr ⟨w, ?_⟩⟩
  exacts [ha, hb, hd]

/-! ## Unfolding to numbers -/

/-- A guide-only record with two real fields, and a function and a value built on it. -/
structure Pair where
  fst : ℝ
  snd : ℝ

def total (p : Pair) : ℝ := p.fst + p.snd

def ex : Pair where
  fst := 2
  snd := 3

/-! ### R3. `simp only [total, ex]` · goal: defined names → their bodies, field reads reduced
`ex` is built with `where`; once it is unfolded, `simp only` also reduces the field read
`{ fst := 2, snd := 3 }.fst` to `2`. -/
example (P : ℝ → Prop) (h : P (2 + 3)) : P (total ex) := by
  simp only [total, ex]
  exact h

/-! ### R4. `Fin.sum_univ_two` · goal: a sum over `Fin 2` → two terms
`simp` and `norm_num` use it by themselves. -/
example {β : Type} [AddCommMonoid β] (f : Fin 2 → β) (P : β → Prop) (h : P (f 0 + f 1)) :
    P (∑ i, f i) := by
  rw [Fin.sum_univ_two]
  exact h

/-! ### R5. `Matrix.cons_val_zero`, `Matrix.cons_val_one`, `Matrix.cons_val_fin_one` · goal:
entries of a vector literal `![a, b]` → `a`, `b` (`simp` and `norm_num` use them by themselves) -/
example {α : Type} (a b : α) (P : α → Prop) (h : P a ∧ P b) : P (![a, b] 0) ∧ P (![a, b] 1) := by
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  exact h

/-! ## A statement for every state -/

/-! ### R6. `intro b` · goal `∀ b, P b` → context gains `b`, goal `P b` -/
example (P : Bool → Prop) (h : ∀ b, P b) : ∀ b : Bool, P b := by
  intro b
  exact h b

/-! ### R7. `cases b` · context loses `b : Bool`; goal → one goal per value, `false` first -/
example (P : Bool → Prop) (hf : P false) (ht : P true) (b : Bool) : P b := by
  cases b
  exacts [hf, ht]

/-! ### R8. `simp only [↓reduceIte, Bool.false_eq_true]` · goal: `if` on a known Boolean → one branch
`if b then x else y` on `b : Bool` prints as `if b = true then x else y`. `Bool.false_eq_true`
turns `false = true` into `False`; `↓reduceIte` then picks the branch. `simp` does both by itself. -/
example {α : Type} (x y : α) (P : α → Prop) (h : P x ∧ P y) :
    P (if true = true then x else y) ∧ P (if false = true then x else y) := by
  simp only [↓reduceIte, Bool.false_eq_true]
  exact h

/-! ### R9. `norm_num [total, ex]` · closes a goal that is numbers once the named definitions unfold
The names in brackets are unfolded as in R3; `norm_num` also applies R4, R5 and R8 by itself, then
decides the numeric equality or inequality over `ℝ` (plain `simp` stops at goals such as `2 ≤ 3`). -/
example : total ex = 5 := by
  norm_num [total, ex]

/-! ## Using a "no portfolio works" hypothesis -/

/-! ### R10. `intro h` on `¬ A` · goal `¬ A` → context gains `h : A`, goal `False`
`¬ A` is defined as `A → False`, so `intro` works on it as on any `→`. -/
example (A : Prop) (h0 : A → False) : ¬ A := by
  intro h
  exact h0 h

/-! ### R11. `exact h x hx` · closes `False` from `h : ∀ y, ¬ A y` and `hx : A x`
`h x : ¬ A x`, which is `A x → False`, so applying it to `hx` gives `False`. -/
example {α : Type} (A : α → Prop) (x : α) (hx : A x) (h : ∀ y, ¬ A y) : False := by
  exact h x hx

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-- Payoffs of two guide-only assets in the states `true` and `false`. -/
def pay : Fin 2 → Bool → ℝ := ![fun _ => 2, fun b => if b then 7 else 3]

/-! ### W1. A portfolio's payoff in one state, step by step: R3 → R4 → R5 → R8 → R9 -/
example : 0 ≤ ∑ i, ![-1, 1] i * pay i false := by
  simp only [pay]
  rw [Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  simp only [↓reduceIte, Bool.false_eq_true]
  norm_num

/-! ### W2. The same in every state: R6, R7, then `norm_num [pay]` (R9) on both cases -/
example : ∀ b : Bool, 0 ≤ ∑ i, ![-1, 1] i * pay i b := by
  intro b
  cases b <;> norm_num [pay]

/-! ### W3. One example refutes "nothing works": R10, then R11 -/
example (A : ℕ → Prop) (h3 : A 3) : ¬ ∀ n, ¬ A n := by
  intro h
  exact h 3 h3

end E156Guide
