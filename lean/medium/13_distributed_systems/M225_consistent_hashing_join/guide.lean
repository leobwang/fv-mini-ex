/- Guide for M225 (Consistent hashing: a join moves keys only to the new node).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `k` in an entry is only there to finish the example; it shows what the state became.
Part W: worked combinations on objects that are NOT the exercise's (a counter that wraps around, sets of
numbers).
Assumed: Lean basics (E001–E033).
-/
import Mathlib

namespace M225Guide

/-- A counter that wraps around: after `m - 1` comes `0`. -/
def next (m x : ℕ) : ℕ := (x + 1) % m

/-- `x` is in `S`, and no member of `S` is more than 3 above it. -/
def NearTop (S : Finset ℕ) (x : ℕ) : Prop := x ∈ S ∧ ∀ y ∈ S, y ≤ x + 3

/-! # Part R · Reference entries -/

/-! ## Removing `%`: definitions, `if`, remainders -/

/-! ### R1. `intro x hx` · goal `∀ x, A x → B x` → context gains `x` and `hx`, goal is `B x`
The infoview prints `∀ x, x < m → B x` as `∀ x < m, B x`, and `∀ x, x ∈ S → B x` as `∀ x ∈ S, B x`. -/
example (m : ℕ) (B : ℕ → Prop) (k : ∀ x, x < m → B x) : ∀ x, x < m → B x := by
  intro x hx
  exact k x hx

/-! ### R2. `unfold D` · goal: the defined name `D` → its body -/
example (m x : ℕ) (P : ℕ → Prop) (k : P ((x + 1) % m)) : P (next m x) := by
  unfold next
  exact k

/-! ### R3. `split_ifs with hc` · goal with `if c then a else b` → one goal with `hc : c`, one with `hc : ¬c` -/
example (c : Prop) [Decidable c] (t a b : ℕ) (k₁ : c → t = a) (k₂ : ¬c → t = b) :
    t = if c then a else b := by
  split_ifs with hc
  · exact k₁ hc
  · exact k₂ hc

/-! ### R4. `omega` · closes a linear (in)equality over `ℕ` or `ℤ` that follows from the hypotheses
It reads `+`, `-`, `*` by a numeral, `<`, `≤`, `=` and `¬`; subtraction on `ℕ` stops at 0, and `omega`
knows that. Anything else (`x % m` with a variable `m`, `f x`) is an unknown number. -/
example (a b c : ℕ) (h : ¬a ≤ b) (hc : a < c) : b + c - a < c := by
  omega

/-! ### R5. `rw [Nat.add_mod_right]` · goal: `(x + m) % m` → `x % m` -/
example (x m : ℕ) (P : ℕ → Prop) (k : P (x % m)) : P ((x + m) % m) := by
  rw [Nat.add_mod_right]
  exact k

/-! ### R6. `apply Nat.mod_eq_of_lt` · goal: `x % m = x` → `x < m` -/
example (x m : ℕ) (k : x < m) : x % m = x := by
  apply Nat.mod_eq_of_lt
  exact k

/-! ### R7. `rw [hf x hx] at h` · context: in `h`, `f x` → `g x`, by a rule `hf` that needs `hx` -/
example (m : ℕ) (f g : ℕ → ℕ) (P : ℕ → Prop) (G : Prop) (hf : ∀ y, y < m → f y = g y) (x : ℕ)
    (hx : x < m) (k : P (g x) → G) (h : P (f x)) : G := by
  rw [hf x hx] at h
  exact k h

/-! ### R8. `split_ifs at h` · hypothesis with `if c then a else b` → one goal per case
Without `with`, the condition is named `h✝`: you cannot write that name, but `omega` still uses it. -/
example (c : Prop) [Decidable c] (t a b : ℕ) (G : Prop) (k₁ : t = a → G) (k₂ : t = b → G)
    (h : t = if c then a else b) : G := by
  split_ifs at h
  · exact k₁ h
  · exact k₂ h

/-! ## Smallest elements -/

/-! ### R9. `Finset.exists_min_image S f hS` · proves that `f` has a smallest value on a nonempty `S` -/
example {α : Type} (S : Finset α) (f : α → ℕ) (hS : S.Nonempty) : ∃ x ∈ S, ∀ y ∈ S, f x ≤ f y := by
  exact Finset.exists_min_image S f hS

/-! ### R10. `obtain ⟨hx, hall⟩ := h` · context: `h : A ∧ B` → `hx : A` and `hall : B`
It also opens a definition that is an `∧`, such as `NearTop`. -/
example (S : Finset ℕ) (x : ℕ) (G : Prop) (k : x ∈ S → (∀ y ∈ S, y ≤ x + 3) → G) (h : NearTop S x) :
    G := by
  obtain ⟨hx, hall⟩ := h
  exact k hx hall

/-! ### R11. `apply f ha` · goal: the conclusion `C` of `f : A → B → C` → the hypothesis not yet given, `B` -/
example (A B C : Prop) (f : A → B → C) (ha : A) (hb : B) : C := by
  apply f ha
  exact hb

/-! ### R12. `le_antisymm` · goal: `a = b` → `a ≤ b` and `b ≤ a`
In one step: `exact le_antisymm h₁ h₂` with `h₁ : a ≤ b` and `h₂ : b ≤ a`. -/
example (a b : ℕ) (h₁ : a ≤ b) (h₂ : b ≤ a) : a = b := by
  apply le_antisymm
  · exact h₁
  · exact h₂

/-! ### R13. `have hy' := h y hy` · context gains the fact `h : ∀ x ∈ S, B x` for one member `y`
`h` is a function: give it the element `y`, then the proof `hy : y ∈ S`. -/
example {α : Type} (S : Finset α) (B : α → Prop) (G : Prop) (h : ∀ x ∈ S, B x) (y : α) (hy : y ∈ S)
    (k : B y → G) : G := by
  have hy' := h y hy
  exact k hy'

/-! ## One more element: `insert` -/

/-! ### R14. `rw [Finset.mem_insert] at h` · context: `h : x ∈ insert a S` → `h : x = a ∨ x ∈ S` -/
example (S : Finset ℕ) (a x : ℕ) (G : Prop) (k : x = a ∨ x ∈ S → G) (h : x ∈ insert a S) : G := by
  rw [Finset.mem_insert] at h
  exact k h

/-! ### R15. `rcases h with h₁ | h₂` · `h : A ∨ B` → one goal with `h₁ : A`, one with `h₂ : B` -/
example (A B G : Prop) (ka : A → G) (kb : B → G) (h : A ∨ B) : G := by
  rcases h with h₁ | h₂
  · exact ka h₁
  · exact kb h₂

/-! ### R16. `left` / `right` · goal: `A ∨ B` → `A` / `B` -/
example (A B : Prop) (ha : A) : A ∨ B := by
  left
  exact ha
example (A B : Prop) (hb : B) : A ∨ B := by
  right
  exact hb

/-! ### R17. `constructor` · goal: `A ∧ B` → `A`, `B`; goal: `A ↔ B` → `A → B`, `B → A`
Like `obtain`, it opens a definition that is an `∧`. -/
example (S : Finset ℕ) (x : ℕ) (hx : x ∈ S) (k : ∀ y ∈ S, y ≤ x + 3) : NearTop S x := by
  constructor
  · exact hx
  · exact k
example (A B : Prop) (k₁ : A → B) (k₂ : B → A) : A ↔ B := by
  constructor
  · exact k₁
  · exact k₂

/-! ### R18. `Finset.mem_insert_of_mem hx` · proves `x ∈ insert a S` from `hx : x ∈ S` -/
example (S : Finset ℕ) (a x : ℕ) (hx : x ∈ S) : x ∈ insert a S := by
  exact Finset.mem_insert_of_mem hx

/-! ### R22. `Finset.mem_insert_self a S` · proves `a ∈ insert a S` -/
example (S : Finset ℕ) (a : ℕ) : a ∈ insert a S := by
  exact Finset.mem_insert_self a S

/-! ## Strict inequality and contradiction -/

/-! ### R19. `apply lt_of_le_of_ne h` · goal: `a < b` → `a ≠ b`, given `h : a ≤ b` -/
example (a b : ℕ) (h : a ≤ b) (k : a ≠ b) : a < b := by
  apply lt_of_le_of_ne h
  exact k

/-! ### R20. `intro heq` on `a ≠ b` · context gains `heq : a = b`, goal is `False`
`a ≠ b` means `a = b → False`. -/
example (a b : ℕ) (k : a = b → False) : a ≠ b := by
  intro heq
  exact k heq

/-! ### R21. `exact hn hx` · closes the goal `False` from `hn : x ∉ S` and `hx : x ∈ S`
`x ∉ S` means `x ∈ S → False`. Both must be about the same `x`. -/
example (S : Finset ℕ) (x : ℕ) (hn : x ∉ S) (hx : x ∈ S) : False := by
  exact hn hx

/-! ### R23. `rw [h]` that also closes the goal · after rewriting, `rw` tries `rfl`, which proves `a ≤ a` -/
example (f : ℕ → ℕ) (a x : ℕ) (h : x = a) : f a ≤ f x := by
  rw [h]

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A fact proved on the spot with `have … := by`, then used by `rw`: R1, R2, R6, R7
The lines after `:= by` are indented further than `have`. -/
example (m a : ℕ) (P : ℕ → Prop) (ha : a + 1 < m) (k : P (a + 1)) : P (next m a) := by
  have hnext : ∀ x, x + 1 < m → next m x = x + 1 := by
    intro x hx
    unfold next
    apply Nat.mod_eq_of_lt
    exact hx
  rw [hnext a ha]
  exact k

/-! ### W2. Replacing `%` by an `if`, for every `x` below `m`: R1, R2, R3, R6, R4, R5 -/
example (m : ℕ) : ∀ x, x < m → next m x = if x + 1 < m then x + 1 else 0 := by
  intro x hx
  unfold next
  split_ifs with hc
  · exact Nat.mod_eq_of_lt hc
  have hs : x + 1 = 0 + m := by omega
  rw [hs]
  rw [Nat.add_mod_right]
  apply Nat.mod_eq_of_lt
  omega

/-! ### W3. Two `if`s in one hypothesis give four goals, all linear: R8, R4 -/
example (a b : ℕ) (h : (if a ≤ 5 then a else a + 3) = if b ≤ 5 then b else b + 3) : a = b := by
  split_ifs at h
  all_goals omega

/-! ### W4. A fact about every member of `insert 4 S`: R1, R14, R15, R13 -/
example (S : Finset ℕ) (hS : ∀ y ∈ S, y ≤ 9) : ∀ y ∈ insert 4 S, y ≤ 12 := by
  intro y hy
  rw [Finset.mem_insert] at hy
  rcases hy with h4 | hold
  · omega
  · have h9 := hS y hold
    omega

/-! ### W5. `<` from `≤` and a contradiction: R19, R20, `rw … at`, R21 -/
example (S : Finset ℕ) (a b : ℕ) (hle : a ≤ b) (ha : a ∉ S) (hb : b ∈ S) : a < b := by
  apply lt_of_le_of_ne hle
  intro heq
  rw [heq] at ha
  exact ha hb

end M225Guide
