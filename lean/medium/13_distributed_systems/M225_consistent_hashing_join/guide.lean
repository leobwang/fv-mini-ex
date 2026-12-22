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

/-! ### R3. `split_ifs` · `if c then a else b` → one goal where `c` holds, one where it does not
`split_ifs with hc` works on the goal and names the condition `hc`. `split_ifs at h` works on the
hypothesis `h`. Without `with`, the condition is `h✝`: you cannot write that name, but `omega` uses it. -/
example (c : Prop) [Decidable c] (t a b : ℕ) (k₁ : c → t = a) (k₂ : ¬c → t = b) :
    t = if c then a else b := by
  split_ifs with hc
  · exact k₁ hc
  · exact k₂ hc
example (c : Prop) [Decidable c] (t a b : ℕ) (G : Prop) (k₁ : t = a → G) (k₂ : t = b → G)
    (h : t = if c then a else b) : G := by
  split_ifs at h
  · exact k₁ h
  · exact k₂ h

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

/-! ## Smallest elements -/

/-! ### R8. `Finset.exists_min_image S f hS` · proves that `f` has a smallest value on a nonempty `S` -/
example {α : Type} (S : Finset α) (f : α → ℕ) (hS : S.Nonempty) : ∃ x ∈ S, ∀ y ∈ S, f x ≤ f y := by
  exact Finset.exists_min_image S f hS

/-! ### R9. `obtain ⟨hx, hall⟩ := h` · context: `h : A ∧ B` → `hx : A` and `hall : B`
It also opens a definition that is an `∧`, such as `NearTop`. -/
example (S : Finset ℕ) (x : ℕ) (G : Prop) (k : x ∈ S → (∀ y ∈ S, y ≤ x + 3) → G) (h : NearTop S x) :
    G := by
  obtain ⟨hx, hall⟩ := h
  exact k hx hall

/-! ### R10. `apply f ha` · goal: the conclusion `C` of `f : A → B → C` → the hypothesis not yet given, `B` -/
example (A B C : Prop) (f : A → B → C) (ha : A) (hb : B) : C := by
  apply f ha
  exact hb

/-! ### R11. `le_antisymm` · goal: `a = b` → `a ≤ b` and `b ≤ a`
In one step: `exact le_antisymm h₁ h₂` with `h₁ : a ≤ b` and `h₂ : b ≤ a`. -/
example (a b : ℕ) (h₁ : a ≤ b) (h₂ : b ≤ a) : a = b := by
  apply le_antisymm
  · exact h₁
  · exact h₂

/-! ### R12. `have hy' := h y hy` · context gains the fact `h : ∀ x ∈ S, B x` for one member `y`
`h` is a function: give it the element `y`, then the proof `hy : y ∈ S`. -/
example {α : Type} (S : Finset α) (B : α → Prop) (G : Prop) (h : ∀ x ∈ S, B x) (y : α) (hy : y ∈ S)
    (k : B y → G) : G := by
  have hy' := h y hy
  exact k hy'

/-! ## One more element: `insert` -/

/-! ### R13. `rw [Finset.mem_insert] at h` · context: `h : x ∈ insert a S` → `h : x = a ∨ x ∈ S` -/
example (S : Finset ℕ) (a x : ℕ) (G : Prop) (k : x = a ∨ x ∈ S → G) (h : x ∈ insert a S) : G := by
  rw [Finset.mem_insert] at h
  exact k h

/-! ### R14. `rw [Finset.forall_mem_insert]` · "for all members of `insert a S`" → "for `a`, and for all of `S`"
It works on the goal, and on a hypothesis with `at h`. The `∀ … ∈ insert …` must be visible: open a
definition that hides it first (R2). -/
example (S : Finset ℕ) (a : ℕ) (B : ℕ → Prop) (k : B a ∧ ∀ x ∈ S, B x) : ∀ x ∈ insert a S, B x := by
  rw [Finset.forall_mem_insert]
  exact k
example (S : Finset ℕ) (a : ℕ) (B : ℕ → Prop) (G : Prop) (k : (B a ∧ ∀ x ∈ S, B x) → G)
    (h : ∀ x ∈ insert a S, B x) : G := by
  rw [Finset.forall_mem_insert] at h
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

/-! ### R17. `exact ⟨ha, hb⟩`, `refine ⟨ha, ?_⟩` · proves `A ∧ B` from its parts; `?_` is a part left as a goal
Like `obtain`, it opens a definition that is an `∧`. For `A ∧ B ∧ C` write `⟨ha, hb, hc⟩`. -/
example (S : Finset ℕ) (x : ℕ) (hx : x ∈ S) (hall : ∀ y ∈ S, y ≤ x + 3) : NearTop S x := by
  exact ⟨hx, hall⟩
example (A B C : Prop) (ha : A) (hb : B) (k : C) : A ∧ B ∧ C := by
  refine ⟨ha, hb, ?_⟩
  exact k

/-! ## Strict inequality and contradiction -/

/-! ### R18. `constructor` on `↔` · goal: `A ↔ B` → two goals, `A → B` and `B → A` -/
example (A B : Prop) (k₁ : A → B) (k₂ : B → A) : A ↔ B := by
  constructor
  · exact k₁
  · exact k₂

/-! ### R19. `apply lt_of_le_of_ne h` · goal: `a < b` → `a ≠ b`, given `h : a ≤ b` -/
example (a b : ℕ) (h : a ≤ b) (k : a ≠ b) : a < b := by
  apply lt_of_le_of_ne h
  exact k

/-! ### R20. `intro heq` on `a ≠ b`, and `exact hn hx` with `hn : x ∉ S` · both are functions into `False`
`a ≠ b` means `a = b → False`: assume the equality, then prove `False`.
`x ∉ S` means `x ∈ S → False`: give it a proof of `x ∈ S`, for the same `x`. -/
example (a b : ℕ) (k : a = b → False) : a ≠ b := by
  intro heq
  exact k heq
example (S : Finset ℕ) (x : ℕ) (hn : x ∉ S) (hx : x ∈ S) : False := by
  exact hn hx

/-! ### R21. `Finset.mem_insert_self a S`, `le_refl a` · proofs of `a ∈ insert a S` and `a ≤ a`
Use them as parts inside `⟨…⟩` (R17). `le_refl _` lets Lean find the number. -/
example (S : Finset ℕ) (a : ℕ) : a ∈ insert a S := by
  exact Finset.mem_insert_self a S
example (a : ℕ) : a ≤ a := by
  exact le_refl a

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

/-! ### W3. Two `if`s in one hypothesis give four goals, all linear: R3, R4 -/
example (a b : ℕ) (h : (if a ≤ 5 then a else a + 3) = if b ≤ 5 then b else b + 3) : a = b := by
  split_ifs at h
  all_goals omega

/-! ### W4. A fact about every member of `insert 4 S`: R14, R17, R1, R12, R4 -/
example (S : Finset ℕ) (hS : ∀ y ∈ S, y ≤ 9) : ∀ y ∈ insert 4 S, y ≤ 12 := by
  rw [Finset.forall_mem_insert]
  have h4 : 4 ≤ 12 := by omega
  refine ⟨h4, ?_⟩
  intro y hy
  have h9 := hS y hy
  omega

/-! ### W5. `<` from `≤` and a contradiction: R19, R20, `rw … at`, R20 -/
example (S : Finset ℕ) (a b : ℕ) (hle : a ≤ b) (ha : a ∉ S) (hb : b ∈ S) : a < b := by
  apply lt_of_le_of_ne hle
  intro heq
  rw [heq] at ha
  exact ha hb

end M225Guide
