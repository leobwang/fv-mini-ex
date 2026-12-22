/- Guide for M218 (State-based CRDTs: any merge pattern converges).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (crates of parcels and their weight).
Assumed: Lean basics (E001–E033).
-/
import Mathlib

namespace M218Guide

/-- Toy tree: a crate is one parcel of weight `w`, or two crates packed together. -/
inductive Crate where
  | parcel (w : ℕ)
  | pack (a b : Crate)

/-- The weight of a crate. -/
def Crate.total : Crate → ℕ
  | .parcel w => w
  | .pack a b => a.total + b.total

/-- The weights of the parcels in a crate, from left to right. -/
def Crate.items : Crate → List ℕ
  | .parcel w => [w]
  | .pack a b => a.items ++ b.items

/-! # Part R · Reference entries -/

/-! ## Induction on a tree -/

/-! ### R1. `induction t with | … => … | … => …` · goal list: one goal per constructor
In the case with two subtrees `a` and `b` the context gains one induction hypothesis for each.
`=> ?_` leaves a case open for later. You can also write its proof right after the `=>` (W1). -/
example (Q : Crate → Prop) (h₁ : ∀ w, Q (.parcel w)) (h₂ : ∀ a b, Q a → Q b → Q (.pack a b))
    (t : Crate) : Q t := by
  induction t with
    | parcel w => ?_
    | pack a b iha ihb => ?_
  exact h₁ w
  exact h₂ a b iha ihb

/-! ### R2. `simp only [f]` for a recursive `f` · goal: `f (constructor …)` → that line of `f` -/
example (a b : Crate) (P : ℕ → Prop) (h : P (a.total + b.total)) : P (Crate.pack a b).total := by
  simp only [Crate.total]
  exact h

/-! ## `∀ x ∈ …` over a list with one element -/

/-! ### R3. `simp only [List.mem_singleton]` · goal: `x ∈ [a]` → `x = a`
`simp only` also rewrites under a `∀`; `rw` does not. -/
example {α : Type} (a : α) (Q : α → Prop) (h : ∀ x, x = a → Q x) : ∀ x ∈ [a], Q x := by
  simp only [List.mem_singleton]
  exact h

/-! ### R4. `rw [forall_eq]` · goal: `∀ x, x = a → Q x` → `Q a` -/
example {α : Type} (a : α) (Q : α → Prop) (h : Q a) : ∀ x, x = a → Q x := by
  rw [forall_eq]
  exact h

/-! ## An upper bound of a merge -/

/-! ### R5. `rw [sup_le_iff]` · goal: `a ⊔ b ≤ c` → `a ≤ c ∧ b ≤ c`
This is what "least upper bound" means: `c` is above `a ⊔ b` exactly when it is above both. -/
example {α : Type} [SemilatticeSup α] (a b c : α) (h : a ≤ c ∧ b ≤ c) : a ⊔ b ≤ c := by
  rw [sup_le_iff]
  exact h

/-! ### R6. `rw [e]` with `e : A ↔ B` · goal: the statement `A` → the statement `B`
`e` can be an induction hypothesis, or a theorem you proved. `P` is a statement about statements. -/
example (A B : Prop) (P : Prop → Prop) (e : A ↔ B) (h : P B) : P A := by
  rw [e]
  exact h

/-! ## `∀ x ∈ …` over two lists joined by `++` -/

/-! ### R7. `simp only [List.mem_append]` · goal: `x ∈ l ++ r` → `x ∈ l ∨ x ∈ r` -/
example {α : Type} (l r : List α) (Q : α → Prop) (h : ∀ x, x ∈ l ∨ x ∈ r → Q x) :
    ∀ x ∈ l ++ r, Q x := by
  simp only [List.mem_append]
  exact h

/-! ### R8. `simp only [or_imp]` · goal: `A ∨ B → C` → `(A → C) ∧ (B → C)` -/
example {α : Type} (A B C : α → Prop) (h : ∀ x, (A x → C x) ∧ (B x → C x)) :
    ∀ x, A x ∨ B x → C x := by
  simp only [or_imp]
  exact h

/-! ### R9. `rw [forall_and]` · goal: `∀ x, A x ∧ B x` → `(∀ x, A x) ∧ ∀ x, B x` -/
example {α : Type} (A B : α → Prop) (h : (∀ x, A x) ∧ ∀ x, B x) : ∀ x, A x ∧ B x := by
  rw [forall_and]
  exact h

/-! ## An equation from two inequalities -/

/-! ### R10. `apply le_antisymm` · goal `a = b` → two goals, `a ≤ b` and `b ≤ a` -/
example {α : Type} [PartialOrder α] (a b : α) (h₁ : a ≤ b) (h₂ : b ≤ a) : a = b := by
  apply le_antisymm
  · exact h₁
  · exact h₂

/-! ### R11. `intro x hx` · context gains `x` and `hx : x ∈ l`; goal: `∀ x ∈ l, Q x` → `Q x` -/
example {α : Type} (l : List α) (Q : α → Prop) (h : ∀ x, Q x) : ∀ x ∈ l, Q x := by
  intro x hx
  exact h x

/-! ### R12. `rw [e x] at hx` with `e : ∀ x, A x ↔ B x` · context: `hx : A x` → `hx : B x` -/
example {α : Type} (A B : α → Prop) (G : Prop) (e : ∀ x, A x ↔ B x) (x : α) (hx : A x)
    (h : B x → G) : G := by
  rw [e x] at hx
  exact h hx

/-! With `←` it goes from right to left. -/
example {α : Type} (A B : α → Prop) (G : Prop) (e : ∀ x, A x ↔ B x) (x : α) (hx : B x)
    (h : A x → G) : G := by
  rw [← e x] at hx
  exact h hx

/-! ### R13. `(e m).mp le_rfl` with `e : ∀ c, m ≤ c ↔ Q c` · a proof of `Q m` · closes the goal
`(…).mp` uses `↔` from left to right. `le_rfl` proves `m ≤ m`, so choosing `c := m` costs nothing. -/
example {α : Type} [PartialOrder α] (m : α) (Q : α → Prop) (e : ∀ c, m ≤ c ↔ Q c) : Q m := by
  exact (e m).mp le_rfl

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. The weight of a crate is the sum of the weights of its parcels
Induction on a tree: R1, then R2 in each case. In the `pack` case a lemma splits the sum of a joined list
(`List.sum_append`), and `rw` uses both induction hypotheses. -/
example (t : Crate) : t.items.sum = t.total := by
  induction t with
    | parcel v =>
      simp only [Crate.total, Crate.items]
      rw [List.sum_singleton]
    | pack a b iha ihb => ?_
  simp only [Crate.total, Crate.items]
  rw [List.sum_append]
  rw [iha, ihb]

/-! ### W2. A bound on every element of `l ++ [k]`: R7 → R8 → R9, then R3 → R4
The last `rw` makes the two sides of the `↔` the same, so it also closes the goal. -/
example (l : List ℕ) (k : ℕ) : (∀ w ∈ l ++ [k], w ≤ 5) ↔ (∀ w ∈ l, w ≤ 5) ∧ k ≤ 5 := by
  simp only [List.mem_append]
  simp only [or_imp]
  rw [forall_and]
  simp only [List.mem_singleton]
  rw [forall_eq]

/-! ### W3. Two numbers with the same upper bounds are equal: R10, R6, R13
`hm` and `hk` describe `m` and `k` by their upper bounds. Each inequality becomes a question about the
other number's bounds, and that number is a bound of itself. -/
example (m k a b : ℤ) (hm : ∀ c, m ≤ c ↔ a ≤ c ∧ b ≤ c) (hk : ∀ c, k ≤ c ↔ b ≤ c ∧ a ≤ c) :
    m = k := by
  apply le_antisymm
  rw [hm]
  have hbounds : b ≤ k ∧ a ≤ k := (hk k).mp le_rfl
  exact ⟨hbounds.2, hbounds.1⟩
  rw [hk]
  have hbounds : a ≤ m ∧ b ≤ m := (hm m).mp le_rfl
  exact ⟨hbounds.2, hbounds.1⟩

end M218Guide
