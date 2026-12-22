/- Guide for H217 (Transitive priority inheritance: the CPU always serves an urgent thread).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` and `G` stand for "the rest of your goal". A hypothesis `k` in an entry is only there to finish the
example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (a lift, guests at a dinner).
Assumed: Lean basics.
-/
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Relation
import Mathlib.Order.WellFounded

namespace H217Guide

/-! ## The toys
`table g` is the table that dinner guest `g` has booked, if any. `loudest vol A` is the highest volume among the
rooms in `A`. -/

def table : Fin 3 → Option (Fin 2)
  | 0 => some 1
  | 2 => some 0
  | _ => none

def loudest {α : Type} (vol : α → ℕ) (A : Finset α) : ℕ := A.sup vol

/-! # Part R · Reference entries -/

/-! ## Induction along chains -/

/-! ### R1. `have : Std.Irrefl … := ⟨h⟩`, `have : IsTrans … := ⟨…⟩` · context gains the two facts
Here for the flipped relation `fun y x => Relation.TransGen r x y`: "`y` comes later than `x`". -/
example {α : Type} (r : α → α → Prop) (G : Prop) (h : ∀ a, ¬ Relation.TransGen r a a)
    (k : Std.Irrefl (fun y x => Relation.TransGen r x y) → G) : G := by
  have : Std.Irrefl (fun y x => Relation.TransGen r x y) := ⟨h⟩
  exact k this

example {α : Type} (r : α → α → Prop) (G : Prop)
    (k : IsTrans α (fun y x => Relation.TransGen r x y) → G) : G := by
  have : IsTrans α (fun y x => Relation.TransGen r x y) := ⟨fun _ _ _ h₁ h₂ => .trans h₂ h₁⟩
  exact k this

/-! ### R2. `Finite.wellFounded_of_trans_of_irrefl q` · context gains `WellFounded q` -/
example {α : Type} [Finite α] (q : α → α → Prop) [IsTrans α q] [Std.Irrefl q] (G : Prop)
    (k : WellFounded q → G) : G := by
  have hw := Finite.wellFounded_of_trans_of_irrefl q
  exact k hw

/-! ### R3. `induction a using hw.induction with | _ x ih => ?_` · context gains `ih`, the claim below `x` -/
example {α : Type} (q : α → α → Prop) (P : α → Prop) (a : α) (hw : WellFounded q)
    (k : ∀ x, (∀ y, q y x → P y) → P x) : P a := by
  induction a using hw.induction with
  | _ x ih => ?_
  exact k x ih

/-! ### R4. `cases h : f a with | none => ?_ | some b => ?_` · goal → two goals, each with `h` -/
example {α β : Type} (f : α → Option β) (a : α) (G : Prop) (k1 : f a = none → G)
    (k2 : ∀ b, f a = some b → G) : G := by
  cases h : f a with
  | none => ?_
  | some b => ?_
  · exact k1 h
  · exact k2 b h

/-! ### R5. `.inl h`, `.inr h`, `⟨…, …⟩` · prove an `∨`, an `∧`, an `∃` -/
example {α : Type} (a : α) (B : Prop) : a = a ∨ B := by
  exact .inl rfl

example (A B : Prop) (h : B) : A ∨ B := by
  refine .inr ?_
  exact h

example {α : Type} (Q R : α → Prop) (x : α) (hx : Q x) (hy : R x) : ∃ y, Q y ∧ R y := by
  exact ⟨x, hx, hy⟩

/-! ### R6. `obtain ⟨x, hx, hy⟩ := h` · context: `h` becomes its parts -/
example {α : Type} (Q R : α → Prop) (G : Prop) (h : ∃ x, Q x ∧ R x) (k : ∀ x, Q x → R x → G) : G := by
  obtain ⟨x, hx, hy⟩ := h
  exact k x hx hy

/-! ### R7. `rcases h with rfl | h` · goal → two goals; `rfl` replaces one name by the other
`rintro w (rfl | h)` is `intro w h` and this step in one. -/
example {α : Type} (P : α → Prop) (B : Prop) (a b : α) (h : a = b ∨ B) (ha : P b) (k : B → P a) : P a := by
  rcases h with rfl | h
  · exact ha
  · exact k h

example {α : Type} (P B : α → Prop) (b : α) (hb : P b) (k : ∀ w, B w → P w) : ∀ w, w = b ∨ B w → P w := by
  rintro w (rfl | h)
  · exact hb
  · exact k w h

/-! ### R8. `.single hr`, `.head hr h` · close a goal about chains -/
example {α : Type} (r : α → α → Prop) (a b : α) (hr : r a b) : Relation.TransGen r a b := by
  exact .single hr

example {α : Type} (r : α → α → Prop) (a b c : α) (hr : r a b) (h : Relation.TransGen r b c) :
    Relation.TransGen r a c := by
  exact .head hr h

/-! ## The largest value on a finite set -/

/-! ### R9. `unfold D` · goal: the name `D` → its body -/
example {α : Type} (vol : α → ℕ) (A : Finset α) (P : ℕ → Prop) (k : P (A.sup vol)) : P (loudest vol A) := by
  unfold loudest
  exact k

/-! ### R9, second part. `classical` · nothing visible changes; now Lean can decide every `p`
Without it, `Finset.univ.filter p` reports "failed to synthesize … DecidablePred p". -/
example {α : Type} [Fintype α] (p : α → Prop) (a : α) (h : p a) (G : Prop)
    (k : ∀ A : Finset α, A.Nonempty → G) : G := by
  classical
  have hne : (Finset.univ.filter p).Nonempty := ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ a, h⟩⟩
  exact k _ hne

/-! ### R10. `rw [Finset.sup_le_iff]` · goal: `A.sup f ≤ n` → every value is `≤ n` -/
example {α : Type} (f : α → ℕ) (A : Finset α) (n : ℕ) (k : ∀ b ∈ A, f b ≤ n) : A.sup f ≤ n := by
  rw [Finset.sup_le_iff]
  exact k

/-! `refine lemma.2 ?_` does the same step. It also works when the `sup` is hidden behind a name: `rw` looks for the text
`….sup …` and does not find it in `loudest vol A`. -/
example {α : Type} (vol : α → ℕ) (A : Finset α) (n : ℕ) (k : ∀ b ∈ A, vol b ≤ n) : loudest vol A ≤ n := by
  refine Finset.sup_le_iff.2 ?_
  exact k

/-! Used from left to right with `le_rfl : m ≤ m`, such a lemma bounds every value by the largest one. -/
example {α : Type} (Q : α → Prop) (f : α → ℕ) (m : ℕ) (h : ∀ n, m ≤ n ↔ ∀ w, Q w → f w ≤ n) (w : α)
    (hw : Q w) : f w ≤ m := by
  exact (h m).1 le_rfl w hw

/-! ### R11. `Finset.mem_filter` · `a ∈ A.filter p ↔ a ∈ A ∧ p a` -/
example {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] (a : α) (P : Prop → Prop) (k : P (p a)) :
    P (a ∈ Finset.univ.filter p) := by
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact k

example {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] (a : α) (h : p a) :
    a ∈ Finset.univ.filter p := by
  exact Finset.mem_filter.2 ⟨Finset.mem_univ a, h⟩

example {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] (a : α)
    (h : a ∈ Finset.univ.filter p) : p a := by
  exact (Finset.mem_filter.1 h).2

/-! ### R12. `Finset.exists_mem_eq_sup A hne f` · the largest value belongs to some element -/
example {α : Type} (f : α → ℕ) (A : Finset α) (hne : A.Nonempty) (G : Prop)
    (k : ∀ a ∈ A, A.sup f = f a → G) : G := by
  obtain ⟨a, ha, he⟩ := Finset.exists_mem_eq_sup A hne f
  exact k a ha he

/-! ### R13. `obtain ⟨a⟩ := ‹Nonempty α›` · context gains an element of `α` -/
example {α : Type} [Nonempty α] (G : Prop) (k : α → G) : G := by
  obtain ⟨a⟩ := ‹Nonempty α›
  exact k a

/-! ### R14. `Finset.exists_max_image A f hne` · some element of `A` has the largest value -/
example {α : Type} (f : α → ℕ) (A : Finset α) (hne : A.Nonempty) (G : Prop)
    (k : ∀ a ∈ A, (∀ x ∈ A, f x ≤ f a) → G) : G := by
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image A f hne
  exact k a ha hmax

/-! ## Inequalities -/

/-! ### R15. `h₁.trans h₂`, `refine le_trans ?_ h`, `Nat.lt_irrefl` · join two inequalities; `a < a` is false -/
example (a b c : ℕ) (h₁ : a ≤ b) (h₂ : b ≤ c) : a ≤ c := by
  exact h₁.trans h₂

example (a b c : ℕ) (k : a ≤ b) (h : b ≤ c) : a ≤ c := by
  refine le_trans ?_ h
  exact k

example (a : ℕ) (h : a < a) : False := by
  exact Nat.lt_irrefl _ h

/-! ### R16. `rw [← h]` · goal: the right side of `h` → its left side -/
example (a b : ℕ) (P : ℕ → Prop) (h : a = b) (k : P a) : P b := by
  rw [← h]
  exact k

/-! ## Chains from their last link -/

/-! ### R17. `induction h with | single h => ?_ | tail _ h ih => ?_` · goal → one link; one more link at the end -/
example {α : Type} (r : α → α → Prop) (P : α → Prop) (a b : α) (h : Relation.TransGen r a b)
    (k1 : ∀ x, r a x → P x) (k2 : ∀ x y, r x y → P x → P y) : P b := by
  induction h with
  | single h => ?_
  | tail _ h ih => ?_
  · exact k1 _ h
  · exact k2 _ _ h ih

/-! With `cases` you get the last link only, and no `ih`. -/
example {α : Type} (r : α → α → Prop) (G : Prop) (a b : α) (h : Relation.TransGen r a b)
    (k : ∀ x, r x b → G) : G := by
  cases h with
  | single h => ?_
  | tail _ h => ?_
  · exact k _ h
  · exact k _ h

/-! ## Finite checks -/

/-! ### R18. `revert x y`, then `decide` · goal gets the `∀` and `→` back; then every case is computed -/
example (g : Fin 3) (d : Fin 2) (h : table g = some d) : g ≠ 1 := by
  revert g d
  decide

/-! `decide` does not look inside a `def … : Prop`. Unfold the name first. -/
def NoTableOne : Prop := ∀ g d, table g = some d → g ≠ 1

example : NoTableOne := by
  unfold NoTableOne
  decide

/-! ### R19. `cases h`, `exact absurd h (by simp)` · close any goal when `h` cannot be true -/
example (G : Prop) (h : table 0 = none) : G := by
  cases h

example (G : Prop) (h : (2 : Fin 4) = 1 ∨ (3 : Fin 4) = 0) : G := by
  exact absurd h (by simp)

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. Induction towards larger numbers: R1, R2, R3
A lift in a house with floors 0 to 7 only goes up. From every floor it can reach floor 7. "Below" is flipped: the
claim for floor `x` may use the claim for every higher floor `y`. -/
example (a : Fin 8) : Relation.ReflTransGen (fun x y : Fin 8 => y.val = x.val + 1) a 7 := by
  have : Std.Irrefl (fun y x : Fin 8 => x < y) := ⟨fun x h => Nat.lt_irrefl _ h⟩
  have : IsTrans (Fin 8) (fun y x : Fin 8 => x < y) := ⟨fun _ _ _ h₁ h₂ => lt_trans h₂ h₁⟩
  have hw := Finite.wellFounded_of_trans_of_irrefl fun y x : Fin 8 => x < y
  induction a using hw.induction with
  | _ x ih => ?_
  by_cases hx : x.val = 7
  · have : x = 7 := Fin.ext hx
    rw [this]
  · have hy : x.val + 1 < 8 := by omega
    exact .head rfl (ih ⟨x.val + 1, hy⟩ (Nat.lt_succ_self _))

/-! ### W2. List the links once, then use the list: R6, R18, R17, R19
Guest `a` passes the salt to guest `b` if `a` sits at table 1 and `b` at table 0. No chain of passes ends at
guest 1, who has no table. -/
def Passes (a b : Fin 3) : Prop := table a = some 1 ∧ table b = some 0

example (a : Fin 3) (h : Relation.TransGen Passes a 1) : False := by
  have hl : ∀ a b, Passes a b → a = 0 ∧ b = 2 := by
    rintro a b ⟨h₁, h₂⟩
    revert a b
    decide
  cases h with
  | single h => ?_
  | tail _ h => ?_
  · exact absurd (hl _ _ h) (by simp)
  · exact absurd (hl _ _ h) (by simp)

end H217Guide
