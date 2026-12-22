/- Guide for H213 (Preemptible revocation removes exactly the derived capabilities).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` and `G` stand for "the rest of your goal". A hypothesis `k` in an entry is only there to finish the
example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (a plate of fruit, relations on numbers).
Assumed: Lean basics.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Relation
import Mathlib.Order.WellFounded

namespace H213Guide

/-! ## The toy: a plate of fruit
`fruit` is the set of the numbered pieces on the plate, `price x` the price of piece `x`. `Eat p q` is one bite
that takes the plate from state `p` to state `q`: somebody eats one cheap piece. -/

structure Plate where
  fruit : Finset ℕ
  price : ℕ → ℕ

inductive Eat (p : Plate) : Plate → Prop
  | bite (x : ℕ) (hx : x ∈ p.fruit) (hc : p.price x < 5) : Eat p { p with fruit := p.fruit.erase x }

/-! # Part R · Reference entries -/

/-! ## Steps, sets and sizes -/

/-! ### R1. `cases hs with | bite x hx hc => ?_` · context gains the parts of the step; `q` becomes the new state -/
example (p q : Plate) (P : Plate → Prop) (hs : Eat p q)
    (k : ∀ x ∈ p.fruit, P { p with fruit := p.fruit.erase x }) : P q := by
  cases hs with
  | bite x hx hc => ?_
  exact k x hx

/-! ### R2. `exact Finset.card_erase_lt_of_mem hx` · closes the goal
The lemma: `a ∈ A → (A.erase a).card < A.card`. -/
example {α : Type} [DecidableEq α] (A : Finset α) (a : α) (hx : a ∈ A) : (A.erase a).card < A.card := by
  exact Finset.card_erase_lt_of_mem hx

/-! ## Induction on a size -/

/-! ### R3. `induction hn : f a using Nat.strong_induction_on generalizing a with | _ n ih => ?_`
Context gains `ih`: the claim for every `a` whose size `f a` is smaller than `n`. -/
example {α : Type} (f : α → ℕ) (P : α → Prop) (a : α) (k : ∀ a, (∀ b, f b < f a → P b) → P a) : P a := by
  induction hn : f a using Nat.strong_induction_on generalizing a with
  | _ n ih => ?_
  refine k a ?_
  intro b hb
  have h := ih (f b) (by rw [← hn]; exact hb) b rfl
  exact h

/-! ### R4. `by_cases h : A` · goal → the same goal twice, once with `h : A`, once with `h : ¬A` -/
example (A G : Prop) (k1 : A → G) (k2 : ¬A → G) : G := by
  by_cases h : A
  · exact k1 h
  · exact k2 h

/-! ### R5. `obtain ⟨x, hx, hy⟩ := h` · context: an `∃` or `∧` → its parts. `rintro ⟨x, hx⟩` is `intro`, then this -/
example {α : Type} (Q R : α → Prop) (G : Prop) (h : ∃ x, Q x ∧ R x) (k : ∀ x, Q x → R x → G) : G := by
  obtain ⟨x, hx, hy⟩ := h
  exact k x hx hy
example {α : Type} (Q : α → Prop) (k : ∀ x, ¬Q x) : ¬∃ x, Q x := by
  rintro ⟨x, hx⟩
  exact k x hx

/-! ## Runs: `Relation.ReflTransGen r a b`, zero or more `r`-steps from `a` to `b` -/

/-! ### R6. `.refl` and `.head hr h` · closes the goal: the run without steps; one step, then a run -/
example {α : Type} (r : α → α → Prop) (a : α) : Relation.ReflTransGen r a a := by
  exact .refl
example {α : Type} (r : α → α → Prop) (a b c : α) (hr : r a b) (h : Relation.ReflTransGen r b c) :
    Relation.ReflTransGen r a c := by
  exact .head hr h

/-! ### R7. `intro x hx`, then `exact h ⟨x, hx⟩` · from "there is no such `x`" to "not this `x`" -/
example {α : Type} (Q : α → Prop) (h : ¬∃ x, Q x) : ∀ x, ¬Q x := by
  intro x hx
  exact h ⟨x, hx⟩

/-! ### R8. `induction n with | zero => ?_ | succ n ih => ?_` · goal → the claim for `0`, and one more -/
example (P : ℕ → Prop) (n : ℕ) (k0 : P 0) (k : ∀ n, P n → P (n + 1)) : P n := by
  induction n with
  | zero => ?_
  | succ n ih => ?_
  · exact k0
  · exact k n ih

/-! ### R9. `omega` · closes a goal that follows from `+`, `<`, `≤`, `=` facts on `ℕ` in the context
It treats any other term, such as `f 0`, as an unknown number. -/
example (f : ℕ → ℕ) (a b : ℕ) (h : f a + 3 ≤ f 0) (h' : f b < f a) : f b + 4 ≤ f 0 := by
  omega

/-! ### R10. `induction h with | refl => ?_ | tail _ hs ih => ?_` · goal → the start, and one more step
`ih` is the goal for `b✝`, the state before the last step. -/
example {α : Type} (r : α → α → Prop) (P : α → Prop) (a b : α) (k0 : P a)
    (k : ∀ x y, r x y → P x → P y) (h : Relation.ReflTransGen r a b) : P b := by
  induction h with
  | refl => ?_
  | tail _ hs ih => ?_
  · exact k0
  · exact k _ _ hs ih

/-! ### R11. `rw [Finset.mem_erase] at h ⊢` · in `h` and in the goal: `y ∈ A.erase x` → `y ≠ x ∧ y ∈ A`
`Finset.mem_of_mem_erase h` is the right half alone. -/
example {α : Type} [DecidableEq α] (A B : Finset α) (x y : α) (h : y ∈ A.erase x)
    (k : y ≠ x ∧ y ∈ A → y ≠ x ∧ y ∈ B) : y ∈ B.erase x := by
  rw [Finset.mem_erase] at h ⊢
  exact k h
example {α : Type} [DecidableEq α] (A : Finset α) (x y : α) (h : y ∈ A.erase x) : y ∈ A := by
  exact Finset.mem_of_mem_erase h

/-! ### R12. `rintro rfl` · goal `a ≠ b` → `False`, with one of the two names replaced by the other everywhere -/
example {α : Type} (Q : α → Prop) (a b : α) (ha : Q a) (hb : ¬Q b) : a ≠ b := by
  rintro rfl
  exact hb ha

/-! ## Chains: `Relation.TransGen r a b`, one or more `r`-links from `a` to `b` -/

/-! ### R13. `have : Std.Irrefl r := ⟨h⟩`, `have : IsTrans α r := ⟨h'⟩` · context gains an instance
Library lemmas find it there by themselves; you need no name for it. -/
example {α : Type} (r : α → α → Prop) (G : Prop) (h : ∀ a, ¬r a a) (h' : ∀ a b c, r a b → r b c → r a c)
    (k : Std.Irrefl r → IsTrans α r → G) : G := by
  have : Std.Irrefl r := ⟨h⟩
  have : IsTrans α r := ⟨h'⟩
  exact k ‹_› ‹_›

/-! ### R14. `.single hr`, `.head hr h`, `Relation.TransGen.trans h h'` · closes the goal
One link; one link before a chain; two chains. -/
example {α : Type} (r : α → α → Prop) (a b : α) (hr : r a b) : Relation.TransGen r a b := by
  exact .single hr
example {α : Type} (r : α → α → Prop) (a b c : α) (hr : r a b) (h : Relation.TransGen r b c) :
    Relation.TransGen r a c := by
  exact .head hr h
example {α : Type} (r : α → α → Prop) (a b c : α) (h : Relation.TransGen r a b)
    (h' : Relation.TransGen r b c) : Relation.TransGen r a c := by
  exact Relation.TransGen.trans h h'

/-! ### R15. `have hwf : WellFounded r := Finite.wellFounded_of_trans_of_irrefl r` · context gains `hwf` -/
example {α : Type} [Finite α] (r : α → α → Prop) [IsTrans α r] [Std.Irrefl r] (G : Prop)
    (k : WellFounded r → G) : G := by
  have hwf : WellFounded r := Finite.wellFounded_of_trans_of_irrefl r
  exact k hwf

/-! ### R16. `obtain ⟨a, ha, hmin⟩ := hwf.has_min {x | Q x} ⟨x₀, h₀⟩` · context gains a minimal element of the set
`h₀ : Q x₀` shows that the set is not empty. `ha : a ∈ {x | Q x}` means `Q a`; both are accepted for each other. -/
example {α : Type} (r : α → α → Prop) (hwf : WellFounded r) (Q : α → Prop) (x₀ : α) (h₀ : Q x₀) (G : Prop)
    (k : ∀ a, Q a → (∀ x, Q x → ¬r x a) → G) : G := by
  obtain ⟨a, ha, hmin⟩ := hwf.has_min {x | Q x} ⟨x₀, h₀⟩
  exact k a ha hmin

/-! ## Definitions, `∧`, `↔` -/

/-! ### R17. `unfold D`, then `rw [h]` · goal: `D` → its body; then `h : f = g` is used inside, `fun` included
`rw` closes the goal by itself when both sides have become the same. -/
def Links {α : Type} (f : α → α) (a b : α) : Prop := Relation.TransGen (fun x y => f x = y) a b
example {α : Type} (f g : α → α) (a b : α) (h : f = g) : Links f a b ↔ Links g a b := by
  unfold Links
  rw [h]

/-! ### R18. `h x hx`, `hAB hx`, `rfl` · closes the goal: use a `∀` fact, use `hAB : A ⊆ B`, prove `t = t`
To give several facts at once: `exact ⟨rfl, hx, h x hx⟩`. A `∀` or `⊆` is proved by `fun x hx => …`. -/
example {α : Type} (A : Finset α) (Q : α → Prop) (x : α) (h : ∀ y ∈ A, Q y) (hx : x ∈ A) : Q x := by
  exact h x hx
example {α : Type} (A B : Finset α) (x : α) (hAB : A ⊆ B) (hx : x ∈ A) : x ∈ B := by
  exact hAB hx
example {α : Type} (A : Finset α) (a : α) : a = a ∧ A ⊆ A := by
  exact ⟨rfl, fun x hx => hx⟩

/-! ### R19. `have h' := (h x).1 hx` · context gains the right side of `h x : Q x ↔ R x`; `.2` goes back -/
example {α : Type} (Q R : α → Prop) (x : α) (G : Prop) (h : ∀ x, Q x ↔ R x) (hx : Q x) (k : R x → G) : G := by
  have h' := (h x).1 hx
  exact k h'

/-! ### R20. `exact h _ (.bite x hx hc)` · closes `False`: `h` says that no step is possible, and here is one
The `_` is the state after the step; Lean reads it off from the constructor. -/
example (p : Plate) (h : ∀ q, ¬Eat p q) (x : ℕ) (hx : x ∈ p.fruit) (hc : p.price x < 5) : False := by
  exact h _ (.bite x hx hc)

/-! ### R21. `refine ⟨?_, fun x => ?_⟩` · goal `A ∧ ∀ x, Q x` → `A`, and `Q x` for a new `x` -/
example {α : Type} (A : Prop) (Q : α → Prop) (ka : A) (k : ∀ x, Q x) : A ∧ ∀ x, Q x := by
  refine ⟨?_, fun x => ?_⟩
  · exact ka
  · exact k x

/-! ### R22. `constructor` · goal `A ↔ B` → `A → B`, and `B → A` -/
example (A B : Prop) (k1 : A → B) (k2 : B → A) : A ↔ B := by
  constructor
  · exact k1
  · exact k2

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. Subtracting 3 again and again ends below 3: R3, R4, R5, R6 -/
example (n : ℕ) : ∃ m, Relation.ReflTransGen (fun a b => b + 3 = a) n m ∧ m < 3 := by
  induction hk : n using Nat.strong_induction_on generalizing n with
  | _ k ih =>
    by_cases h : 3 ≤ k
    · obtain ⟨m, hm, hlt⟩ := ih (k - 3) (by omega) (k - 3) rfl
      exact ⟨m, .head (by omega) hm, hlt⟩
    · exact ⟨k, .refl, by omega⟩

/-! ### W2. An invariant that compares the current state with the start: R10, R5, R18
Each step adds 2. `SameParity a b` keeps two facts about the start `a` and the current number `b`. -/
def SameParity (a b : ℕ) : Prop := b % 2 = a % 2 ∧ a ≤ b
example (a b : ℕ) (h : Relation.ReflTransGen (fun x y => y = x + 2) a b) : SameParity a b := by
  induction h with
  | refl => ?_
  | tail _ hs ih => ?_
  · exact ⟨rfl, Nat.le_refl a⟩
  · obtain ⟨hpar, hle⟩ := ih
    exact ⟨by omega, by omega⟩

/-! ### W3. A minimal element on a finite type: R13, R15, R16, R4
`x` is smaller than `y` if `f x < f y`; the set is "size at least 3". -/
example {α : Type} [Finite α] (f : α → ℕ) (x₀ : α) (h₀ : 3 ≤ f x₀) :
    ∃ a, 3 ≤ f a ∧ ∀ x, f x < f a → f x < 3 := by
  have : Std.Irrefl (fun x y => f x < f y) := ⟨fun a => Nat.lt_irrefl (f a)⟩
  have : IsTrans α (fun x y => f x < f y) := ⟨fun _ _ _ h h' => Nat.lt_trans h h'⟩
  have hwf : WellFounded (fun x y => f x < f y) := Finite.wellFounded_of_trans_of_irrefl _
  obtain ⟨a, ha, hmin⟩ := hwf.has_min {x | 3 ≤ f x} ⟨x₀, h₀⟩
  refine ⟨a, ha, ?_⟩
  intro x hx
  by_cases h : 3 ≤ f x
  · exact absurd hx (hmin x h)
  · omega

end H213Guide
