/- Guide for M222 (A regular register history that is not linearizable).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (a small game, coins).
Assumed: Lean basics.
-/
import Mathlib

namespace M222Guide

/-! # The toys

A game: a monster is a number, its strength. A player of power `x` beats a monster `m` if `m ≤ x`, and
then has power `x + m`. A stronger monster guards every weaker one, and must be fought first. -/

/-- A player of power `x` fights the monsters in the order of the list: is every fight won? -/
def play : ℕ → List ℕ → Bool
  | _, [] => true
  | x, m :: ms => decide (m ≤ x) && play (x + m) ms

/-- Monster `a` guards monster `b`. -/
def Guards (a b : ℕ) : Prop := b < a

/-- A coin shows heads or tails, and has a value. -/
inductive Coin
  | heads (n : ℕ)
  | tails (n : ℕ)

/-- `c` shows heads. -/
def IsHeads (c : Coin) : Prop := ∃ n, c = .heads n

/-! # Part R · Reference entries -/

/-! ## Giving an order of a list -/

/-! ### R1. `refine ⟨w, ?_, ?_, ?_⟩` · goal: `∃` over three facts → those three facts about `w` -/
example {α : Type} (A B C : α → Prop) (w : α) (ha : A w) (hb : B w) (hc : C w) :
    ∃ x, A x ∧ B x ∧ C x := by
  refine ⟨w, ?_, ?_, ?_⟩
  exacts [ha, hb, hc]

/-! ### R2. `List.Perm.swap x y l` · closes: exchanging the first two elements is a reordering -/
example {α : Type} (x y : α) (l : List α) : (y :: x :: l).Perm (x :: y :: l) := by
  exact List.Perm.swap x y l

/-! ### R3. `List.pairwise_cons` · goal: `Pairwise` of `a :: l` → `a` against each later
element, and the same for `l`. `simp` applies it by itself, down to the empty list. -/
example {α : Type} (R : α → α → Prop) (a : α) (l : List α)
    (h : (∀ a' ∈ l, R a a') ∧ List.Pairwise R l) : List.Pairwise R (a :: l) := by
  rw [List.pairwise_cons]
  exact h

/-! ### R4. `simp only [play]` · goal: one step of a function defined by recursion on a list
On a concrete list, `simp [play]` takes all the steps and does the arithmetic. -/
example (x m : ℕ) (ms : List ℕ) (h : (decide (m ≤ x) && play (x + m) ms) = true) :
    play x (m :: ms) = true := by
  simp only [play]
  exact h

/-! ## Quantifiers over a concrete list -/

/-! ### R5. `simp` on `∀ x ∈ [a, b]` and `∃ x ∈ [a, b]` · goal: → `∧` and `∨` over the elements -/
example {α : Type} (P : α → Prop) (a b : α) (h : P a ∧ P b) : ∀ x ∈ [a, b], P x := by
  simp
  exact h

example {α : Type} (P : α → Prop) (a b : α) (h : P a ∨ P b) : ∃ x ∈ [a, b], P x := by
  simp
  exact h

/-! ### R6. `simp` on an equation between constructors · goal: same constructor → equal arguments
(and here `v` is then replaced by `a`); different constructors → `False` -/
example (P : ℕ → Prop) (a : ℕ) (h : P a) : ∀ v, Coin.heads a = Coin.heads v → P v := by
  simp
  exact h

example (a b : ℕ) : Coin.heads a ≠ Coin.tails b := by
  simp

/-! ## Refuting an `∃` over the orders of a list -/

/-! ### R7. `rintro ⟨x, ha, hb, hc⟩` · goal `¬∃ …` → context gains `x` and its facts, goal `False` -/
example {α : Type} (A B C : α → Prop) (h : ∀ x, A x → B x → C x → False) :
    ¬∃ x, A x ∧ B x ∧ C x := by
  rintro ⟨x, ha, hb, hc⟩
  exact h x ha hb hc

/-! ### R8. `rw [← List.mem_permutations'] at h` · context: "`s` is a reordering of `l`" → membership in
the list of all reorderings of `l` -/
example {α : Type} (s l : List α) (G : Prop) (g : s ∈ l.permutations' → G) (h : s.Perm l) : G := by
  rw [← List.mem_permutations'] at h
  exact g h

/-! ### R9. `fin_cases h` · goal list: `h : x ∈ [a, b]` → one goal per element; `h` leaves the context,
and `x` is replaced in the goal and in the other hypotheses -/
example {α : Type} (P Q : α → Prop) (a b x : α) (ha : Q a → P a) (hb : Q b → P b)
    (hq : Q x) (h : x ∈ [a, b]) : P x := by
  fin_cases h
  · exact ha hq
  · exact hb hq

/-! ### R10. `simp [D₁, D₂] at h₁ h₂` · context: evaluates both hypotheses; closes the goal if one of
them becomes `False` -/
example (a b : ℕ) (G : Prop) (g : b < a → a ≤ 3 → G) (h₁ : Guards a b)
    (h₂ : play 3 [a] = true) : G := by
  simp [Guards, play] at h₁ h₂
  exact g h₁ h₂

example (G : Prop) (h : play 0 [1] = true) : G := by
  simp [play] at h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A witness order: R1, R2, R3, R4. A player of power 5 can fight monster 5 before monster 1 -/
example : ∃ σ : List ℕ, σ.Perm [1, 5] ∧ σ.Pairwise (fun a b => ¬ Guards b a) ∧ play 5 σ = true := by
  refine ⟨[5, 1], ?_, ?_, ?_⟩
  · exact List.Perm.swap _ _ _
  · simp [Guards]
  · simp [play]

/-! ### W2. No order works: R7, R8, R9, R10. With power 4 the player must start with monster 1,
and monster 5 guards it -/
example : ¬∃ σ : List ℕ, σ.Perm [1, 5] ∧ σ.Pairwise (fun a b => ¬ Guards b a) ∧ play 4 σ = true := by
  rintro ⟨σ, hperm, hord, hwin⟩
  rw [← List.mem_permutations'] at hperm
  fin_cases hperm
  · simp [Guards] at hord
  · simp [play] at hwin

/-! ### W3. A finite check: R5, R6. If you leave out a definition, `simp` stops at its name -/
def purse : List Coin := [.heads 2, .tails 7]
example : ∀ c ∈ purse, ∀ n, c = .tails n → 5 < n ∧ ¬ IsHeads c := by
  simp [purse]
  simp [IsHeads]

example : ∀ c ∈ purse, ∀ n, c = .tails n → 5 < n ∧ ¬ IsHeads c := by
  simp [purse, IsHeads]

end M222Guide
