/- Guide for M220 (OR-set: fresh tags make a concurrent add win).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal", `G` for a goal the step leaves alone. A hypothesis named `g` in
an entry is only there to finish the example.
The entries that need a protocol use the guide's own toy, NOT the exercise's OR-set: four boxes of
numbers. `Move` is its step relation, `CanReach` its reachable states.
Part W: the whole proof pattern on that toy, and how its invariant was found.
Assumed: Lean basics up to E033, in particular `structure`, `inductive`, `induction` and `cases`.
-/
import Mathlib

namespace M220Guide

/-- Toy state: four boxes, each holding a finite set of numbers. -/
structure Boxes where
  box : Fin 4 → Finset ℕ

/-- Put `0` into box `k`. -/
def putZero (b : Boxes) (k : Fin 4) : Boxes :=
  { box := Function.update b.box k (insert 0 (b.box k)) }

/-- Put `n + 2` into box `k`. -/
def putNext (b : Boxes) (k : Fin 4) (n : ℕ) : Boxes :=
  { box := Function.update b.box k (insert (n + 2) (b.box k)) }

/-- Copy everything in box `l` into box `k`. -/
def pour (b : Boxes) (k l : Fin 4) : Boxes :=
  { box := Function.update b.box k (b.box k ∪ b.box l) }

/-- Toy start: all boxes are empty. -/
def Start (b : Boxes) : Prop := ∀ k, b.box k = ∅

/-- Toy steps. `next` needs a number `n` that is already in the box. -/
inductive Move (b : Boxes) : Boxes → Prop
  | zero (k : Fin 4) : Move b (putZero b k)
  | next (k : Fin 4) (n : ℕ) (h : n ∈ b.box k) : Move b (putNext b k n)
  | pour (k l : Fin 4) : Move b (pour b k l)

/-- A run of zero or more steps leads from a start state to `b`. -/
def CanReach (b : Boxes) : Prop := ∃ b₀, Start b₀ ∧ Relation.ReflTransGen Move b₀ b

/-- Toy invariant: every number in every box is even. -/
def AllEven (b : Boxes) : Prop := ∀ (k : Fin 4) (n : ℕ), n ∈ b.box k → n % 2 = 0

/-! # Part R · Reference entries -/

/-! ## Induction over a run -/

/-! ### R1. `obtain ⟨x, ha, hb⟩ := h` · context: `h : ∃ x, A x ∧ B x` → `x`, `ha : A x`, `hb : B x` -/
example {α : Type} (A B : α → Prop) (G : Prop) (h : ∃ x, A x ∧ B x) (g : ∀ x, A x → B x → G) : G := by
  obtain ⟨x, ha, hb⟩ := h
  exact g x ha hb

/-! ### R2. `induction hr with | refl => ?_ | tail _ hstep ih => ?_` · goal list: one goal per rule
`Relation.ReflTransGen r a b`: finitely many `r`-steps lead from `a` to `b`. Its two rules are `refl`
(zero steps) and `tail` (a run to `b✝`, then one step `r b✝ c✝`). `ih` is the goal for `b✝`. -/
example {α : Type} (r : α → α → Prop) (P : α → Prop) (a b : α) (g₀ : P a)
    (g : ∀ x y, r x y → P x → P y) (hr : Relation.ReflTransGen r a b) : P b := by
  induction hr with
  | refl => ?_
  | tail _ hstep ih => ?_
  · exact g₀
  · exact g _ _ hstep ih

/-! ### R3. `intro k n hn` · goal: a named `∀ …, A → B` → its conclusion; context gains the rest
`AllEven b` is a name for a `∀`; `intro` looks through the name, so no `unfold` is needed. -/
example (b : Boxes) (g : ∀ k, ∀ n ∈ b.box k, n % 2 = 0) : AllEven b := by
  intro k n hn
  exact g k n hn

/-! ### R4. `simp [he] at h` · closes the goal when `h` simplifies to `False` -/
example {α : Type} (S T : Finset α) (a : α) (G : Prop) (he : S = ∅ ∧ T = ∅) (h : a ∈ S ∨ a ∈ T) :
    G := by
  simp [he] at h

/-! ## One step of the protocol -/

/-! ### R5. `cases hstep with | zero k => ?_ | …` · goal list: one goal per action
The next state `b'` is replaced by the state that the action builds. -/
example (b b' : Boxes) (P : Boxes → Prop) (hstep : Move b b') (g₁ : ∀ k, P (putZero b k))
    (g₂ : ∀ k n, P (putNext b k n)) (g₃ : ∀ k l, P (pour b k l)) : P b' := by
  cases hstep with
  | zero k => ?_
  | next k n h => ?_
  | pour k l => ?_
  · exact g₁ k
  · exact g₂ k n
  · exact g₃ k l

/-! ### R6. `have hk := ih k n` · context gains the invariant of the old state at `k` and `n` -/
example (b : Boxes) (k : Fin 4) (n : ℕ) (G : Prop) (ih : AllEven b)
    (g : (n ∈ b.box k → n % 2 = 0) → G) : G := by
  have hk := ih k n
  exact g hk

/-! ### R7. `simp only [step, Function.update_apply] at h` · context: the new state at `k` → an `if`
`Function.update f i v` is `f` with the value at `i` replaced by `v`. The lemma is
`Function.update f i v k = if k = i then v else f k`. -/
example (b : Boxes) (i l k : Fin 4) (n : ℕ) (G : Prop) (h : n ∈ (pour b i l).box k)
    (g : (n ∈ if k = i then b.box i ∪ b.box l else b.box k) → G) : G := by
  simp only [pour, Function.update_apply] at h
  exact g h

/-! ### R8. `split at h` · goal list: one goal per branch of the `if` in `h`
The condition enters the context without a name (`h✝`). -/
example {α : Type} (S T : Finset α) (a : α) (i k : Fin 4) (G : Prop) (h : a ∈ if k = i then S else T)
    (g₁ : k = i → a ∈ S → G) (g₂ : ¬k = i → a ∈ T → G) : G := by
  split at h
  · exact g₁ (by assumption) h
  · exact g₂ (by assumption) h

/-! ## Membership in a built set -/

/-! ### R9. `Finset.mem_insert` · context: `a ∈ insert b S` → `a = b ∨ a ∈ S` -/
example {α : Type} [DecidableEq α] (S : Finset α) (a b : α) (G : Prop) (h : a ∈ insert b S)
    (g : a = b ∨ a ∈ S → G) : G := by
  simp only [Finset.mem_insert] at h
  exact g h

/-! ### R10. `Finset.mem_union` · context: `a ∈ S ∪ T` → `a ∈ S ∨ a ∈ T` -/
example {α : Type} [DecidableEq α] (S T : Finset α) (a : α) (G : Prop) (h : a ∈ S ∪ T)
    (g : a ∈ S ∨ a ∈ T → G) : G := by
  simp only [Finset.mem_union] at h
  exact g h

/-! ### R11. `Finset.mem_filter` · context: membership in a filtered set → an `∧` -/
example {α : Type} (S : Finset α) (q : α → Prop) [DecidablePred q] (a : α) (G : Prop)
    (h : a ∈ S.filter (fun c => q c)) (g : a ∈ S ∧ q a → G) : G := by
  simp only [Finset.mem_filter] at h
  exact g h

/-! ### R12. `grind` · closes a goal by cases on `∨`, equalities and linear arithmetic -/
example (S T : Finset ℕ) (a b c : ℕ) (h₁ : a ∈ S → a < c) (h₂ : a ∈ T → a < c)
    (h : (a = b ∨ a ∈ S) ∨ a ∈ T) (hb : b = c) : a < c + 1 := by
  grind

/-! It also refutes: `h` says that a member would be below itself. -/
example (S T : Finset ℕ) (a : ℕ) (h : a ∈ S ∨ a ∈ T → a < a) : a ∉ S ∧ a ∉ T := by
  grind

/-! ## Computing a final state -/

/-! ### R13. `refine ⟨t, ?_, ?_⟩` · goal: `∃ t, A t ∧ B t` → the two goals `A t` and `B t` -/
example {α : Type} (A B : α → Prop) (t : α) (ha : A t) (hb : B t) : ∃ y, A y ∧ B y := by
  refine ⟨t, ?_, ?_⟩
  · exact ha
  · exact hb

/-! ### R14. `simp [steps, h, h.symm]` · goal: nested updates → the sets of the old state
`h : k ≠ l` decides `k = l`, and `h.symm : l ≠ k` decides `l = k`. -/
example (b : Boxes) (k l : Fin 4) (h : k ≠ l) (g : 7 ∉ b.box k ∧ 7 ∉ b.box l) :
    7 ∉ (pour (putNext (putZero b k) l 3) k l).box k := by
  simp [pour, putNext, putZero, h, h.symm]
  exact g

/-! # Part W · Worked combinations (on the boxes, not the exercise's OR-set) -/

/-! ### W1. The invariant holds in every reachable state: R1, R2, then R3, R4 (start), R5–R12 (steps) -/
theorem allEven_of_canReach (b : Boxes) (hb : CanReach b) : AllEven b := by
  obtain ⟨b₀, h₀, hr⟩ := hb
  induction hr with
  | refl => ?_
  | tail _ hstep ih => ?_
  · intro k n hn
    simp [h₀ k] at hn
  cases hstep with
  | zero i => ?_
  | next i m h => ?_
  | pour i l => ?_
  · intro k n hn
    have hk := ih k n
    simp only [putZero, Function.update_apply] at hn
    split at hn
    · simp only [Finset.mem_insert] at hn
      grind
    · grind
  · intro k n hn
    have hk := ih k n
    have hm := ih i m h
    simp only [putNext, Function.update_apply] at hn
    split at hn
    · simp only [Finset.mem_insert] at hn
      grind
    · grind
  · intro k n hn
    have hk := ih k n
    have hl := ih l n
    simp only [pour, Function.update_apply] at hn
    split at hn
    · simp only [Finset.mem_union] at hn
      grind
    · grind

/-! ### W2. Why `AllEven`: the wanted fact "no box holds 7" is true but not inductive
`next` breaks it: a box that holds 5 has no 7, and one step later it has. -/
example : ∃ b b' : Boxes, (∀ k, 7 ∉ b.box k) ∧ Move b b' ∧ 7 ∈ b'.box 0 := by
  refine ⟨{ box := fun _ => {5} }, putNext { box := fun _ => {5} } 0 5, ?_, ?_, ?_⟩
  · simp
  · exact Move.next 0 5 (by simp)
  · simp [putNext]

/-! The stronger `AllEven` rules out the 5 as well, is kept by every step (W1), and gives the fact. -/
example (b : Boxes) (hb : CanReach b) (k l : Fin 4) : 7 ∉ b.box k ∧ 7 ∉ b.box l := by
  have hinv := allEven_of_canReach b hb
  have h₁ := hinv k 7
  have h₂ := hinv l 7
  grind

end M220Guide
