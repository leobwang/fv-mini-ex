/- Guide for H203 (Race freedom in a barrier interval implies schedule independence).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's: a one-address reader `Probe`, a
1-D accumulator loop `addAll` (a toy thread), and the sublist relation `Pick` (a toy inductive
relation on lists).
Assumed: Lean basics (E001–E033).
-/
import Mathlib

namespace H203Guide

/-! # Part R · Reference entries -/

/-! ## Memory updates -/

-- A toy instruction: increment address `a`.
def bump (m : ℕ → ℤ) (a : ℕ) : ℕ → ℤ := Function.update m a (m a + 1)

/-! ### R1. `unfold d at h ⊢` · goal and context: the name `d` → its body, in `h` and in the goal -/
example (m : ℕ → ℤ) (a : ℕ) (P Q : (ℕ → ℤ) → Prop) (hq : Q (bump m a))
    (h : Q (Function.update m a (m a + 1)) → P (Function.update m a (m a + 1))) : P (bump m a) := by
  unfold bump at hq ⊢
  exact h hq

/-! ### R2. `rw [Function.update_of_ne]` · goal: read the update at another address → the old value
`Function.update_of_ne : b ≠ a → Function.update m a v b = m b`. The rewrite adds the side goal
`b ≠ a` after the main goal. -/
example (m : ℕ → ℤ) (a b : ℕ) (v : ℤ) (P : ℤ → Prop) (h : P (m b)) (hab : b ≠ a) :
    P (Function.update m a v b) := by
  rw [Function.update_of_ne]
  exact h
  exact hab

/-! ### R3. `Function.update_self` · goal: read the update at the same address → the new value
`simp` applies it by itself. -/
example (m : ℕ → ℤ) (a : ℕ) (v : ℤ) (P : ℤ → Prop) (h : P v) : P (Function.update m a v a) := by
  rw [Function.update_self]
  exact h

/-! ### R4. `rw [Function.update_comm hab]` · goal: swap two updates at different addresses
`Function.update_comm : a ≠ b → update (update m a v) b w = update (update m b w) a v`. -/
example (m : ℕ → ℤ) (a b : ℕ) (v w : ℤ) (hab : a ≠ b) (P : (ℕ → ℤ) → Prop)
    (h : P (Function.update (Function.update m b w) a v)) :
    P (Function.update (Function.update m a v) b w) := by
  rw [Function.update_comm hab]
  exact h

/-! ## Read sets and `≠` -/

-- A probe reads one address `src`: two memories that agree there give the same value.
structure Probe where
  src : ℕ
  val : (ℕ → ℤ) → ℤ
  only : ∀ m m' : ℕ → ℤ, m src = m' src → val m = val m'

/-! ### R5. `apply pr.only` (a proof field of a structure) · goal: `val m = val m'` → the field's
hypothesis, with `m` and `m'` read off the goal -/
example (pr : Probe) (m m' : ℕ → ℤ) (h : m pr.src = m' pr.src) : pr.val m = pr.val m' := by
  apply pr.only
  exact h

/-! ### R6. `intro a ha` · goal `∀ a ∈ s, G a` → context gains `a` and `ha : a ∈ s` -/
example (s : Finset ℕ) (m m' : ℕ → ℤ) (h : ∀ a, m a = m' a) : ∀ a ∈ s, m a = m' a := by
  intro a ha
  exact h a

/-! ### R7. `rintro rfl` · goal `a ≠ b` (that is, `a = b → False`) → `b` replaced by `a`, goal `False` -/
example (s : Finset ℕ) (a b : ℕ) (ha : a ∈ s) (hb : b ∉ s) : a ≠ b := by
  rintro rfl
  exact hb ha

/-! ### R8. `exact hb hin` · closes `False`: `hb : b ∉ s` is the function `b ∈ s → False` -/
example (s : Finset ℕ) (b : ℕ) (hb : b ∉ s) (hin : b ∈ s) : False := by
  exact hb hin

/-! ### R9. `Ne.symm` · `hcd : c ≠ d` gives `hcd.symm : d ≠ c`, which is the goal `¬d = c` -/
example (c d : ℤ) (hcd : c ≠ d) : ¬d = c := by
  exact hcd.symm

/-! ## Running a list of steps -/

-- A toy thread: add the list's elements to an accumulator, first element first.
def addAll : List ℤ → ℤ → ℤ
  | [], a => a
  | x :: xs, a => addAll xs (a + x)

/-! ### R10. `simp only [addAll]` (a definition by pattern matching) · goal: one step
`addAll (x :: xs) a` → `addAll xs (a + x)`; `addAll [] a` → `a`. A call on a list variable such
as `addAll xs a` matches neither pattern and stays as it is. -/
example (x : ℤ) (xs : List ℤ) (a : ℤ) (P : ℤ → ℤ → Prop) (h : P (addAll xs (a + x)) (addAll xs a)) :
    P (addAll (x :: xs) a) (addAll xs a) := by
  simp only [addAll]
  exact h

/-! ### R11. `induction xs generalizing a with | nil => ?_ | cons x xs ih => ?_` · goal → two goals
`generalizing a` makes `ih` hold for every accumulator `a`, so it can be used at `a + x`. A
hypothesis that mentions `xs` would come along too and become a premise of `ih` (see R14). -/
example (P : List ℤ → ℤ → Prop) (h0 : ∀ a, P [] a)
    (hs : ∀ x xs, (∀ a, P xs a) → ∀ a, P (x :: xs) a) (xs : List ℤ) (a : ℤ) : P xs a := by
  induction xs generalizing a with
  | nil => ?_
  | cons x xs ih => ?_
  · exact h0 a
  · exact hs x xs ih a

/-! ### R12. `obtain ⟨h1, h2⟩ := h x List.mem_cons_self` · context: a `∀ y ∈ x :: xs` fact at the head
`List.mem_cons_self : x ∈ x :: xs` (its arguments are implicit). -/
example (P Q : ℤ → Prop) (x : ℤ) (xs : List ℤ) (h : ∀ y ∈ x :: xs, P y ∧ Q y) (G : Prop)
    (k : P x → Q x → G) : G := by
  obtain ⟨h1, h2⟩ := h x List.mem_cons_self
  exact k h1 h2

/-! ### R13. `fun y hy => h y (List.mem_cons_of_mem _ hy)` · context: the same fact for the tail
`List.mem_cons_of_mem x : y ∈ xs → y ∈ x :: xs`. -/
example (P : ℤ → Prop) (x : ℤ) (xs : List ℤ) (h : ∀ y ∈ x :: xs, P y) (G : Prop)
    (k : (∀ y ∈ xs, P y) → G) : G := by
  have ht : ∀ y ∈ xs, P y := fun y hy => h y (List.mem_cons_of_mem _ hy)
  exact k ht

/-! ## Inductive relations -/

-- `Pick l s`: `s` keeps some elements of `l`, in order (a sublist).
inductive Pick : List ℤ → List ℤ → Prop
  | nil : Pick [] []
  | keep {x : ℤ} {l s : List ℤ} : Pick l s → Pick (x :: l) (x :: s)
  | drop {x : ℤ} {l s : List ℤ} : Pick l s → Pick (x :: l) s

/-! ### R14. `induction hp generalizing a with | nil => ?_ | @keep x l s hp ih => ?_ | …` · goal → one
goal per constructor. `@keep x l s` names the constructor's implicit arguments. A hypothesis that
mentions the relation's lists (`hq : Q l`) is taken along by itself: in each case it is about the
bigger list, and `ih` asks for it on the smaller one. -/
example (Q : List ℤ → Prop) (R : List ℤ → ℤ → Prop) (h0 : ∀ a, R [] a)
    (hk : ∀ x l s, Q (x :: l) → (Q l → ∀ a, R s a) → ∀ a, R (x :: s) a)
    (hd : ∀ x l s, Q (x :: l) → (Q l → ∀ a, R s a) → ∀ a, R s a)
    (l s : List ℤ) (hq : Q l) (hp : Pick l s) (a : ℤ) : R s a := by
  induction hp generalizing a with
  | nil => ?_
  | @keep x l s hp ih => ?_
  | @drop x l s hp ih => ?_
  · exact h0 a
  · exact hk x l s hq ih a
  · exact hd x l s hq ih a

/-! ### R15. `refine ⟨w, .drop (.keep .nil), ?_⟩` · goal: give a witness and build a derivation
from the constructors; `.drop` is `Pick.drop`, read off the expected type. -/
example : ∃ s, Pick [1, 2] s ∧ s.length = 1 := by
  refine ⟨[2], .drop (.keep .nil), ?_⟩
  rfl

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. Moving one step past a whole loop: R11, R10, then two rewrites
`add_right_comm : a + b + c = a + c + b` has one match, `a + y + x`, on the left. -/
theorem addAll_shift (xs : List ℤ) (a y : ℤ) : addAll xs (a + y) = addAll xs a + y := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => ?_
  simp only [addAll]
  rw [add_right_comm]
  rw [ih]

/-! ### W2. Induction on a relation with a hypothesis that comes along: R14, R10, R13, R12, W1 -/
example (l s : List ℤ) (h : ∀ x ∈ l, 0 ≤ x) (hp : Pick l s) (a : ℤ) : addAll s a ≤ addAll l a := by
  induction hp generalizing a with
  | nil => exact le_rfl
  | @keep x l s hp ih =>
    simp only [addAll]
    exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) (a + x)
  | @drop x l s hp ih => ?_
  simp only [addAll]
  rw [addAll_shift]
  have h1 := h x List.mem_cons_self
  have h2 := ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) a
  linarith

/-! ### W3. Two derivations with different results: R15, then `simp` evaluates both sides -/
example : ∃ s s', Pick [1, 2] s ∧ Pick [1, 2] s' ∧ addAll s 0 ≠ addAll s' 0 := by
  refine ⟨[1], [2], .keep (.drop .nil), .drop (.keep .nil), ?_⟩
  simp [addAll]

end H203Guide
