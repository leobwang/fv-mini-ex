/- Guide for M416 (Causal handlers keep the simulation clock monotone).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal" and `G` for any goal. A hypothesis `g` or `h…` that is used in the
last line is only there to finish the example; it shows what the state became.
Part W: worked combinations on objects that are NOT the exercise's (a running sum, a list of numbers).
Assumed: Lean basics.
-/
import Mathlib

namespace M416Guide

/-! # Part R · Reference entries -/

/-! ## Induction and case splits -/

/-! ### R1. `induction n generalizing b` · goal list: one goal for `0`, one for `n + 1` with an IH
`generalizing b` makes the IH hold for EVERY `b`, not only for the `b` in the context. -/
example (P : ℕ → ℕ → Prop) (h0 : ∀ b, P 0 b) (hs : ∀ n, (∀ b, P n b) → ∀ b, P (n + 1) b)
    (n b : ℕ) : P n b := by
  induction n generalizing b with
  | zero => exact h0 b
  | succ n ih => exact hs n ih b

/-! R1, one goal at a time. Without `with`, the new names are inaccessible (`n✝`, `a✝`). -/
example (P : ℕ → ℕ → Prop) (h0 : ∀ b, P 0 b) (hs : ∀ n, (∀ b, P n b) → ∀ b, P (n + 1) b)
    (n b : ℕ) : P n b := by
  induction n generalizing b
  exact h0 _
  rename_i n ih
  exact hs n ih b

/-! ### R2. `induction xs generalizing b` on a list · goal list: one goal for `[]`, one for `x :: xs` -/
example {α : Type} (P : List α → ℕ → Prop) (h0 : ∀ b, P [] b)
    (hs : ∀ x xs, (∀ b, P xs b) → ∀ b, P (x :: xs) b) (xs : List α) (b : ℕ) : P xs b := by
  induction xs generalizing b
  exact h0 _
  rename_i x xs ih
  exact hs x xs ih b

/-! ### R3. `cases l` · goal list: one goal for `[]`, one for `x :: l`; no IH -/
example {α : Type} (P : List α → Prop) (h0 : P []) (hs : ∀ x l, P (x :: l)) (l : List α) : P l := by
  cases l with
  | nil => exact h0
  | cons x l => exact hs x l

example {α : Type} (P : List α → Prop) (h0 : P []) (hs : ∀ x l, P (x :: l)) (l : List α) : P l := by
  cases l
  exact h0
  rename_i x l
  exact hs x l

/-! ## Unfolding definitions -/

/-! ### R4. `rw [f]` for a recursive `f` · goal: one call of `f` → the right side of the matching equation
The arguments must already have the shape of an equation: `n + 1` and `a :: l`, not a variable `l`. -/
def f : ℕ → List ℕ → List ℕ
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, a :: l => (a + n) :: f n l
example (n a : ℕ) (l : List ℕ) (P : List ℕ → Prop) (h : P ((a + n) :: f n l)) :
    P (f (n + 1) (a :: l)) := by
  rw [f]
  exact h

/-! `simp [f]` unfolds too, and closes a claim about the members of an empty list. -/
example (l : List ℕ) (b : ℕ) : ∀ s ∈ f 0 l, b ≤ s := by
  simp [f]

/-! ### R5. `change T` · goal → `T`, when both are equal by unfolding definitions
A `foldl` over `x :: xs` is the `foldl` over `xs` that starts one step later. `exact`, `have` and
`obtain` accept such a term directly, without `change`. -/
def addAll (a : ℕ) (xs : List ℕ) : ℕ := xs.foldl (fun s x => s + x) a
example (a x : ℕ) (xs : List ℕ) (P : ℕ → Prop) (h : P (addAll (a + x) xs)) :
    P (addAll a (x :: xs)) := by
  change P (addAll (a + x) xs)
  exact h

/-! ### R6. `unfold D at h` · context: the name `D` in `h` → its body (`unfold D`: in the goal) -/
def Up (l : List ℕ) : Prop := l.Pairwise fun a b => a < b
example (l : List ℕ) (G : Prop) (g : (l.Pairwise fun a b => a < b) → G) (h : Up l) : G := by
  unfold Up at h
  exact g h

/-! ## Sorted lists: `List.Pairwise` -/

/-! ### R7. `rw [List.pairwise_cons]` · `(a :: l).Pairwise R` → head against tail, and the tail's `Pairwise`
Here on a hypothesis, then on the goal. -/
example {α : Type} (R : α → α → Prop) (a : α) (l : List α) (G : Prop)
    (g : (∀ b ∈ l, R a b) ∧ l.Pairwise R → G) (h : (a :: l).Pairwise R) : G := by
  rw [List.pairwise_cons] at h
  exact g h

example {α : Type} (R : α → α → Prop) (a : α) (l : List α) (h1 : ∀ b ∈ l, R a b)
    (h2 : l.Pairwise R) : (a :: l).Pairwise R := by
  rw [List.pairwise_cons]
  exact ⟨h1, h2⟩

/-! ### R8. `List.Pairwise.nil` · closes `[].Pairwise R` -/
example {α : Type} (R : α → α → Prop) : ([] : List α).Pairwise R := by
  exact List.Pairwise.nil

/-! ## Membership -/

/-! ### R9. `rw [List.mem_cons]` · `s ∈ a :: l` → `s = a ∨ s ∈ l` (in the goal, or `at h`) -/
example {α : Type} (s a : α) (l : List α) (G : Prop) (g : s = a ∨ s ∈ l → G) (h : s ∈ a :: l) :
    G := by
  rw [List.mem_cons] at h
  exact g h

/-! ### R10. `rcases h with rfl | h` · goal list: one goal per side of `∨`
`rfl` uses the equation at once: the variable `s` is replaced everywhere. Write a name to keep it. -/
example (s a : ℕ) (B : Prop) (P : ℕ → Prop) (g1 : P (a + 1)) (g2 : B → P s) (h : s = a + 1 ∨ B) :
    P s := by
  rcases h with rfl | h
  exact g1
  exact g2 h

/-! ### R11. `List.mem_cons_self` · proves `a ∈ a :: l`; use it to apply a `∀ y ∈ a :: l` to the head -/
example {α : Type} (Q : α → Prop) (a : α) (l : List α) (G : Prop) (g : Q a → G)
    (h : ∀ y ∈ a :: l, Q y) : G := by
  have ha := h a List.mem_cons_self
  exact g ha

/-! ## Using facts -/

/-! ### R12. `obtain ⟨h1, h2⟩ := h` · context: a conjunction → its parts -/
example (A B G : Prop) (g : A → B → G) (h : A ∧ B) : G := by
  obtain ⟨h1, h2⟩ := h
  exact g h1 h2

/-! ### R13. `have h := ih c hc` · context gains the IH at a value `c` that you choose
`hc` proves the premise of the IH for that `c`. -/
example (A B : ℕ → Prop) (c : ℕ) (G : Prop) (g : B c → G) (ih : ∀ b, A b → B b) (hc : A c) : G := by
  have h := ih c hc
  exact g h

/-! ## Closing goals -/

/-! ### R14. `tauto` · closes a goal that follows by `∧`, `∨`, `¬`, `→` alone -/
example (A B C : Prop) (h : (A ∨ B) ∨ C) : B ∨ C ∨ A := by
  tauto

/-! ### R15. `omega` · closes linear `=`, `≤`, `<` goals over `ℕ` and `ℤ`, from the context -/
example (p : ℕ × ℕ) (a s : ℕ) (h1 : a ≤ p.1) (h2 : p.1 ≤ s) : a ≤ s := by
  omega

/-! ## Witnesses -/

/-! ### R16. `refine ⟨a, k, ?_, ?_⟩` · goal: `∃ x f, A x ∧ B x f` → the two claims about your `a` and `k` -/
example {α β : Type} (A : α → Prop) (B : α → (α → β) → Prop) (a : α) (k : α → β) (ha : A a)
    (hb : B a k) : ∃ (x : α) (f : α → β), A x ∧ B x f := by
  refine ⟨a, k, ?_, ?_⟩
  exact ha
  exact hb

/-! ### R17. `decide` · closes a concrete claim by computing it; no variables may be left -/
example : ¬ [2, 1].Pairwise (· < ·) := by
  decide

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A fold, for every start value: R2, R4, R5, IH at a new value, R15
Without `generalizing a` the IH speaks about `addAll a xs` only, and `rw [ih]` fails. -/
example (xs : List ℕ) (a : ℕ) : addAll a xs = a + xs.sum := by
  induction xs generalizing a
  simp [addAll]
  rename_i x xs ih
  change addAll (a + x) xs = a + (x :: xs).sum
  rw [ih, List.sum_cons]
  omega

/-! ### W2. Take a sorted list apart and build another one: R7, R12, R7, R9, R14 -/
example (a b : ℕ) (l : List ℕ) (h : (a :: b :: l).Pairwise (· ≤ ·)) : (a :: l).Pairwise (· ≤ ·) := by
  rw [List.pairwise_cons] at h
  obtain ⟨ha, hbl⟩ := h
  rw [List.pairwise_cons] at hbl
  rw [List.pairwise_cons]
  refine ⟨fun y hy => ?_, hbl.2⟩
  apply ha
  rw [List.mem_cons]
  tauto

/-! ### W3. A list and a function as a counterexample: R16, R6, R17
`decide` does not look inside `Up`, so unfold it first. -/
example : ∃ (l : List ℕ) (k : ℕ → ℕ), Up l ∧ ¬ (l.map k).Pairwise (· < ·) := by
  refine ⟨[3, 5], fun _ => 7, ?_, ?_⟩
  · unfold Up
    decide
  · decide

end M416Guide
