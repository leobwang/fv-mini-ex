/- Guide for M229 (Next hops chosen on shortest paths cannot loop).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Some entries use a toy: a machine that makes parts until it breaks, and then stays broken.
Part W: worked combinations on that toy (NOT the exercise's network).
Assumed: Lean basics.
-/
import Mathlib

namespace M229Guide

/-- Toy machine: `f x` is the state one minute after state `x`, `m x` counts the parts made so far, and
`B x` says that the machine is broken. A broken machine stays broken; a working one makes some parts. -/
def Works {α : Type} (f : α → α) (m : α → ℕ) (B : α → Prop) : Prop :=
  (∀ x, B x → B (f x)) ∧ ∀ x, ¬B x → m x < m (f x)

/-! # Part R · Reference entries -/

/-! ## Before the induction -/

/-! ### R1. `obtain ⟨h1, h2⟩ := h` · context: `h : A ∧ B` → `h1 : A`, `h2 : B`
It also works when `h` is stated with a definition that unfolds to an `∧`. Write `_` for a part you
do not need. -/
example {α : Type} (f : α → α) (m : α → ℕ) (B : α → Prop) (G : Prop)
    (g : (∀ x, B x → B (f x)) → (∀ x, ¬B x → m x < m (f x)) → G) (h : Works f m B) : G := by
  obtain ⟨hB, hm⟩ := h
  exact g hB hm

/-! ## Induction on the number of steps -/

/-! ### R2. `induction k with | zero => … | succ k ih => …` · goal → two goals
`ih` is the claim for `k`; the goal is the claim for `k + 1`. After each `=>` you can write the tactics for
that case. The guide writes `?_` there instead: "prove this case next". -/
example (Q : ℕ → Prop) (h0 : Q 0) (hs : ∀ k, Q k → Q (k + 1)) (k : ℕ) : Q k := by
  induction k with
  | zero => ?_
  | succ k ih => ?_
  · exact h0
  · exact hs k ih

/-! ### R3. `left`, `right` · goal: `A ∨ B` → `A`, or `A ∨ B` → `B` -/
example (A B : Prop) (h : A) : A ∨ B := by
  left
  exact h

example (A B : Prop) (h : B) : A ∨ B := by
  right
  exact h

/-! ### R4. `exact le_rfl` · closes `a ≤ a`, also when the two sides are equal only by computation
`f^[0] x` computes to `x`, and `n + 0` computes to `n`. -/
example {α : Type} (f : α → α) (m : α → ℕ) (x : α) : m (f^[0] x) + 0 ≤ m x := by
  exact le_rfl

/-! ### R5. `Function.iterate_succ_apply'` · goal: `f^[k + 1] x` → `f (f^[k] x)`
Mind the prime. `Function.iterate_succ_apply` gives `f^[k] (f x)`: the first step is split off, not the
last one, and an induction hypothesis about `f^[k] x` no longer fits. -/
example {α : Type} (f : α → α) (x : α) (k : ℕ) (P : α → Prop) (h : P (f (f^[k] x))) :
    P (f^[k + 1] x) := by
  rw [Function.iterate_succ_apply']
  exact h

/-! ### R6. `by_cases hw : A` · goal → two goals: one with `hw : A`, one with `hw : ¬A` -/
example (A G : Prop) (h1 : A → G) (h2 : ¬A → G) : G := by
  by_cases hw : A
  · exact h1 hw
  · exact h2 hw

/-! ## Collecting facts for `omega` -/

/-! ### R7. `have hb := h.resolve_left hn` · context: from `h : A ∨ B` and `hn : ¬A`, gains `hb : B` -/
example (A B G : Prop) (g : B → G) (h : A ∨ B) (hn : ¬A) : G := by
  have hb := h.resolve_left hn
  exact g hb

/-! ### R8. `have h1 := h _ hx` · context gains a "for every" fact, applied to one element
Lean reads the `_` off the type of `hx`. Without such a `hx`, write the element yourself. -/
example {α : Type} (Q R : α → Prop) (G : Prop) (x : α) (g : R x → G) (h : ∀ y, Q y → R y)
    (hx : Q x) : G := by
  have h1 := h _ hx
  exact g h1

example {α : Type} (r : α → α → ℕ) (G : Prop) (x y : α) (g : 0 < r x y → G)
    (h : ∀ a b, 0 < r a b) : G := by
  have h1 := h x y
  exact g h1

/-! ### R9. `omega` · closes linear arithmetic over `ℕ`; a term such as `m x` counts as an unknown number
It uses the hypotheses that are `=`, `≤`, `<` between numbers, also under `¬`, `∧` and `∨`. It does not apply
a `∀` hypothesis: apply it first (R8). It also closes any goal when the numbers in the hypotheses contradict each other. -/
example {α : Type} (m : α → ℕ) (x y : α) (r k n : ℕ) (h1 : m x + k ≤ n) (h2 : m x = r + m y)
    (h3 : 0 < r) : m y + (k + 1) ≤ n := by
  omega

example (n k : ℕ) (G : Prop) (hk : 0 < k) (h : n + k ≤ n) : G := by
  omega

/-! ## Using the general fact -/

/-! ### R10. `rcases h x n with h1 | h1` · goal → two goals, one per side of the `∨`
`h x n` is the general fact, applied to the `x` and `n` you need. -/
example {α : Type} (A B : α → ℕ → Prop) (G : Prop) (x : α) (n : ℕ) (g1 : A x n → G)
    (g2 : B x n → G) (h : ∀ y k, A y k ∨ B y k) : G := by
  rcases h x n with h1 | h1
  · exact g1 h1
  · exact g2 h1

/-! ### R11. `by_contra hn` · goal: `A` → `False`; context gains `hn : ¬A` -/
example (A : Prop) (h : ¬A → False) : A := by
  by_contra hn
  exact h hn

/-! ### R12. `rw [hv] at h` · context: replaces the left side of `hv` by the right side inside `h` -/
example {α : Type} (f : α → α) (x : α) (k : ℕ) (P : α → Prop) (G : Prop) (g : P x → G)
    (hv : f^[k] x = x) (h : P (f^[k] x)) : G := by
  rw [hv] at h
  exact g h

/-! ## A concrete example of an `∃` -/

/-! ### R13. `refine ⟨a, b, ?_, ?_⟩` · goal: `∃ x y, A ∧ B` → `A` and `B` for the given `a`, `b`
`fun _ => 0` is a constant function. `![a, b]` is the function on `Fin 2` with values `a` at 0, `b` at 1. -/
example (Q : (Fin 2 → ℕ) → Prop) (R : (Fin 2 → Fin 2) → Prop) (h1 : Q fun _ => 0) (h2 : R ![1, 1]) :
    ∃ w g, Q w ∧ R g := by
  refine ⟨fun _ => 0, ![1, 1], ?_, ?_⟩
  · exact h1
  · exact h2

/-! ### R14. `decide` · closes a finite computation, `∀` over `Fin n` included
It does not look inside your own definitions: `unfold` them first. -/
def Flat (w : Fin 2 → ℕ) : Prop := ∀ i j, w i = w j
example : Flat ![4, 4] := by
  unfold Flat
  decide

example : (![1, 1] : Fin 2 → Fin 2)^[3] 0 = 1 := by
  decide

/-! # Part W · Worked combinations (the machine, not the exercise's network) -/

/-! ### W1. Induction over the steps when nothing can stop them: R2, R4, R5, R8, R9 -/
example {α : Type} (f : α → α) (m : α → ℕ) (hm : ∀ x, m x + 2 ≤ m (f x)) (x : α) (k : ℕ) :
    m x + 2 * k ≤ m (f^[k] x) := by
  induction k with
  | zero => ?_
  | succ k ih => ?_
  · exact le_rfl
  rw [Function.iterate_succ_apply']
  have h1 := hm (f^[k] x)
  omega

/-! ### W2. With a stopping condition the claim is an `∨`: R2, R3, R5, R6, R7, R8
`Q x` says that the machine is clean. A working minute keeps it clean; nothing is known about the minute in
which it breaks. So after `k` minutes it is broken or clean. Nothing is counted here. -/
example {α : Type} (f : α → α) (B Q : α → Prop) (hB : ∀ x, B x → B (f x))
    (hQ : ∀ x, ¬B x → Q x → Q (f x)) (x : α) (h0 : Q x) (k : ℕ) : B (f^[k] x) ∨ Q (f^[k] x) := by
  induction k with
  | zero => ?_
  | succ k ih => ?_
  · right
    exact h0
  rw [Function.iterate_succ_apply']
  by_cases hw : B (f^[k] x)
  · left
    exact hB _ hw
  right
  have hq := ih.resolve_left hw
  exact hQ _ hw hq

/-! ### W3. Choosing the number in a general fact: R10, R8, R9
A machine that never makes more than `n` parts breaks at some point. `n + 1` minutes are enough. -/
example {α : Type} (f : α → α) (m : α → ℕ) (B : α → Prop) (x : α) (n : ℕ) (hn : ∀ y, m y ≤ n)
    (key : ∀ k, B (f^[k] x) ∨ m x + k ≤ m (f^[k] x)) : ∃ k, B (f^[k] x) := by
  refine ⟨n + 1, ?_⟩
  rcases key (n + 1) with h | h
  · exact h
  have h1 := hn (f^[n + 1] x)
  omega

end M229Guide
