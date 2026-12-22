/- Guide for H132 (Chandy-Lamport snapshots are consistent).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis named `g` in an entry is only there to finish the example.
The entries that need a protocol use the guide's own toy, NOT the exercise's snapshot: a post office
with four counters. The line at a counter is a list of ticket numbers, first customer at the head, and
the number 0 is a closing sign. A clerk who meets the sign closes the counter: he never looks at the
clock. `Work` is the toy's step relation and `CanReach` its reachable states.
Part W: finding an invariant, two lemmas about one list, and the whole proof pattern on that toy.
Assumed: Lean basics up to E033, in particular `structure`, `inductive`, `induction`, `cases`, lists.
-/
import Mathlib

namespace H132Guide

/-- Toy state: the line at each counter, which counters are closed, and whether it is evening. -/
structure Office where
  line : Fin 4 → List ℕ
  closed : Fin 4 → Bool
  evening : Bool

/-- Toy start: nobody waits, no counter is closed, it is not evening. -/
def Morning (d : Office) : Prop :=
  (∀ k, d.line k = []) ∧ (∀ k, d.closed k = false) ∧ d.evening = false

/-- The evening bell: every line gets the closing sign 0 at its end. -/
def ring (d : Office) : Office := { d with evening := true, line := fun k => d.line k ++ [0] }

/-- Toy steps: a customer joins a line, the bell rings, a customer is served, a clerk meets the sign. -/
inductive Work (d : Office) : Office → Prop
  | join (k : Fin 4) (x : ℕ) (h : 0 < x) :
      Work d { d with line := Function.update d.line k (d.line k ++ [x]) }
  | bell (h : d.evening = false) : Work d (ring d)
  | serve (k : Fin 4) (x : ℕ) (rest : List ℕ) (h : d.line k = x :: rest) (hx : 0 < x) :
      Work d { d with line := Function.update d.line k rest }
  | close (k : Fin 4) (rest : List ℕ) (h : d.line k = 0 :: rest) :
      Work d { d with
        line := Function.update d.line k rest
        closed := Function.update d.closed k true }

/-- A run of zero or more steps leads from a start state to `d`. -/
def CanReach (d : Office) : Prop := ∃ d₀, Morning d₀ ∧ Relation.ReflTransGen Work d₀ d

/-- What we want to know in the toy: no counter closes before the evening. -/
def Wanted (d : Office) : Prop := ∀ k, d.closed k = true → d.evening = true

/-- The toy's inductive invariant: `Wanted`, and a sign in a line means that it is evening. -/
def Sound (d : Office) : Prop :=
  (∀ k, d.closed k = true → d.evening = true) ∧ (∀ k, 0 ∈ d.line k → d.evening = true)

/-! # Part R · Reference entries -/

/-! ## The induction over a run -/

/-! ### R1. `obtain ⟨x, ha, hb⟩ := h` · context: `h : ∃ x, A x ∧ B x` → `x`, `ha : A x`, `hb : B x` -/
example {α : Type} (A B : α → Prop) (G : Prop) (h : ∃ x, A x ∧ B x) (g : ∀ x, A x → B x → G) : G := by
  obtain ⟨x, ha, hb⟩ := h
  exact g x ha hb

/-! `obtain` also looks through a definition: `Sound d` is a name for an `∧` of two facts. -/
example (d : Office) (G : Prop) (h : Sound d)
    (g : (∀ k, d.closed k = true → d.evening = true) → (∀ k, 0 ∈ d.line k → d.evening = true) → G) :
    G := by
  obtain ⟨hc, hz⟩ := h
  exact g hc hz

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

/-! ### R3. `simp [D, h₁, h₂, …]` · closes the start state: unfolds `D`, then uses every fact about it
`0 ∈ []` is false and `false = true` is false, so both implications in `Sound` hold. -/
example (d : Office) (hl : ∀ k, d.line k = []) (hc : ∀ k, d.closed k = false)
    (he : d.evening = false) : Sound d := by
  simp [Sound, hl, hc, he]

/-! ## One step of the protocol -/

/-! ### R4. `cases hstep with | join k x h => ?_ | …` · goal list: one goal per step of the protocol
The next state `d'` is replaced by the state the step builds, and the guards enter the context. A state
built by a definition, such as `ring d`, stays folded. -/
example (d d' : Office) (P : Office → Prop) (hstep : Work d d')
    (g₁ : ∀ k x, P { d with line := Function.update d.line k (d.line k ++ [x]) })
    (g₂ : P (ring d))
    (g₃ : ∀ k rest, P { d with line := Function.update d.line k rest })
    (g₄ : ∀ k rest, P { d with
      line := Function.update d.line k rest, closed := Function.update d.closed k true }) : P d' := by
  cases hstep with
  | join k x h => ?_
  | bell h => ?_
  | serve k x rest h hx => ?_
  | close k rest h => ?_
  · exact g₁ k x
  · exact g₂
  · exact g₃ k rest
  · exact g₄ k rest

/-! ### R5. `refine ⟨h, ?_⟩` · goal: a defined name for `A ∧ B` → only the conjuncts marked `?_`
Put a proof you already have in its place, and `?_` for each conjunct that is left. -/
example (d : Office) (h : ∀ k, d.closed k = true → d.evening = true)
    (g : ∀ k, 0 ∈ d.line k → d.evening = true) : Sound d := by
  refine ⟨h, ?_⟩
  exact g

/-! ### R6. `simp only [D, Function.update_apply]` · goal: a field of the new state → its value
It unfolds the definition `D` that builds the state, and reads the field. -/
example (d : Office) (k : Fin 4) (P : List ℕ → Prop) (g : P (d.line k ++ [0])) :
    P ((ring d).line k) := by
  simp only [ring]
  exact g

/-! `Function.update f k v` is `f` with the value at `k` replaced by `v`. The lemma
`Function.update_apply` says `Function.update f k v i = if i = k then v else f i`. -/
example (f : Fin 4 → Bool) (k i : Fin 4) (v : Bool) (P : Bool → Prop)
    (g : P (if i = k then v else f i)) : P (Function.update f k v i) := by
  simp only [Function.update_apply]
  exact g

/-! ### R7. `by_cases h : i = k`, then `subst h` · goal list: one goal with `h`, one with `¬h`
`subst` then removes the variable `k` and writes `i` for it everywhere. -/
example (P : Fin 4 → Fin 4 → Prop) (i k : Fin 4) (g₁ : ∀ i, P i i) (g₂ : i ≠ k → P i k) : P i k := by
  by_cases h : i = k
  · rw [← h]
    exact g₁ i
  · exact g₂ h

example (P : Fin 4 → Fin 4 → Prop) (i k : Fin 4) (h : i = k) (g : P i i) : P i k := by
  subst h
  exact g

/-! ### R8. `grind` · closes a goal by case splits and equalities
It splits every `if`, uses the hypotheses (those that start with `∀` too), and computes with lists:
`x :: l = y :: l'` means `x = y` and `l = l'`, and `z ∈ l ++ [x]` means `z ∈ l` or `z = x`. -/
example (l l' : List ℕ) (i k : Fin 4) (h : ∀ x ∈ l, 0 < x) (h' : ∀ x ∈ l', 0 < x) :
    ∀ x ∈ (if i = k then l ++ [7] else l'), 0 < x := by
  grind

/-! ## Lists that are split at one element -/

/-! ### R9. `refine ⟨l, [], ?_, ?_⟩` · goal: "there is a split" → the two facts about your split
`l = xs ++ m :: ys` says: `m` is in `l`, `xs` is in front of it, and `ys` is behind it. For a list that
ends in `m`, nothing is behind. -/
example {α : Type} (l : List α) (m : α) (A : List α → Prop) (g : A l) :
    ∃ xs ys, l ++ [m] = xs ++ m :: ys ∧ A xs := by
  refine ⟨l, [], ?_, ?_⟩
  · rfl
  · exact g

/-! ### R10. `cases xs with | nil => ?_ | cons x xs => ?_` · goal list: `xs` is empty, or it has a head
With the same list written in two ways, `he` then compares the two heads: `a = m`, or `a = x`. -/
example {α : Type} (a m : α) (l xs ys : List α) (G : Prop) (he : a :: l = xs ++ m :: ys)
    (g₁ : a = m → G) (g₂ : ∀ x, a = x → G) : G := by
  cases xs with
  | nil => ?_
  | cons x xs => ?_
  · exact g₁ (by grind)
  · exact g₂ x (by grind)

/-! ### R11. `have h₁ := h x (by simp [he])` · context gains a `∀ z ∈ l, …` fact at one member `x`
`(by simp [he])` proves `x ∈ l`. `grind` often misses this step: it does not see that the head of the
list is a member. -/
example {α : Type} (A : α → Prop) (l rest : List α) (x : α) (G : Prop) (h : ∀ z ∈ l, A z)
    (he : l = x :: rest) (g : A x → G) : G := by
  have h₁ := h x (by simp [he])
  exact g h₁

/-! ## Flags and contradictions -/

/-! ### R12. `cases hb : f i with | true => ?_ | false => ?_` · goal list: one goal per value of a flag
Each goal has `true` or `false` in place of `f i`, and `hb` remembers which. -/
example (f : Fin 4 → Bool) (i : Fin 4) (P : Bool → Prop) (g₁ : f i = true → P true)
    (g₂ : f i = false → P false) : P (f i) := by
  cases hb : f i with
  | true => ?_
  | false => ?_
  · exact g₁ hb
  · exact g₂ hb

/-! ### R13. `exact absurd h h'` · closes any goal from `h : A` and `h' : ¬A`
`x ∉ l` means `¬(x ∈ l)`. -/
example (x : ℕ) (l : List ℕ) (G : Prop) (h : x ∈ l) (h' : x ∉ l) : G := by
  exact absurd h h'

/-! # Part W · Worked combinations (on the post office and on lists of numbers) -/

/-! ### W1. Why `Wanted` alone is not inductive: the step `close` gets stuck
The clerk met the sign, but `ih : Wanted d` says nothing about the lines. The goal that is left asks
for the missing fact: a sign in a line means that it is evening. Here `g` supplies it. A real proof
must put it into the invariant, as `Sound` does. `case neg => …` proves the goal with `¬i = k` first. -/
example (d : Office) (k : Fin 4) (rest : List ℕ) (h : d.line k = 0 :: rest) (ih : Wanted d)
    (g : d.evening = true) :
    Wanted { d with
      line := Function.update d.line k rest, closed := Function.update d.closed k true } := by
  intro i
  simp only [Function.update_apply]
  by_cases hik : i = k
  case neg =>
    have h₁ := ih i
    grind
  subst hik
  intro _
  exact g

/-! ### W2. One list written in two ways: R10, then R11, then R8
In front of the 9 there are only 5s, and the list starts with `a`. Then `a` is 5 or 9. -/
example (a : ℕ) (l xs ys : List ℕ) (he : a :: l = xs ++ 9 :: ys) (hx : ∀ x ∈ xs, x = 5) :
    a = 5 ∨ a = 9 := by
  cases xs with
  | nil => ?_
  | cons x xs => ?_
  · grind
  have h₁ := hx x (by simp)
  grind

/-! ### W3. The stronger invariant is kept by every step: R1, R4, then R5, R6 and R8
In `close`, first the fact that it is evening, because the sign is in the line (R11). -/
theorem sound_step (d d' : Office) (hd : Sound d) (hstep : Work d d') : Sound d' := by
  obtain ⟨hc, hz⟩ := hd
  cases hstep with
  | join k x h => ?_
  | bell h => ?_
  | serve k x rest h hx => ?_
  | close k rest h => ?_
  · refine ⟨hc, ?_⟩
    intro i
    simp only [Function.update_apply]
    grind
  · simp [Sound, ring]
  · refine ⟨hc, ?_⟩
    intro i
    simp only [Function.update_apply]
    grind
  · have he : d.evening = true := hz k (by simp [h])
    simp [Sound, he]

/-! ### W4. The invariant holds in every reachable state: R1, R2, then R3 and W3 -/
theorem sound_of_canReach (d : Office) (hd : CanReach d) : Sound d := by
  obtain ⟨d₀, h₀, hr⟩ := hd
  induction hr with
  | refl => ?_
  | tail _ hstep ih => ?_
  · obtain ⟨hl, hc, he⟩ := h₀
    simp [Sound, hl, hc, he]
  · exact sound_step _ _ ih hstep

end H132Guide
