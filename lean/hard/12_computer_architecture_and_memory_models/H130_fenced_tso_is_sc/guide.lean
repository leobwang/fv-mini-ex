/- Guide for H130 (Fence before every load makes TSO sequentially consistent).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis named `g`, `g₁`, `g₂`, … in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on the guide's own toys, NOT the exercise's machines: two hand cranks
(`Cranks`, `Turn`), and a counter that shows the full turns of each (`Count`, `Inc`, `shown`).
Assumed: Lean basics up to E033, in particular `structure`, `inductive`, `induction` and `cases`.
-/
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic.Convert

namespace H130Guide

/-- Toy machine: two cranks. `half i` counts the half turns of crank `i`; the colour never changes. -/
structure Cranks where
  half : Fin 2 → Nat
  colour : Nat

/-- Toy steps: push the handle of crank `i` down (half a turn), or pull it up, which completes a turn. -/
inductive Turn (c : Cranks) : Cranks → Prop
  | push (i : Fin 2) (h : c.half i % 2 = 0) :
      Turn c { c with half := Function.update c.half i (c.half i + 1) }
  | pull (i : Fin 2) (h : c.half i % 2 = 1) :
      Turn c { c with half := Function.update c.half i (c.half i + 1) }

/-- Toy: the simpler machine, two counters. Its only step adds 1 to one of them. -/
structure Count where
  full : Fin 2 → Nat
  colour : Nat

inductive Inc (k : Count) : Count → Prop
  | one (i : Fin 2) : Inc k { k with full := Function.update k.full i (k.full i + 1) }

/-- Toy: the counters that a state of the cranks stands for. -/
def shown (c : Cranks) : Count := { full := fun i => c.half i / 2, colour := c.colour }

/-- Toy: every crank has made at most `b` half turns. -/
def Below (b : Nat) (c : Cranks) : Prop := ∀ i, c.half i ≤ b

/-! # Part R · Reference entries -/

/-! ## Facts about a list and its last element -/

/-! ### R1. `obtain ⟨j, hj, hq⟩ := h i hp` · context: an instance of `h`, taken apart into its pieces
`h` says "for every `i` with `p i` there is a `j` with …". Give it the `i` and the proof of `p i`. -/
example (p q : Nat → Prop) (i : Nat) (G : Prop) (h : ∀ i, p i → ∃ j, i = j + 1 ∧ q j) (hp : p i)
    (g : ∀ j, i = j + 1 → q j → G) : G := by
  obtain ⟨j, hj, hq⟩ := h i hp
  exact g j hj hq

/-! ### R2. `rcases List.eq_nil_or_concat xs with h | ⟨pre, e, h⟩` · goal list: `xs` is empty, or has a last element
`pre.concat e` is `pre ++ [e]`. `simp [h]` turns it into that form by itself. -/
example {α : Type} (xs : List α) (G : Prop) (g₁ : xs = [] → G) (g₂ : ∀ pre e, xs = List.concat pre e → G) : G := by
  rcases List.eq_nil_or_concat xs with h | ⟨pre, e, h⟩
  · exact g₁ h
  · exact g₂ pre e h

/-! ### R3. `simp [h]` with `h : xs = …` · goal: lengths and lookups in `xs` are evaluated -/
example {α : Type} (xs pre : List α) (e : α) (P : Nat → Prop) (h : xs = pre.concat e)
    (g : P (pre.length + 1)) : P xs.length := by
  simp [h]
  exact g
/-! It closes a lookup that hits. `xs[k]?` is `some` of the element at position `k`, or `none`. -/
example {α : Type} (xs pre : List α) (e : α) (h : xs = pre.concat e) : xs[pre.length]? = some e := by
  simp [h]

/-! ### R4. `omega` · closes a goal of `+`, `-`, `=`, `≤` on `Nat`, from the facts in the context
`a - b` on `Nat` is 0 when `b` is larger than `a`. So `omega` needs the fact `h` here. -/
example (a n : Nat) (h : n + 1 ≤ a) : a - n = a - (n + 1) + 1 := by
  omega

/-! ### R5. `cases h` with an impossible equation · closes any goal
Two different constructors are never equal. Here they are `some` and `none`; `true` and `false` work too. -/
example (a : Nat) (G : Prop) (h : some a = none) : G := by
  cases h

/-! ## One step of a machine -/

/-! ### R6. `cases hs with | push i h => … | pull i h => …` · goal list: one goal per rule of the step
The new state `c'` is replaced by the state that the rule builds, and the rule's guard `h` enters the
context. A rule's own arguments are named before `h`. -/
example (Q : Cranks → Prop) (c c' : Cranks) (hs : Turn c c')
    (g : ∀ i, Q { c with half := Function.update c.half i (c.half i + 1) }) : Q c' := by
  cases hs with
  | push i h => ?_
  | pull i h => ?_
  · exact g i
  · exact g i

/-! ### R7. `intro u` · goal: a definition that starts with `∀` is opened, and `u` enters the context -/
example (b : Nat) (c : Cranks) (g : ∀ i, c.half i ≤ b) : Below b c := by
  intro u
  exact g u

/-! ### R8. `by_cases hu : u = i` · goal → the same goal twice, with `hu : u = i`, then with `hu : ¬u = i` -/
example (u i : Fin 2) (G : Prop) (g₁ : u = i → G) (g₂ : ¬u = i → G) : G := by
  by_cases hu : u = i
  · exact g₁ hu
  · exact g₂ hu

/-! ### R9. `subst hu` with `hu : u = i` · goal and context: `i` disappears, `u` stands in its place -/
example (f : Fin 2 → Nat) (u i : Fin 2) (P : Nat → Prop) (hu : u = i) (h : f i = 0) (g : f u = 0 → P (f u)) :
    P (f i) := by
  subst hu
  exact g h

/-! ### R10. `simp` · goal: `f`, updated at `u` to `v`, read at `u` → `v` -/
example (f : Fin 2 → Nat) (u : Fin 2) (v : Nat) (P : Nat → Prop) (g : P v) :
    P (Function.update f u v u) := by
  simp
  exact g

/-! ### R11. `simp [hu]` with `hu : ¬u = i` · goal: `f`, updated at `i`, read at `u` → `f u` -/
example (f : Fin 2 → Nat) (u i : Fin 2) (v : Nat) (P : Nat → Prop) (hu : ¬u = i) (g : P (f u)) :
    P (Function.update f i v u) := by
  simp [hu]
  exact g

/-! ### R12. `simpa [d, h] using e` · closes the goal if it and `e` are the same after `simp [d, h]` -/
example (b : Nat) (f : Fin 2 → Nat) (u i : Fin 2) (v : Nat) (hu : ¬u = i) (e : f u ≤ b) :
    Function.update f i v u ≤ b := by
  simpa [hu] using e

/-! ### R13. `grind` · closes a goal by case splits, arithmetic and list lookups, from the facts in the context
Here it finds out itself that position `k` of `xs ++ [x]` is in `xs`, or is the last one. -/
example (xs : List Nat) (x k y : Nat) (f : Nat → Nat) (h : ∀ k y, xs[k]? = some y → f k = y)
    (hx : f xs.length = x) (hk : (xs ++ [x])[k]? = some y) : f k = y := by
  grind

/-! ## A run of one machine from a run of another -/

/-! ### R14. `convert e using 1` · goal: what is missing to make `e` a proof of the goal
`e : R a b'` and the goal is `R a b`. What is left is `b = b'` (goal's side first). -/
example {α : Type} (R : α → α → Prop) (a b b' : α) (e : R a b')
    (g : b' = b) : R a b := by
  convert e using 1
  exact g.symm

/-! ### R15. `Relation.ReflTransGen.refl` · closes a run from a state to itself (zero steps)
If the goal says `Relation.ReflTransGen …`, `.refl` is enough. The states must be equal by computation. -/
example (n : Nat) : Relation.ReflTransGen Inc { full := fun _ => n, colour := 3 }
    { full := fun _ => n - 0, colour := 1 + 2 } := by
  exact .refl

/-! ### R16. `Relation.ReflTransGen.single` · one step is a run; `hr.trans hr'` · two runs in a row are a run -/
example {α : Type} (r : α → α → Prop) (a b : α) (h : r a b) : Relation.ReflTransGen r a b := by
  exact Relation.ReflTransGen.single h
example {α : Type} (r : α → α → Prop) (a b c : α) (hr : Relation.ReflTransGen r a b)
    (g : Relation.ReflTransGen r b c) : Relation.ReflTransGen r a c := by
  refine hr.trans ?_
  exact g

/-! ### R17. `simp only [d, S.mk.injEq, …]` · goal: an equation of two states → one equation per field
`Count.mk.injEq` says that two states of `Count` are equal if their fields are. A field that agrees already
becomes `True`. `and_true` removes it at the end; `true_and` removes it at the front or in the middle. -/
example (c : Cranks) (f : Fin 2 → Nat) (g : (fun i => c.half i / 2) = f) :
    shown c = { full := f, colour := c.colour } := by
  simp only [shown, Count.mk.injEq, and_true]
  exact g
/-! A trivial field in the middle: `A ∧ True ∧ B` is `A ∧ (True ∧ B)`, so `True` is on the left of its `∧`. -/
example (A B : Prop) (g : A ∧ B) : A ∧ True ∧ B := by
  simp only [true_and]
  exact g

/-! ### R18. `funext u` · goal: an equation of two functions → an equation of their values at `u` -/
example (f k : Fin 2 → Nat) (g : ∀ u, f u = k u) : f = k := by
  funext u
  exact g u

/-! ### R19. `clear _h`, then `induction hrun with | refl => … | tail _ hs ih => …`
`clear _h` · context: `_h` is gone. `induction` · goal list: one goal per rule of the run. `refl` is zero
steps. `tail` is a run from `a` to some `b✝`, then one step `hs : r b✝ c✝`; `ih` is the goal, stated for `b✝`.
A hypothesis about the last state `c` that is still in the context ends up as a condition inside `ih`. -/
example {α : Type} (r : α → α → Prop) (Q D : α → Prop) (a c : α) (g₁ : Q a)
    (g₂ : ∀ x y, r x y → Q x → Q y) (hrun : Relation.ReflTransGen r a c) (_h : D c) : Q c := by
  clear _h
  induction hrun with
  | refl => ?_
  | tail _ hs ih => ?_
  · exact g₁
  · exact g₂ _ _ hs ih
/-! The same without `clear`: look at `ih`. -/
example {α : Type} (r : α → α → Prop) (Q D : α → Prop) (a c : α) (g₁ : Q a)
    (g₂ : ∀ x y, r x y → (D x → Q x) → Q y) (hrun : Relation.ReflTransGen r a c) (h : D c) : Q c := by
  induction hrun with
  | refl => ?_
  | tail _ hs ih => ?_
  · exact g₁
  · exact g₂ _ _ hs ih

/-! # Part W · Worked combinations (the toys, not the exercise's machines) -/

/-! ### W1. One step keeps a fact about every crank: R6, R7, R8, R9, R10, R11, R12
The bound grows by 1. The two rules build the same state, so the two proofs are the same. -/
example (b : Nat) (c c' : Cranks) (hi : Below b c) (hs : Turn c c') : Below (b + 1) c' := by
  cases hs with
  | push i h =>
    intro u
    by_cases hu : u = i
    · subst hu
      have hb := hi u
      simp
      omega
    · have hb := hi u
      simp [hu]
      omega
  | pull i h =>
    intro u
    by_cases hu : u = i
    · subst hu
      have hb := hi u
      simp
      omega
    · have hb := hi u
      simp [hu]
      omega

/-! The case `u = i` alone, after `subst`. -/
example (b : Nat) (c : Cranks) (u : Fin 2) (hb : c.half u ≤ b) :
    ({ c with half := Function.update c.half u (c.half u + 1) } : Cranks).half u ≤ b + 1 := by
  simp
  omega

/-! ### W2. One step of the cranks is zero or one steps of the counters: R14, R15 or R16, R17, R18, R8–R11
Pushing: the number of full turns stays the same, because `c.half i` is even. -/
example (c : Cranks) (i : Fin 2) (h : c.half i % 2 = 0) :
    Relation.ReflTransGen Inc (shown c)
      (shown { c with half := Function.update c.half i (c.half i + 1) }) := by
  convert Relation.ReflTransGen.refl using 1
  simp only [shown, Count.mk.injEq, and_true]
  funext u
  by_cases hu : u = i
  · subst hu
    simp
    omega
  · simp [hu]

/-! Pulling: one step of the counters. -/
example (c : Cranks) (i : Fin 2) (h : c.half i % 2 = 1) :
    Relation.ReflTransGen Inc (shown c)
      (shown { c with half := Function.update c.half i (c.half i + 1) }) := by
  convert Relation.ReflTransGen.single (Inc.one i) using 1
  simp only [shown, Count.mk.injEq, and_true]
  funext u
  by_cases hu : u = i
  · subst hu
    simp
    omega
  · simp [hu]

/-! ### W3. A step fact that needs an invariant `I`, carried along a run: R19, R1, R15, R16
`hS` gives the steps of the other machine only for a state with `I`. So the induction proves both. -/
example {α β : Type} (r : α → α → Prop) (q : β → β → Prop) (I : α → Prop) (f : α → β) (a c : α)
    (h₀ : I a) (hI : ∀ x y, I x → r x y → I y)
    (hS : ∀ x y, I x → r x y → Relation.ReflTransGen q (f x) (f y))
    (hrun : Relation.ReflTransGen r a c) : I c ∧ Relation.ReflTransGen q (f a) (f c) := by
  induction hrun with
  | refl => exact ⟨h₀, .refl⟩
  | tail _ hs ih =>
    obtain ⟨hi, hr⟩ := ih
    exact ⟨hI _ _ hi hs, hr.trans (hS _ _ hi hs)⟩

/-! Case `tail` alone: `b` is the state before the last step, `c` the one after it. -/
example {α β : Type} (r : α → α → Prop) (q : β → β → Prop) (I : α → Prop) (f : α → β) (a b c : α)
    (hI : ∀ x y, I x → r x y → I y) (hS : ∀ x y, I x → r x y → Relation.ReflTransGen q (f x) (f y))
    (hs : r b c) (ih : I b ∧ Relation.ReflTransGen q (f a) (f b)) :
    I c ∧ Relation.ReflTransGen q (f a) (f c) := by
  obtain ⟨hi, hr⟩ := ih
  refine ⟨hI _ _ hi hs, ?_⟩
  refine hr.trans ?_
  exact hS _ _ hi hs

end H130Guide
