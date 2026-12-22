/- Guide for M249 (A serial schedule is serializable in its own order).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `g` or `k` in an entry is only there to finish the example.
Part W: worked combinations on objects that are NOT the exercise's (lists of numbers).
Assumed: Lean basics (E001–E033).
-/
import Mathlib

namespace M249Guide

/-- Some entry of the list is larger than `c`: a proposition computed by recursion on a list. -/
def Big (c : ℤ) : List ℤ → Prop
  | [] => False
  | x :: l => c < x ∨ Big c l

/-- Each `n` in the list, written `n` times: `runs [2, 3] = [2, 2, 3, 3, 3]`. A defined name whose
body is a `flatMap`. -/
def runs (l : List ℕ) : List ℕ := l.flatMap (fun n => List.replicate n n)

/-- Every number doubled: a defined name whose body is a `map`. -/
def doubled (l : List ℕ) : List ℕ := l.map (fun x => 2 * x)

/-- Different, but within a factor of two: a defined name whose body is `_ ≠ _ ∧ _ ∧ _`. -/
def Near (x y : ℕ) : Prop := x ≠ y ∧ x ≤ 2 * y ∧ y ≤ 2 * x

/-- Every `R`-step makes `size` smaller: a defined name whose body is `∀ x y, _ → _`. -/
def Shrinks {α : Type} (size : α → ℕ) (R : α → α → Prop) : Prop :=
  ∀ x y, R x y → size y < size x

/-! # Part R · Reference entries -/

/-! ## Induction on a list -/

/-! ### R1. `induction l with | nil => … | cons x l ih => …` · goal → one goal per constructor
Lean first moves every hypothesis about `l` into the goal, so `hl` returns as a premise of `ih`.
Normally you write each proof right after its `=>`; `?_` postpones it, so that the infoview shows both
goals together. -/
example (P Q : List ℤ → Prop) (h0 : Q [] → P []) (h1 : ∀ x l, (Q l → P l) → Q (x :: l) → P (x :: l))
    (l : List ℤ) (hl : Q l) : P l := by
  induction l with
    | nil => ?_
    | cons x l ih => ?_
  exact h0 hl
  exact h1 x l ih hl

/-! ### R2. `simp only [List.cons_append, Big, ih]` · goal: `Big` computed one step, then `ih` used
`List.cons_append : x :: l ++ l₂ = x :: (l ++ l₂)` brings the `::` to the front, where `Big` needs it. -/
example (c x : ℤ) (l l₂ : List ℤ) (ih : Big c (l ++ l₂) ↔ Big c l ∨ Big c l₂) :
    Big c (x :: l ++ l₂) ↔ Big c (x :: l) ∨ Big c l₂ := by
  simp only [List.cons_append, Big, ih]
  exact or_assoc.symm

/-! ### R3. `aesop` · closes goals about `∧`, `∨`, `∃` and `∈` whose parts are all in the context -/
example (l₁ l₂ : List ℤ) (P Q : ℤ → Prop) (h : (∃ x ∈ l₁, P x) ∨ ∃ x ∈ l₂, P x ∧ Q x) :
    ∃ x ∈ l₁ ++ l₂, P x := by
  aesop

/-! ### R4. `exact h.elim` · closes any goal when `h` computes to `False` -/
example (c : ℤ) (G : Prop) (h : Big c []) : G := by
  exact h.elim

/-! ## Elements of `map` and `flatMap` lists -/

/-! ### R5. `obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h` · context: `y ∈ l.map f` → `y` is `f x`
`List.mem_map : y ∈ l.map f ↔ ∃ x ∈ l, f x = y`. It looks through the name `doubled`; `rfl` in the
pattern replaces `y` by `f x` everywhere. -/
example (l : List ℕ) (y : ℕ) (P : ℕ → Prop) (g : ∀ x ∈ l, P (2 * x)) (h : y ∈ doubled l) : P y := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
  exact g x hx

/-! ### R6. `obtain ⟨ha, hl⟩ := List.nodup_cons.mp h` · context: `(a :: l).Nodup` → two facts -/
example {α : Type} (a : α) (l : List α) (G : Prop) (g : a ∉ l → l.Nodup → G)
    (h : (a :: l).Nodup) : G := by
  obtain ⟨ha, hl⟩ := List.nodup_cons.mp h
  exact g ha hl

/-! ### R7. `obtain ⟨n, hn, hy⟩ := List.mem_flatMap.mp h` · context: which element of `l` gave `y`
`List.mem_flatMap : y ∈ l.flatMap f ↔ ∃ n ∈ l, y ∈ f n`. It looks through the name `runs`. -/
example (l : List ℕ) (y : ℕ) (G : Prop) (g : ∀ n ∈ l, y ∈ List.replicate n n → G)
    (h : y ∈ runs l) : G := by
  obtain ⟨n, hn, hy⟩ := List.mem_flatMap.mp h
  exact g n hn hy

/-! ### R8. `intro e` on `a ≠ b`, then `rw [e, h] at ha` · goal → `False`; context: `ha` is rewritten
`rw` takes the equations one after the other, each left to right. -/
example {α β : Type} (f : β → α) (l : List α) (a b : α) (y : β) (ha : a ∉ l) (h : f y = b)
    (hb : b ∈ l) : a ≠ f y := by
  intro e
  rw [e, h] at ha
  exact ha hb

/-! ## The goal and the edge -/

/-! ### R9. `change T` · goal → `T`, which must be the same up to computation
Applying a `fun` to its argument is computation. -/
example (f : ℕ → ℕ) (a b : ℕ) (g : f a < f b) : (fun x => f x) a < (fun x => f x) b := by
  change f a < f b
  exact g

/-! ### R10. `have e : … := rfl`, then `rw [e] at h` · context: a list function computed one step -/
example (n : ℕ) (l : List ℕ) (P : List ℕ → Prop) (G : Prop)
    (g : P (List.replicate n n ++ runs l) → G) (h : P (runs (n :: l))) : G := by
  have e : runs (n :: l) = List.replicate n n ++ runs l := rfl
  rw [e] at h
  exact g h

/-! ### R11. `rcases h with h | ⟨x, hx, rfl, hq⟩` · one goal per side of `∨`; `rfl` replaces a variable
For a hypothesis without `∨`, `obtain ⟨x, hx, rfl, hq⟩ := h` does the same. -/
example (l : List ℕ) (f : ℕ → ℕ) (A : Prop) (Q P : ℕ → Prop) (n : ℕ) (g : A → P n)
    (k : ∀ x ∈ l, Q x → P (f x)) (h : A ∨ ∃ x ∈ l, f x = n ∧ Q x) : P n := by
  rcases h with h | ⟨x, hx, rfl, hq⟩
  · exact g h
  · exact k x hx hq

/-! ### R12. `have e : a = b := h₁.trans h₂.symm` · context gains `a = b`, from `a = c` and `b = c` -/
example {α : Type} (a b c : α) (G : Prop) (g : a = b → G) (h₁ : a = c) (h₂ : b = c) : G := by
  have e : a = b := h₁.trans h₂.symm
  exact g e

/-! ### R13. `exact absurd e h.1` · closes any goal when `e : x = y` contradicts a part `x ≠ y` of `h` -/
example (x y : ℕ) (G : Prop) (e : x = y) (h : Near x y) : G := by
  exact absurd e h.1

/-! ### R14. `have h₁ : T := h x y hxy` · context gains `h₁`, with the type you wrote
Without `: T`, Lean keeps `(fun x => f x) y`, and `omega` does not see that this is `f y`. -/
example {α : Type} (f : α → ℕ) (R : α → α → Prop) (x y : α) (G : Prop) (g : f y < f x → G)
    (h : Shrinks (fun x => f x) R) (hxy : R x y) : G := by
  have h₁ : f y < f x := h x y hxy
  exact g h₁

/-! ## Positions in a list -/

/-! ### R15. `rw [List.idxOf_cons_ne l h]`, with `h : b ≠ a` · goal: skip a head that is not `a` -/
example {α : Type} [DecidableEq α] (a b : α) (l : List α) (P : ℕ → Prop) (h : b ≠ a)
    (g : P (l.idxOf a).succ) : P ((b :: l).idxOf a) := by
  rw [List.idxOf_cons_ne l h]
  exact g

/-! ### R16. `omega` · closes linear facts over `ℕ`; `n.succ` is `n + 1`, and `f x` is one unknown -/
example (f : ℕ → ℕ) (x y : ℕ) (h : f x ≤ f y) : (f x).succ < (f y).succ.succ := by
  omega

/-! ### R17. `rw [List.idxOf_cons_self]` · goal: the head is at position 0 -/
example {α : Type} [DecidableEq α] (a : α) (l : List α) (P : ℕ → Prop) (g : P 0) :
    P ((a :: l).idxOf a) := by
  rw [List.idxOf_cons_self]
  exact g

/-! ## An injective rank -/

/-! ### R18. `refine ⟨f, ?_, h⟩` · goal: `∃` → the part you left open -/
example (f : ℕ → ℕ) (A B : (ℕ → ℕ) → Prop) (h : B f) (g : A f) : ∃ r : ℕ → ℕ, A r ∧ B r := by
  refine ⟨f, ?_, h⟩
  exact g

/-! ### R19. `intro x y h` on `Function.Injective f` · goal → `x = y`; context gains `h : f x = f y` -/
example {α β : Type} (f : α → β) (g : ∀ x y, f x = f y → x = y) : Function.Injective f := by
  intro x y h
  exact g x y h

/-! ### R20. `exact (List.idxOf_inj ha).mp h` · closes `a = b` from equal positions
`List.idxOf_inj : a ∈ l → (l.idxOf a = l.idxOf b ↔ a = b)`. -/
example {α : Type} [DecidableEq α] (a b : α) (l : List α) (ha : a ∈ l)
    (h : l.idxOf a = l.idxOf b) : a = b := by
  exact (List.idxOf_inj ha).mp h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A `Big` list has a witness: R1, then R4 for `[]`, and R2 → R3 for `x :: l` -/
example (c : ℤ) (l : List ℤ) (h : Big c l) : ∃ x ∈ l, c < x := by
  induction l with
  | nil => exact h.elim
  | cons x l ih =>
    simp only [Big] at h
    aesop

/-! ### W2. What stands in `runs l` stands in `l`: R7, then a lemma about `replicate` -/
example (l : List ℕ) : ∀ y ∈ runs l, y ∈ l := by
  intro y h
  obtain ⟨n, hn, hy⟩ := List.mem_flatMap.mp h
  rw [List.eq_of_mem_replicate hy]
  exact hn

/-! ### W3. Swapping two heads does not move the others: R15 four times -/
example {α : Type} [DecidableEq α] (a b x : α) (l : List α) (ha : a ≠ x) (hb : b ≠ x) :
    (a :: b :: l).idxOf x = (b :: a :: l).idxOf x := by
  rw [List.idxOf_cons_ne (b :: l) ha, List.idxOf_cons_ne l hb]
  rw [List.idxOf_cons_ne (a :: l) hb, List.idxOf_cons_ne l ha]

end M249Guide
