/- Guide for H137 (Alternating-bit protocol over lossy FIFO channels).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` or `g` in an entry is only there to finish the example; it shows what the goal or the
context became. The entries that need a concrete step relation use a toy: a conveyor belt with painted
items.
Part W: worked combinations on that toy (NOT the exercise's protocol).
Assumed: Lean basics.
-/
import Mathlib

namespace H137Guide

/-- Toy state: a machine paints items white (`false`) or red (`true`) and puts them on a belt.
`red` is its current colour, `items` the colours on the belt, oldest first. -/
structure Belt where
  red : Bool
  items : List Bool

/-- Toy relation. `paint`: put an item of the current colour at the end. `switch`: change from white to
red, once and for all. `take`: remove the oldest item. `steal`: any items disappear, the order stays. -/
inductive Work (e : Belt) : Belt → Prop
  | paint : Work e { e with items := e.items ++ [e.red] }
  | switch (h : e.red = false) : Work e { e with red := true }
  | take (x : Bool) (tl : List Bool) (h : e.items = x :: tl) : Work e { e with items := tl }
  | steal (l : List Bool) (h : List.Sublist l e.items) : Work e { e with items := l }

/-- What we want: behind a red item, every item is red. -/
def Tidy (e : Belt) : Prop := e.items.Pairwise (fun x y => x = true → y = true)

/-- The inductive invariant: also, WHILE the machine paints white, every item is white. -/
def BeltInv (e : Belt) : Prop := Tidy e ∧ (e.red = false → ∀ x ∈ e.items, x = false)

/-! # Part R · Reference entries -/

/-! ## Taking a step apart -/

/-! ### R1. `obtain ⟨ha, hb⟩ := h` · context: `h : A ∧ B` → `ha : A`, `hb : B`
It also works when `h` is stated with a definition that unfolds to an `∧`. -/
example (e : Belt) (G : Prop) (g : Tidy e → (e.red = false → ∀ x ∈ e.items, x = false) → G)
    (h : BeltInv e) : G := by
  obtain ⟨ht, hw⟩ := h
  exact g ht hw

/-! For a conditional conjunct `A → B ∧ C`, apply it to a proof of `A` first. -/
example (A B C G : Prop) (g : B → C → G) (h : A → B ∧ C) (ha : A) : G := by
  obtain ⟨hb, hc⟩ := h ha
  exact g hb hc

/-! ### R2. `cases hst with | …` · goal → one goal per action that can make the step
In each goal the new state is replaced by that action's result. -/
example (e e' : Belt) (Q : Belt → Prop) (hst : Work e e')
    (h1 : Q { e with items := e.items ++ [e.red] }) (h2 : Q { e with red := true })
    (h3 : ∀ l, Q { e with items := l }) : Q e' := by
  cases hst
  case paint => exact h1
  case switch h => exact h2
  case take x tl h => exact h3 tl
  case steal l h => exact h3 l

/-! ### R3. `simp only [D₁, D₂]` · goal: unfolds the definitions and evaluates the fields of a literal
`{ red := a, items := l }.items` becomes `l`. -/
example (e : Belt) (l : List Bool)
    (h : l.Pairwise (fun x y => x = true → y = true) ∧ (e.red = false → ∀ x ∈ l, x = false)) :
    BeltInv { e with items := l } := by
  simp only [BeltInv, Tidy]
  exact h

/-! ## Cases -/

/-! ### R4. `by_cases h : A` · goal → two goals, one with `h : A` and one with `h : ¬A` -/
example (a b : Bool) (G : Prop) (h1 : a = b → G) (h2 : ¬a = b → G) : G := by
  by_cases h : a = b
  · exact h1 h
  · exact h2 h

/-! ### R5. `if_pos h`, `if_neg h` · goal: every `if` whose condition `h` decides → its branch
`if_pos` needs `h : A`, and `if_neg` needs `h : ¬A`, for the condition `A` as it is written. -/
example {β : Type} (a b : Bool) (u v : β) (P Q : β → Prop) (h : a = b) (g : P u ∧ Q u) :
    P (if a = b then u else v) ∧ Q (if a = b then u else v) := by
  simp only [if_pos h]
  exact g

example {β : Type} (a b : Bool) (u v : β) (P Q : β → Prop) (h : ¬a = b) (g : P v ∧ Q v) :
    P (if a = b then u else v) ∧ Q (if a = b then u else v) := by
  simp only [if_neg h]
  exact g

/-! ### R6. `absurd h hn` · from `h : A` and `hn : ¬A` it proves any goal -/
example (A G : Prop) (h : A) (hn : ¬A) : G := by
  exact absurd h hn

/-! Written in place, for a conditional whose condition is false here: `fun h => absurd h hn`. -/
example (A B : Prop) (hn : ¬A) : A → B := by
  exact fun h => absurd h hn

/-! ## What is in a queue -/

/-! ### R7. `rw [h] at h₁ h₂` · context: the queue's contents replace its name in both hypotheses -/
example {β : Type} (l tl : List β) (x : β) (A B : List β → Prop) (G : Prop)
    (g : A (x :: tl) → B (x :: tl) → G) (h : l = x :: tl) (h₁ : A l) (h₂ : B l) : G := by
  rw [h] at h₁ h₂
  exact g h₁ h₂

/-! ### R8. `List.mem_append`, `List.mem_singleton` · context: `x ∈ l ++ [a]` → `x ∈ l ∨ x = a` -/
example {β : Type} (a x : β) (l : List β) (G : Prop) (g : x ∈ l ∨ x = a → G) (hx : x ∈ l ++ [a]) :
    G := by
  simp only [List.mem_append, List.mem_singleton] at hx
  exact g hx

/-! ### R9. `rcases hx with hx | rfl` · goal → two goals; in the second, `x = a` is used up
`rfl` replaces one side of the equation by the other everywhere, so one of the names disappears. -/
example {β : Type} (a x : β) (l : List β) (Q : β → Prop) (h1 : x ∈ l → Q x) (h2 : Q x)
    (hx : x ∈ l ∨ x = a) : Q x := by
  rcases hx with hx | rfl
  · exact h1 hx
  · exact h2

/-! ### R10. `List.mem_cons_self`, `List.mem_cons_of_mem` · a claim about `x :: tl`, used for one element
`mem_cons_self : x ∈ x :: tl` is for the head, `mem_cons_of_mem _ hy : y ∈ x :: tl` for the tail. -/
example {β : Type} (x : β) (tl : List β) (Q : β → Prop) (h : ∀ y ∈ x :: tl, Q y) : Q x := by
  have hx : Q x := h x List.mem_cons_self
  exact hx

example {β : Type} (x : β) (tl : List β) (Q : β → Prop) (h : ∀ y ∈ x :: tl, Q y) :
    ∀ y ∈ tl, Q y := by
  intro y hy
  exact h y (List.mem_cons_of_mem _ hy)

/-! ### R11. `h.subset` for `h : l₁.Sublist l₂` · goal: `x ∈ l₂` → `x ∈ l₁` -/
example {β : Type} (l₁ l₂ : List β) (x : β) (h : l₁.Sublist l₂) (hx : x ∈ l₁) : x ∈ l₂ := by
  apply h.subset
  exact hx

/-! ## The order of a queue: `List.Pairwise R l`
`R x y` holds for every `x` that stands before a `y` in `l` (not only for neighbours). -/

/-! ### R12. `List.pairwise_cons` · context: `Pairwise R (x :: l)` → the head against the rest, and the rest -/
example {β : Type} (R : β → β → Prop) (x : β) (l : List β) (G : Prop)
    (g : (∀ y ∈ l, R x y) ∧ l.Pairwise R → G) (h : (x :: l).Pairwise R) : G := by
  rw [List.pairwise_cons] at h
  exact g h

/-! ### R13. `List.pairwise_append` · goal: `Pairwise R (l₁ ++ l₂)` → both parts, and across -/
example {β : Type} (R : β → β → Prop) (l₁ l₂ : List β)
    (g : l₁.Pairwise R ∧ l₂.Pairwise R ∧ ∀ x ∈ l₁, ∀ y ∈ l₂, R x y) : (l₁ ++ l₂).Pairwise R := by
  rw [List.pairwise_append]
  exact g

/-! `List.pairwise_singleton R a` proves the claim about a one-element list. -/
example {β : Type} (R : β → β → Prop) (a : β) : [a].Pairwise R := by
  exact List.pairwise_singleton R a

/-! ### R14. `hp.sublist h` · `Pairwise` survives leaving elements out -/
example {β : Type} (R : β → β → Prop) (l₁ l₂ : List β) (h : l₁.Sublist l₂) (hp : l₂.Pairwise R) :
    l₁.Pairwise R := by
  exact hp.sublist h

/-! ### R15. `List.pairwise_of_forall_mem_list` · goal: `Pairwise R l` → `R x y` for all members `x`, `y` -/
example {β : Type} (R : β → β → Prop) (l : List β) (g : ∀ x ∈ l, ∀ y ∈ l, R x y) : l.Pairwise R := by
  apply List.pairwise_of_forall_mem_list
  exact g

/-! ## Bits: `!b` is the other bit -/

/-! ### R16. `simp` · evaluates `!`; `Bool.eq_not_of_ne` · `a ≠ b → a = !b` -/
example (b : Bool) : b ≠ !b := by
  simp

example (a b : Bool) (G : Prop) (h : a = b) (hc : (!a) = b) : G := by
  simp [h] at hc

example (a b : Bool) (h : ¬a = b) : a = !b := by
  exact Bool.eq_not_of_ne h

/-! ## Prefixes -/

/-! ### R17. `List.prefix_iff_eq_take` · goal and context: `l₁ <+: l₂` → `l₁ = List.take l₁.length l₂` -/
example {β : Type} (l₁ l₂ l : List β) (g : l₁ = List.take l₁.length l → l₂ = List.take l₂.length l)
    (hp : l₁ <+: l) : l₂ <+: l := by
  rw [List.prefix_iff_eq_take] at hp ⊢
  exact g hp

/-! ### R18. `List.length_append`, `List.length_singleton` · goal: `(l ++ [a]).length` → `l.length + 1` -/
example {β : Type} (l : List β) (a : β) (P : ℕ → Prop) (h : P (l.length + 1)) :
    P (l ++ [a]).length := by
  rw [List.length_append]
  rw [List.length_singleton]
  exact h

/-! ### R19. `List.take_add_one` · goal: `take (n + 1)` → `take n`, then the element at `n` if there is one
`l[n]?` is an `Option`: `some a` if `n < l.length`, else `none`. `Option.toList` is `[a]` or `[]`. -/
example {β : Type} (l : List β) (n : ℕ) (P : List β → Prop)
    (h : P (List.take n l ++ l[n]?.toList)) : P (List.take (n + 1) l) := by
  rw [List.take_add_one]
  exact h

/-! ### R20. `rfl` · closes `l ++ [a] = l ++ (some a).toList`: both sides compute to the same list -/
example {β : Type} (l : List β) (a : β) : l ++ [a] = l ++ (some a).toList := by
  rfl

/-! ## Numbers and computations -/

/-! ### R21. `omega` · closes linear arithmetic over `ℕ`; `l.length` counts as an unknown number -/
example {β : Type} (l : List β) (i : ℕ) (h : l.length = i + 1) : i ≤ l.length := by
  omega

/-! ### R22. `simp [D]` · closes a goal about a state literal: unfolds `D`, then computes -/
example : BeltInv ⟨false, []⟩ := by
  simp [BeltInv, Tidy]

/-! ## Runs, and automation -/

/-! ### R23. `induction hr with | refl => … | tail _ hst ih => …` · goal → two goals
`refl`: no steps, so prove `Q` of the start state. `tail`: a run to `b`, then one last step
`hst : S b c`; `ih : Q b` is the induction hypothesis. -/
example {α : Type} (S : α → α → Prop) (Q : α → Prop) (a x : α) (h0 : Q a)
    (hstep : ∀ y z, S y z → Q y → Q z) (hr : Relation.ReflTransGen S a x) : Q x := by
  induction hr
  case refl => exact h0
  case tail b c hrun hst ih => exact hstep b c hst ih

/-! ### R24. `grind [D]` · unfolds `D`, splits cases and uses the hypotheses; closes the goal or fails
Good for testing a candidate invariant on the easy actions. -/
example (e : Belt) (h : BeltInv e) : BeltInv { e with red := true } := by
  grind [BeltInv, Tidy]

/-! ## Equations between bits -/

/-! ### R25. `h₁.trans h₂`, `h.symm` · context: `a = b`, `b = c` → `a = c`; `a = b` → `b = a` -/
example (a b c : Bool) (G : Prop) (g : a = c → G) (h₁ : a = b) (h₂ : b = c) : G := by
  have h : a = c := h₁.trans h₂
  exact g h

example (a b c : Bool) (h₁ : a = b) (h₂ : a = c) : b = c := by
  exact h₁.symm.trans h₂

/-! # Part W · Worked combinations (the belt, not the exercise's protocol) -/

/-! ### W1. `Tidy` alone is not inductive: a red item is on the belt while the machine paints white -/
example : ∃ e e' : Belt, Tidy e ∧ Work e e' ∧ ¬ Tidy e' := by
  refine ⟨⟨false, [true]⟩, _, ?_, Work.paint, ?_⟩
  · simp [Tidy]
  · simp [Tidy]

/-! ### W2. An action that appends: split on the colour (R4), then the order (R13) and the members (R8, R9) -/
example (e : Belt) (h : BeltInv e) : BeltInv { e with items := e.items ++ [e.red] } := by
  obtain ⟨ht, hw⟩ := h
  simp only [BeltInv, Tidy]
  by_cases hr : e.red = false
  · have hall : ∀ x ∈ e.items ++ [e.red], x = false := by
      intro x hx
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hw hr x hx
      · exact hr
    refine ⟨?_, fun _ => hall⟩
    exact List.pairwise_of_forall_mem_list fun x hx y _ hxt => absurd hxt (by simp [hall x hx])
  · refine ⟨?_, fun hc => absurd hc hr⟩
    rw [List.pairwise_append]
    refine ⟨ht, List.pairwise_singleton _ _, ?_⟩
    intro x _ y hy _
    simp only [List.mem_singleton] at hy
    simp [hy, hr]

/-! ### W3. An action that takes the head: R7 first, then R12 for the order and R10 for the members -/
example (e : Belt) (x : Bool) (tl : List Bool) (h : e.items = x :: tl) (hi : BeltInv e) :
    BeltInv { e with items := tl } := by
  obtain ⟨ht, hw⟩ := hi
  simp only [Tidy] at ht
  rw [h] at ht hw
  rw [List.pairwise_cons] at ht
  simp only [BeltInv, Tidy]
  exact ⟨ht.2, fun hr y hy => hw hr y (List.mem_cons_of_mem _ hy)⟩

/-! ### W4. An action that loses items: R14 for the order, R11 for the members -/
example (e : Belt) (l : List Bool) (h : List.Sublist l e.items) (hi : BeltInv e) :
    BeltInv { e with items := l } := by
  obtain ⟨ht, hw⟩ := hi
  simp only [BeltInv, Tidy]
  exact ⟨ht.sublist h, fun hr x hx => hw hr x (h.subset hx)⟩

/-! ### W5. From "one step keeps it" to "every reachable state has it": R23 with R22, then R1 -/
example (e : Belt) (step : ∀ a b, BeltInv a → Work a b → BeltInv b)
    (hr : Relation.ReflTransGen Work ⟨false, []⟩ e) : Tidy e := by
  have hinv : BeltInv e := by
    induction hr with
    | refl => simp [BeltInv, Tidy]
    | tail _ hst ih => exact step _ _ ih hst
  exact hinv.1

end H137Guide
