/- Guide for H236 (Quicksort with an accumulator).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
The entries about recursive functions use the guide's own `evens` (a one-pass split into a pair) and
`flat` (list the labels of a binary tree, with an accumulator), which are NOT the exercise's.
Part W: worked combinations on `flat` and on arbitrary lists.
Assumed: Lean basics (E001–E033). No Mathlib: everything here is core Lean.
-/

namespace H236Guide

/-- One pass over the list: the even elements, and how many odd ones there are. -/
def evens : List Nat → List Nat × Nat
  | [] => ([], 0)
  | b :: l =>
    let r := evens l
    if b % 2 = 0 then (b :: r.1, r.2) else (r.1, r.2 + 1)

/-- Binary trees with a number at every node. -/
inductive Tree where
  | leaf
  | node (l : Tree) (a : Nat) (r : Tree)

/-- The labels from left to right, put in front of `acc`. The call on `r` sits inside the argument of
the call on `l`. -/
def flat : Tree → List Nat → List Nat
  | .leaf, acc => acc
  | .node l a r, acc => flat l (a :: flat r acc)

/-- The labels from left to right, by appending. -/
def slow : Tree → List Nat
  | .leaf => []
  | .node l a r => slow l ++ a :: slow r

/-! # Part R · Reference entries -/

/-! ## One pass that returns a pair -/

/-! ### R1. `simp only [f]` · goal: one call of a recursive function → the body of its clause
Only a call whose argument has a visible shape (`b :: l`) unfolds; `evens l` stays. The `let r := …` of the
body is substituted away. -/
example (b : Nat) (l : List Nat) (P : List Nat × Nat → Prop)
    (h : P (if b % 2 = 0 then (b :: (evens l).1, (evens l).2) else ((evens l).1, (evens l).2 + 1))) :
    P (evens (b :: l)) := by
  simp only [evens]
  exact h

/-! ### R2. `split` · goal list: one goal per branch of an `if`, with the test in the context
The test has no name (`h✝`). `next h => …` focuses the first goal and names it. -/
example {α : Type} (c : Prop) [Decidable c] (a b : α) (P : α → Prop) (h1 : c → P a) (h2 : ¬c → P b) :
    P (if c then a else b) := by
  split
  · next h => exact h1 h
  · next h => exact h2 h

/-! ### R3. `dsimp only` · goal: computes `(a, b).1` to `a` and `(a, b).2` to `b`
`split <;> dsimp only` does it in both goals. It only tidies: `exact` sees through the pairs anyway. -/
example {α β : Type} (a : α) (b : β) (P : α → β → Prop) (h : P a b) : P (a, b).1 (a, b).2 := by
  dsimp only
  exact h

/-! ### R4. `List.forall_mem_cons` · `(∀ x ∈ a :: l, p x) ↔ p a ∧ ∀ x ∈ l, p x` · goal or context
`.2 ⟨_, _⟩` proves a "for all elements" statement from the head and the tail; `.1` takes one apart. -/
example {α : Type} (p : α → Prop) (a : α) (l : List α) (ha : p a) (hl : ∀ x ∈ l, p x) :
    ∀ x ∈ a :: l, p x := by
  refine List.forall_mem_cons.2 ⟨?_, ?_⟩
  · exact ha
  · exact hl

example {α : Type} (p : α → Prop) (a : α) (l : List α) (h : ∀ x ∈ a :: l, p x) (G : Prop)
    (hG : p a → (∀ x ∈ l, p x) → G) : G := by
  obtain ⟨ha, hl⟩ := List.forall_mem_cons.1 h
  exact hG ha hl

/-! ### R5. `omega` · closes linear `Int`/`Nat` arithmetic from the hypotheses, `¬x < y` included -/
example (x y z : Int) (h : ¬x < y) (h' : x ≤ z) : y ≤ z := by
  omega

/-! ## Permutations: `l₁.Perm l₂` -/

/-! ### R6. `exact .refl _` (lemma `List.Perm.refl`) · closes `l.Perm l`, also up to computation
`.refl` is short for `List.Perm.refl`: Lean reads the namespace off the goal. `[] ++ l` computes to `l`. -/
example {α : Type} (l : List α) : l.Perm ([] ++ l) := by
  exact .refl _

/-! ### R7. `List.Perm.cons` · `l₁.Perm l₂ → (a :: l₁).Perm (a :: l₂)` · goal: drop the common head
As a term: `h.cons a`, for `h : l₁.Perm l₂`. -/
example {α : Type} (a : α) (l₁ l₂ : List α) (h : l₁.Perm l₂) : (a :: l₁).Perm (a :: l₂) := by
  apply List.Perm.cons
  exact h

/-! ### R8. `List.Perm.trans` · `l₁.Perm l₂ → l₂.Perm l₃ → l₁.Perm l₃` · goal: one step of a chain
`refine h.trans ?_` uses `h` for the first step; the goal is the rest of the chain. -/
example {α : Type} (l₁ l₂ l₃ : List α) (h : l₁.Perm l₂) (h' : l₂.Perm l₃) : l₁.Perm l₃ := by
  refine h.trans ?_
  exact h'

/-! ### R9. `List.perm_middle` · `(l₁ ++ a :: l₂).Perm (a :: (l₁ ++ l₂))` · goal: move `a` to the front
Used here as the first step of a chain (R8). All its arguments are implicit. -/
example {α : Type} (a : α) (l₁ l₂ m : List α) (h : (a :: (l₁ ++ l₂)).Perm m) :
    (l₁ ++ a :: l₂).Perm m := by
  refine List.perm_middle.trans ?_
  exact h

/-! ## Induction along a function with an accumulator -/

/-! ### R10. `fun_induction f t acc with | case1 … => … | …` · goal list: one goal per clause of `f`
In each goal the call is already replaced by the clause's right-hand side. There is one induction
hypothesis per recursive call, about exactly the arguments of that call, accumulator included: `ih2` below
is about the accumulator `a :: flat r acc`. The inner call comes first (`ih1`). Here the arms are `?_`, so
the goals stay open; in a proof you write the arm's tactics after `=>`. -/
example (t : Tree) (acc : List Nat) (P : Tree → List Nat → List Nat → Prop)
    (h1 : ∀ acc, P .leaf acc acc)
    (h2 : ∀ l a r acc, P r acc (flat r acc) → P l (a :: flat r acc) (flat l (a :: flat r acc)) →
      P (.node l a r) acc (flat l (a :: flat r acc))) : P t acc (flat t acc) := by
  fun_induction flat t acc with | case1 acc => ?_ | case2 l a r acc ih1 ih2 => ?_
  · exact h1 acc
  · exact h2 l a r acc ih1 ih2

/-! ### R11. `List.cons_append` · `a :: as ++ bs = a :: (as ++ bs)` · goal
`::` binds tighter than `++`, so the left side is `(a :: as) ++ bs`. -/
example {α : Type} (a : α) (as bs : List α) (P : List α → Prop) (h : P (a :: (as ++ bs))) :
    P (a :: as ++ bs) := by
  rw [List.cons_append]
  exact h

/-! ### R12. `List.Perm.append_left` · `t₁.Perm t₂ → (l ++ t₁).Perm (l ++ t₂)` · goal: permute right of `++`
"left" says where the unchanged list `l` stands. `l` is an explicit argument: `h.append_left l`. -/
example {α : Type} (l t₁ t₂ m : List α) (h : t₁.Perm t₂) (h' : (l ++ t₂).Perm m) :
    (l ++ t₁).Perm m := by
  refine (h.append_left _).trans ?_
  exact h'

/-! ### R13. `List.append_assoc` · `as ++ bs ++ cs = as ++ (bs ++ cs)` · goal; `←` groups to the left -/
example {α : Type} (as bs cs : List α) (P : List α → Prop) (h : P (as ++ bs ++ cs)) :
    P (as ++ (bs ++ cs)) := by
  rw [← List.append_assoc]
  exact h

/-! ### R14. `List.Perm.append_right` · `l₁.Perm l₂ → (l₁ ++ t).Perm (l₂ ++ t)` · goal: drop a common end -/
example {α : Type} (l₁ l₂ t : List α) (h : l₁.Perm l₂) : (l₁ ++ t).Perm (l₂ ++ t) := by
  apply List.Perm.append_right
  exact h

/-! ## Sortedness of the result -/

/-! ### R15. `fun_induction` with a hypothesis about the arguments · each IH becomes an implication
`hq` mentions the accumulator, so it is carried into every case. There `hq` is about that case's
accumulator, and each IH asks for the same fact about the accumulator of ITS call. -/
example (t : Tree) (acc : List Nat) (Q P : List Nat → Prop) (hq : Q acc) (h1 : ∀ acc, Q acc → P acc)
    (h2 : ∀ l a r acc, Q acc → (Q acc → P (flat r acc)) →
      (Q (a :: flat r acc) → P (flat l (a :: flat r acc))) → P (flat l (a :: flat r acc))) :
    P (flat t acc) := by
  fun_induction flat t acc with | case1 acc => ?_ | case2 l a r acc ih1 ih2 => ?_
  · exact h1 acc hq
  · exact h2 l a r acc hq ih1 ih2

/-! ### R16. `List.Perm.mem_iff` · `l₁.Perm l₂ → (a ∈ l₁ ↔ a ∈ l₂)` · context
`rw [hp.mem_iff] at hz`, or as a term `hp.mem_iff.1 hz : z ∈ l₂`. -/
example {α : Type} (z : α) (l₁ l₂ : List α) (hp : l₁.Perm l₂) (hz : z ∈ l₁) (G : Prop)
    (h : z ∈ l₂ → G) : G := by
  rw [hp.mem_iff] at hz
  exact h hz

/-! ### R17. `List.mem_append_right` · `(as) : b ∈ bs → b ∈ as ++ bs` · context gains the membership
"right" says where the element is. The first argument `as` is explicit; `_` lets Lean find it. -/
example {α : Type} (b : α) (as bs : List α) (hb : b ∈ bs) (G : Prop) (h : b ∈ as ++ bs → G) : G := by
  have hb' := List.mem_append_right as hb
  exact h hb'

/-! ### R18. `List.mem_append` · `a ∈ s ++ t ↔ a ∈ s ∨ a ∈ t` · context -/
example {α : Type} (z : α) (s t : List α) (hz : z ∈ s ++ t) (G : Prop) (h : z ∈ s ∨ z ∈ t → G) :
    G := by
  rw [List.mem_append] at hz
  exact h hz

/-! ### R19. `rcases hz with hz | hz` · goal list: one goal per side of an `∨` -/
example (A B G : Prop) (hz : A ∨ B) (h1 : A → G) (h2 : B → G) : G := by
  rcases hz with hz | hz
  · exact h1 hz
  · exact h2 hz

/-! ### R20. `List.pairwise_cons` · `Pairwise R (a :: l) ↔ (∀ a' ∈ l, R a a') ∧ Pairwise R l` · goal
`List.Pairwise R l`: `R x y` for every `x` that comes before `y` in `l`. With `R = (· ≤ ·)`, printed
`fun x1 x2 => x1 ≤ x2`, that is "sorted". -/
example {α : Type} (R : α → α → Prop) (a : α) (l : List α) (h1 : ∀ a' ∈ l, R a a')
    (h2 : List.Pairwise R l) : List.Pairwise R (a :: l) := by
  refine List.pairwise_cons.2 ⟨?_, ?_⟩
  · exact h1
  · exact h2

/-! ## The case `acc = []` -/

/-! ### R21. `List.append_nil` · `l ++ [] = l` · context (with `at`) or goal
`l ++ []` does not compute to `l`, because `++` recurses on its left list. It needs a rewrite. -/
example {α : Type} (l m : List α) (this : m.Perm (l ++ [])) : m.Perm l := by
  rw [List.append_nil] at this
  exact this

/-! ### R22. `exact .nil` (lemma `List.Pairwise.nil`), `simp` · close facts about the empty list -/
example {α : Type} (R : α → α → Prop) : List.Pairwise R [] := by
  exact .nil

example {α : Type} (l : List α) (R : α → α → Prop) : ∀ x ∈ l, ∀ y ∈ [], R x y := by
  simp

/-! ## Uniqueness -/

/-! ### R23. `List.Perm.symm` · `l₁.Perm l₂ → l₂.Perm l₁` · goal: swap the two sides; as a term `h.symm` -/
example {α : Type} (l₁ l₂ : List α) (h : l₂.Perm l₁) : l₁.Perm l₂ := by
  apply List.Perm.symm
  exact h

/-! ### R24. `List.Perm.eq_of_pairwise` · goal `l₁ = l₂` → antisymmetry of `R` on their elements
Two lists that are pairwise `R` and permutations of each other are equal, if `R a b` and `R b a` give
`a = b`. The other three arguments are the two `Pairwise` facts and the permutation. -/
example {α : Type} (R : α → α → Prop) (l₁ l₂ : List α) (h₁ : List.Pairwise R l₁)
    (h₂ : List.Pairwise R l₂) (hp : l₁.Perm l₂) (h : ∀ a b, a ∈ l₁ → b ∈ l₂ → R a b → R b a → a = b) :
    l₁ = l₂ := by
  refine List.Perm.eq_of_pairwise ?_ h₁ h₂ hp
  exact h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A permutation chain: R8 with R9, then R7, then R8 with R12 -/
example {α : Type} (a : α) (l m m' : List α) (h : m.Perm m') : (l ++ a :: m).Perm (a :: (l ++ m')) := by
  refine List.perm_middle.trans ?_
  apply List.Perm.cons
  refine (h.append_left _).trans ?_
  exact .refl _

/-! ### W2. A statement about EVERY accumulator: R10, then the two IHs
`ih2` rewrites the outer call, `ih1` the inner one. `simp` closes the rest with R13 and R11. -/
theorem flat_eq (t : Tree) (acc : List Nat) : flat t acc = slow t ++ acc := by
  fun_induction flat t acc with | case1 acc => ?_ | case2 l a r acc ih1 ih2 => ?_
  · rfl
  · rw [ih2, ih1]
    simp [slow]

/-! ### W3. The same fact for `acc = []` only: the node case of an induction gets stuck
`ihr` applies, but then the goal has the accumulator `a :: slow r`, and `_ihl` is only about `[]`. The general
statement W2 is what helps. -/
example (l : Tree) (a : Nat) (r : Tree) (_ihl : flat l [] = slow l) (ihr : flat r [] = slow r) :
    flat (.node l a r) [] = slow (.node l a r) := by
  simp only [flat, slow]
  rw [ihr]
  exact flat_eq l (a :: slow r)

/-! ### W4. A bound moved through a permutation: R16, R18, R19 -/
example (a : Nat) (s t u : List Nat) (hp : s.Perm (t ++ u)) (ht : ∀ y ∈ t, a < y) (hu : ∀ y ∈ u, a < y) :
    ∀ z ∈ s, a < z := by
  intro z hz
  rw [hp.mem_iff, List.mem_append] at hz
  rcases hz with hz | hz
  · exact ht z hz
  · exact hu z hz

end H236Guide
