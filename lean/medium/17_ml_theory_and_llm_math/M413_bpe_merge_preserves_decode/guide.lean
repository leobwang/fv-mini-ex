/- Guide for M413 (A BPE merge pass preserves the decoded text).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's: `up`, which replaces each 0 in a
list by 9, and a fold that adds numbers.
Assumed: Lean basics (E001–E033). No imports: everything here is in core Lean.
-/

namespace M413Guide

/-- Replace each 0 by 9. -/
def up : List Nat → List Nat
  | [] => []
  | x :: t => if x = 0 then 9 :: up t else x :: up t

/-- Add 1 to every number. -/
def incr (l : List Nat) : List Nat := l.map (· + 1)

/-! # Part R · Reference entries -/

/-! ## Unfolding and induction along a function -/

/-! ### R1. `unfold d` · goal: the name `d` → its body -/
example (l : List Nat) (P : List Nat → Prop) (h : P (l.map (· + 1))) : P (incr l) := by
  unfold incr
  exact h

/-! ### R2. `fun_induction f l` · goal list: one goal per branch of `f`, with its `if` test and its IH
The new names print with `✝` (inaccessible). In a proof, name them in the `with` form (W1):
`fun_induction up l with | case1 => … | case2 t ih => … | case3 x t h ih => …`.
`case2` has no `x` and no `h`: Lean has already put 0 for `x`.
Here `rename_i` names them one step at a time. -/
example (l : List Nat) (Q : List Nat → List Nat → Prop) (h : ∀ l, Q l (up l))
    (h9 : ∀ t, Q (0 :: t) (9 :: up t)) (hk : ∀ x t, Q (x :: t) (x :: up t)) : Q l (up l) := by
  fun_induction up l
  exact h []
  rename_i t ih
  exact h9 t
  rename_i x t hx ih
  exact hk x t

/-! ### R3. `obtain ⟨rfl, rfl⟩ := h` · context: `h : x = a ∧ y = b` is used up; `a`, `b` become `x`, `y` -/
example (a b x y : Nat) (P : Nat → Nat → Prop) (h : x = a ∧ y = b) (hp : P x y) : P a b := by
  obtain ⟨rfl, rfl⟩ := h
  exact hp

/-! ## `flatMap` and `++` -/

/-! ### R4. `List.flatMap_cons` · `(a :: l).flatMap f = f a ++ l.flatMap f` · goal -/
example {α β : Type} (f : α → List β) (a : α) (l : List α) (P : List β → Prop)
    (h : P (f a ++ l.flatMap f)) : P ((a :: l).flatMap f) := by
  simp only [List.flatMap_cons]
  exact h

/-! ### R5. `List.append_assoc` · `(r ++ s) ++ t = r ++ (s ++ t)` · goal
Lean prints `(r ++ s) ++ t` without parentheses. -/
example {α : Type} (r s t : List α) (P : List α → Prop) (h : P (r ++ (s ++ t))) :
    P (r ++ s ++ t) := by
  rw [List.append_assoc]
  exact h

/-! ## Infix and prefix: `s <:+: l`, `s <+: l` -/

/-! ### R6. `List.infix_cons_iff` · `s <:+: a :: l ↔ s <+: a :: l ∨ s <:+: l` · goal -/
example {α : Type} (a : α) (s l : List α) (P : Prop → Prop) (h : P (s <+: a :: l ∨ s <:+: l)) :
    P (s <:+: a :: l) := by
  rw [List.infix_cons_iff]
  exact h

/-! ### R7. `List.cons_prefix_cons` · `c :: s <+: a :: l ↔ c = a ∧ s <+: l` · goal -/
example {α : Type} (a c : α) (s l : List α) (P : Prop → Prop) (h : P (c = a ∧ s <+: l)) :
    P (c :: s <+: a :: l) := by
  rw [List.cons_prefix_cons]
  exact h

/-! ## Contradictions and case splits -/

/-! ### R8. `rintro (⟨h1, h2⟩ | h3)` · goal `¬(A ∧ B ∨ C)` → two goals `False`, facts in context -/
example (A B C : Prop) (f : A → B → False) (g : C → False) : ¬(A ∧ B ∨ C) := by
  rintro (⟨h1, h2⟩ | h3)
  exact f h1 h2
  exact g h3

/-! ### R9. `exact h e` with `h : ¬A`, `e : A` · closes the goal `False`
`m ≠ a` means `m = a → False`, so it is used the same way. `h1.symm` turns `a = m` into `m = a`. -/
example (a m : Nat) (h : m ≠ a) (h1 : a = m) : False := by
  exact h h1.symm

/-! ### R10. `cases t with | nil => … | cons z u => …` · goal list: `t` is `[]`, or `t` is `z :: u`
(Here without `with`, one goal after the other.) -/
example (t : List Nat) (P : List Nat → Prop) (h0 : P []) (h1 : ∀ z u, P (z :: u)) : P t := by
  cases t
  exact h0
  rename_i z u
  exact h1 z u

/-! ### R11. `rw [f] at h` · context: `f` applied to a matching list → the right side of its equation -/
example (x : Nat) (t s : List Nat) (G : Prop)
    (g : (s <+: if x = 0 then 9 :: up t else x :: up t) → G) (h : s <+: up (x :: t)) : G := by
  rw [up] at h
  exact g h

/-! ### R12. `split at h` · goal list: `if c then … else …` in `h` → one goal with `c`, one with `¬c` -/
example (c : Prop) [Decidable c] (l r : List Nat) (P : List Nat → Prop) (G : Prop)
    (g1 : c → P l → G) (g2 : ¬c → P r → G) (h : P (if c then l else r)) : G := by
  split at h
  rename_i hc
  exact g1 hc h
  rename_i hc
  exact g2 hc h

/-! ### R13. `simp [List.infix_cons_iff]` · closes "two elements do not fit in a one-element list"
For `[]` plain `simp` is enough. -/
example (a b c : Nat) : ¬ [a, a, b] <:+: [b, c] := by
  simp [List.infix_cons_iff]

/-! ## Folds and hypotheses about every element -/

/-! ### R14. `induction l with` on `∀ s, …` · goal list: the IH holds for every start value `s`
A hypothesis about `l` (here `h`) becomes a condition of the IH. -/
example {α β : Type} (f : β → α → β) (l : List α) (A : α → Prop) (R : β → β → Prop)
    (h : ∀ x ∈ l, A x) (h0 : ∀ s, R s s)
    (h1 : ∀ x l, (∀ y ∈ x :: l, A y) → ((∀ y ∈ l, A y) → ∀ s, R (l.foldl f s) s) →
      ∀ s, R ((x :: l).foldl f s) s) :
    ∀ s, R (l.foldl f s) s := by
  induction l
  exact h0
  rename_i x l ih
  exact h1 x l h ih

/-! ### R15. `List.foldl_cons` · `(a :: l).foldl f s = l.foldl f (f s a)` · goal: first step done -/
example {α β : Type} (f : β → α → β) (s : β) (a : α) (l : List α) (P : β → Prop)
    (h : P (l.foldl f (f s a))) : P ((a :: l).foldl f s) := by
  rw [List.foldl_cons]
  exact h

/-! ### R16. `List.mem_cons_self : a ∈ a :: l`, `List.mem_cons_of_mem c : x ∈ l → x ∈ c :: l`
Use `h : ∀ x ∈ a :: l, A x` for the head, and for the elements of the tail. -/
example {α : Type} (a : α) (l : List α) (A : α → Prop) (G : Prop) (h : ∀ x ∈ a :: l, A x)
    (g : A a → (∀ x ∈ l, A x) → G) : G := by
  have hhead := h a List.mem_cons_self
  have htail : ∀ x ∈ l, A x := fun x hx => h x (List.mem_cons_of_mem _ hx)
  exact g hhead htail

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. `up` and `flatMap`: R2, then R4 with the IH -/
example (f : Nat → List Nat) (h9 : f 9 = f 0) (l : List Nat) :
    (up l).flatMap f = l.flatMap f := by
  fun_induction up l with
  | case1 => rfl
  | case2 t ih =>
    simp only [List.flatMap_cons]
    rw [ih, h9]
  | case3 x t h ih => simp only [List.flatMap_cons, ih]

/-! ### W2. What does `up l` start with? R10, R11, R12, then R7 and R9 -/
theorem up_head (l : List Nat) : ¬ [0] <+: up l := by
  intro h
  cases l with
  | nil => simp [up] at h
  | cons x t =>
    rw [up] at h
    split at h
    · rw [List.cons_prefix_cons] at h
      exact absurd h.1 (by decide)
    · rename_i hx
      rw [List.cons_prefix_cons] at h
      exact hx h.1.symm

/-! ### W3. No two zeros in a row in `up l`: R2, then R6, R7, R8, R9 -/
example (l : List Nat) : ¬ [0, 0] <:+: up l := by
  fun_induction up l with
  | case1 => simp
  | case2 t ih =>
    rw [List.infix_cons_iff, List.cons_prefix_cons]
    rintro (⟨h1, _⟩ | h2)
    · exact absurd h1 (by decide)
    · exact ih h2
  | case3 x t h ih =>
    rw [List.infix_cons_iff, List.cons_prefix_cons]
    rintro (⟨h1, _⟩ | h2)
    · exact h h1.symm
    · exact ih h2

/-! ### W4. The `cons` case of a fold: adding even numbers keeps the parity. R15, R16, R16
`ih` is what R14 gives: it holds for every start value and asks that the tail is even. -/
theorem parity_step (n d : Nat) (hd : d % 2 = 0) : (n + d) % 2 = n % 2 := by omega

example (d : Nat) (l : List Nat) (hl : ∀ x ∈ d :: l, x % 2 = 0)
    (ih : (∀ x ∈ l, x % 2 = 0) → ∀ s, l.foldl (fun n d => n + d) s % 2 = s % 2) (s : Nat) :
    (d :: l).foldl (fun n d => n + d) s % 2 = s % 2 := by
  rw [List.foldl_cons]
  rw [ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))]
  exact parity_step s d (hl d List.mem_cons_self)

end M413Guide
