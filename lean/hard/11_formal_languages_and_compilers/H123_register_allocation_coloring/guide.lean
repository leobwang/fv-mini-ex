/- Guide for H123 (Register allocation by interference-graph coloring).
Part R: one reference entry per tactic or lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
The entries run on toy objects (NOT the exercise's): environments `Env := Nat → Int` with a point
update `put`, counter programs `List Nat` run by `bump`, binary trees `Tree` with numbers at the leaves,
lists of pairs made by `ups`, and `top`, the largest number of a list.
Part W: worked combinations on the toy objects.
Assumed: Lean basics (E001–E033). Core Lean only, no Mathlib.
-/

namespace H123Guide

/-! ## The toy objects (not the exercise's) -/

/-- An environment: variable `x` has value `s x`. -/
abbrev Env := Nat → Int

/-- Point update: `put s x v` is `s` with `x` now holding `v`. -/
def put (s : Env) (x : Nat) (v : Int) : Env := fun z => if z = x then v else s z

/-- A counter program is a list of variables; running it adds 1 to each of them, front to back. -/
def bump : List Nat → Env → Env
  | [], s => s
  | x :: q, s => bump q (put s x (s x + 1))

/-- A binary tree with a number at every leaf. -/
inductive Tree where
  | leaf (n : Nat)
  | node (l r : Tree)

/-- The numbers at the leaves. -/
def leaves : Tree → List Nat
  | .leaf n => [n]
  | .node l r => leaves l ++ leaves r

/-- The sum of the leaves. -/
def total : Tree → Nat
  | .leaf n => n
  | .node l r => total l + total r

/-- The pairs `(w, z)` for every `z` of the list that is larger than `w`. -/
def ups (w : Nat) (l : List Nat) : List (Nat × Nat) := (l.filter (w < ·)).map (fun z => (w, z))

/-- The largest number of a list, 0 for the empty list. -/
def top : List Nat → Nat
  | [] => 0
  | w :: l => if top l ≤ w then w else top l

/-! # Part R · Reference entries -/

/-! ## Expressions: induction on a tree -/

/-! ### R1. `induction t with | leaf n => … | node l r ihl ihr => …` · goal list: one goal per constructor
In `node` the context gains one induction hypothesis per subtree. Here `?_` postpones each case,
so that you see all goals at once. Normally you write the proof of a case after its `=>` (W1). -/
example (Q : Tree → Prop) (h1 : ∀ n, Q (.leaf n)) (h2 : ∀ l r, Q l → Q r → Q (.node l r)) (t : Tree) :
    Q t := by
  induction t with
  | leaf n => ?_
  | node l r ihl ihr => ?_
  · exact h1 n
  · exact h2 l r ihl ihr

/-! ### R2. `rfl` · closes an equation whose two sides compute to the same thing -/
example (n : Nat) : total (.leaf n) = n := by
  rfl

/-! ### R3. `exact h` up to unfolding · closes `P (bump [] s)` with `h : P s`
`bump [] s` computes to `s`, so `h` already has the goal's type. -/
example (s : Env) (P : Env → Prop) (h : P s) : P (bump [] s) := by
  exact h

/-! ### R4. Use a bounded `∀` at one element · goal: `Q z` → `z` is in the list; `simp` proves that
In one step: `h z (by simp [hz, hzx])`. Give `simp` the definition that builds the list, and the facts
that decide membership. It knows `List.mem_append`, `List.mem_filter`, `List.mem_cons`, `List.mem_map`. -/
example (Q : Nat → Prop) (l m : List Nat) (x z : Nat) (h : ∀ w ∈ l.filter (· ≠ x) ++ m, Q w)
    (hz : z ∈ l) (hzx : ¬z = x) : Q z := by
  apply h
  simp [hz, hzx]

/-! ### R5. `simp only [total]` · goal: `total (l.node r)` → its defining equation, one step -/
example (l r : Tree) (P : Nat → Prop) (h : P (total l + total r)) : P (total (.node l r)) := by
  simp only [total]
  exact h

/-! ### R6. `rw [ih e]` when `ih` has a premise · goal: rewritten; `e` is a proof of the premise
A premise about fewer elements comes from the hypothesis about all of them: `e` is a function that takes
`w` and `hw : w ∈ m` and calls `h`, as in R4. -/
example (Q : Nat → Prop) (l m : List Nat) (a b : Nat) (ih : (∀ w ∈ m, Q w) → a = b)
    (h : ∀ w ∈ l ++ m, Q w) (P : Nat → Prop) (g : P b) : P a := by
  rw [ih fun w hw => h w (by simp [hw])]
  exact g

/-! ## Facts and case splits -/

/-! ### R7. `have h : T := e` · context gains `h : T`; goal unchanged -/
example (T G : Prop) (e : T) (g : T → G) : G := by
  have h : T := e
  exact g h

/-! ### R8. `intro z hz` on a bounded `∀` · context gains `z` and `hz : z ∈ l` -/
example (Q : Nat → Prop) (l : List Nat) (h : ∀ z, Q z) : ∀ z ∈ l, Q z := by
  intro z hz
  exact h z

/-! ### R9. `by_cases hx : c` · goal list: one goal with `hx : c`, one with `hx : ¬c` -/
example (c G : Prop) (hyes : c → G) (hno : ¬c → G) : G := by
  by_cases hx : c
  · exact hyes hx
  · exact hno hx

/-! ### R10. `subst hx` · context: `hx : x = e` is used up and `x` is replaced by `e` everywhere
For `hzx : z = x` between two variables, `x` is replaced by `z`. -/
example (t l r : Tree) (P : Tree → Prop) (h : P (.node l r)) (ht : t = .node l r) : P t := by
  subst ht
  exact h

/-! ## Reading a state after a write -/

/-! ### R11. `simp only [put, if_pos]` · goal: `put s z v z` → `v` -/
example (s : Env) (z : Nat) (v : Int) (P : Int → Prop) (h : P v) : P (put s z v z) := by
  simp only [put, if_pos]
  exact h

/-! ### R12. `simp only [put, if_neg hzx]` · goal: `put s x v z` → `s z` when `hzx : ¬z = x`
With `simp only [put]` alone the `if` stays. `if_neg` needs the negation of exactly this condition. -/
example (s : Env) (x z : Nat) (v : Int) (hzx : ¬z = x) (P : Int → Prop) (h : P (s z)) :
    P (put s x v z) := by
  simp only [put]
  simp only [if_neg hzx]
  exact h

/-! ### R13. `ite_self` · `(if c then a else a) = a` · goal: an `if` with two equal branches → the branch
No proof of `c` or `¬c` is needed. `simp only [hab, ite_self]` first makes the branches equal. -/
example (c : Prop) [Decidable c] (a b : Int) (hab : b = a) (P : Int → Prop) (h : P a) :
    P (if c then a else b) := by
  simp only [hab]
  simp only [ite_self]
  exact h

/-! ### R14. A bounded `∀` over pairs, used at the pair `(x, z)` · context gains the fact for `x` and `z`
`e.1` and `e.2` are the two components of `e`. Write the type of the fact: without it Lean shows
`f (x, z).fst ≠ f (x, z).snd`. -/
example (f : Nat → Nat) (E : List (Nat × Nat)) (h : ∀ e ∈ E, f e.1 ≠ f e.2) (x z : Nat)
    (hE : (x, z) ∈ E) (G : Prop) (g : f x ≠ f z → G) : G := by
  have hne : f x ≠ f z := h (x, z) hE
  exact g hne

/-! ### R14, continued. `simp` on "is this pair in a mapped list?" · goal → facts about `z`
`List.mem_map` says `b ∈ l.map f ↔ ∃ a, a ∈ l ∧ f a = b`; `simp` solves `(x, a) = (x, z)` by itself. -/
example (x z : Nat) (l : List Nat) (h : z ∈ l ∧ x < z) : (x, z) ∈ ups x l := by
  simp [ups]
  exact h

/-! ### R15. `hne.symm` · from `a ≠ b` to `b ≠ a` · goal: `if_neg` with the condition the other way round -/
example (a b : Nat) (u v : Int) (hne : a ≠ b) (P : Int → Prop) (h : P v) :
    P (if b = a then u else v) := by
  simp only [if_neg hne.symm]
  exact h

/-! ## Programs and lists: induction with a changing state -/

/-! ### R16. `induction l generalizing b c` · goal list; the IH is `∀ b c, …`, usable at ANY `b` and `c`
Write `induction l generalizing b c with | nil => … | cons x l ih => …` to name the parts (W3). Without
`generalizing`, `ih` speaks about the fixed `b` and `c` only. A hypothesis about `l` itself always becomes a
premise of `ih` (W4). -/
example {α β : Type} (Q : List α → β → β → Prop) (hnil : ∀ b c, Q [] b c)
    (hcons : ∀ x l, (∀ b c, Q l b c) → ∀ b c, Q (x :: l) b c) (l : List α) (b c : β) :
    Q l b c := by
  induction l generalizing b c with
  | nil => ?_
  | cons x l ih => ?_
  · exact hnil b c
  · exact hcons x l ih b c

/-! ### R17. `obtain ⟨x, a⟩ := xa` · context: a pair `xa : α × β` → its components `x a` -/
example {α β : Type} (P : α × β → Prop) (h : ∀ x a, P (x, a)) (xa : α × β) : P xa := by
  obtain ⟨x, a⟩ := xa
  exact h x a

/-! ### R18. `apply ih` up to unfolding · goal list: the premises of `ih`, one goal each
`bump (x :: q) s` computes to `bump q (put s x (s x + 1))`, so `apply` takes that state for the `s` of
`ih`. This needs an IH that holds for all states (R16). -/
example (q : List Nat) (x : Nat) (s : Env) (A : Prop) (P Q : Env → Prop)
    (ih : ∀ s, A → Q s → P (bump q s)) (ha : A) (h : Q (put s x (s x + 1))) : P (bump (x :: q) s) := by
  apply ih
  · exact ha
  · exact h

/-! ### R19. `contradiction` · closes any goal when a hypothesis is impossible, such as `z ∈ []` -/
example (z : Nat) (G : Prop) (hz : z ∈ ([] : List Nat)) : G := by
  contradiction

/-! ### R20. `simpa [hzw] using hz` · closes the goal: `simp` simplifies `hz` and the goal until they agree
`hz : z ∈ w :: l` is `z = w ∨ z ∈ l` (`List.mem_cons`), and `hzw` removes the first half. -/
example (z w : Nat) (l : List Nat) (hz : z ∈ w :: l) (hzw : ¬z = w) : z ∈ l := by
  simpa [hzw] using hz

/-! ### R21. `apply gen` when `gen` speaks about any related `a b` · goal: the special case → `gen`'s premises
Lean reads `a` and `b` off the goal. -/
example {σ : Type} (A : Prop) (R Q : σ → σ → Prop) (gen : ∀ a b, A → R a b → Q a b) (a b : σ) (ha : A)
    (hr : R a b) : Q a b := by
  apply gen
  · exact ha
  · exact hr

/-! ### R22. `List.mem_append_left m hw : w ∈ l ++ m` from `hw : w ∈ l`; `List.mem_append_right l hw` from `w ∈ m`
Goal: membership in `l ++ m` → membership in one part. The explicit argument is the OTHER list; `_` is enough. -/
example (w : Nat) (l m : List Nat) (hw : w ∈ l) : w ∈ l ++ m := by
  apply List.mem_append_left
  exact hw

example (w : Nat) (l m : List Nat) (hw : w ∈ m) : w ∈ l ++ m := by
  apply List.mem_append_right
  exact hw

/-! ## A concrete instance -/

/-! ### R23. `refine ⟨a, ?_, ?_⟩` · goal: `∃ x, A x ∧ B x` → `A a` and `B a` -/
example {α : Type} (A B : α → Prop) (a : α) (ha : A a) (hb : B a) : ∃ x, A x ∧ B x := by
  refine ⟨a, ?_, ?_⟩
  · exact ha
  · exact hb

/-! ### R24. `fun x => [a, b, c].getD x d` · a function given by a table: entry `x` of the list, else `d`
It computes, so `rfl` and `decide` can evaluate it. The entries may have type `Fin n`. -/
example (P : Fin 6 → Prop) (h : P 5) : P ([2, 5, 1].getD 1 0) := by
  change P 5
  exact h

/-! ### R25. `decide` · closes a true statement without variables by computing it
A bounded `∀` over a concrete list is computed too. -/
example : ∀ e ∈ [(1, 2), (3, 5)], e.1 < e.2 := by
  decide

/-! # Part W · Worked combinations (toy objects, not the exercise's) -/

/-! ### W1. Induction on a tree with a hypothesis about its leaves: R1, R4, R5, R6 -/
example (t : Tree) (h : ∀ n ∈ leaves t, n = 0) : total t = 0 := by
  induction t with
  | leaf n => exact h n (by simp [leaves])
  | node l r ihl ihr =>
    simp only [total]
    rw [ihl fun n hn => h n (by simp [leaves, hn])]
    rw [ihr fun n hn => h n (by simp [leaves, hn])]

/-! ### W2. From a fact about pairs to the value of an `if`: R14, R15 -/
example (f : Nat → Nat) (w z : Nat) (l : List Nat) (m : List (Nat × Nat))
    (h : ∀ e ∈ ups w l ++ m, f e.1 ≠ f e.2) (hz : z ∈ l) (hwz : w < z) :
    (if f z = f w then 0 else 1) = 1 := by
  have hne : f w ≠ f z := h (w, z) (by simp [ups, hz, hwz])
  simp only [if_neg hne.symm]

/-! ### W3. Induction with the state generalized and two premises: R16, R18, R4, R12
A counter program does not change a variable that is not in it. -/
example (q : List Nat) (z : Nat) (s : Env) (n : Int) (hq : ∀ x ∈ q, ¬z = x) (hn : s z = n) :
    bump q s z = n := by
  induction q generalizing s with
  | nil => exact hn
  | cons x q ih =>
    apply ih
    · exact fun y hy => hq y (by simp [hy])
    · simp only [put, if_neg (hq x (by simp))]
      exact hn

/-! ### W4. A hypothesis about the list becomes a premise of `ih`: R16, R9, R6
Here `ih : (∀ x ∈ l, x ≤ k) → top l ≤ k`. -/
example (l : List Nat) (k : Nat) (h : ∀ x ∈ l, x ≤ k) : top l ≤ k := by
  induction l with
  | nil => exact Nat.zero_le k
  | cons w l ih =>
    by_cases hw : top l ≤ w
    · simp only [top, if_pos hw]
      exact h w (by simp)
    · simp only [top, if_neg hw]
      exact ih fun x hx => h x (by simp [hx])

/-! ### W5. A bounded `∀` proved by induction: R16, R8, R19, R9, R20 -/
example (l : List Nat) : ∀ z ∈ l, z ≤ l.sum := by
  induction l with
  | nil => intro z hz; contradiction
  | cons w l ih =>
    intro z hz
    simp only [List.sum_cons]
    by_cases hzw : z = w
    · subst hzw
      exact Nat.le_add_right z l.sum
    · have hz' : z ∈ l := by simpa [hzw] using hz
      exact Nat.le_trans (ih z hz') (Nat.le_add_left l.sum w)

/-! ### W6. A table as a witness: R23, R24, R25 -/
example : ∃ f : Nat → Fin 4, ∀ x ∈ [0, 1, 2], (f x).val + x = 3 := by
  refine ⟨fun x => [3, 2, 1].getD x 0, ?_⟩
  decide

end H123Guide
