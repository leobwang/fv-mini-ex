/- Guide for H131 (Vector clocks characterize happens-before).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis named `g` in an entry is only there to finish the example.
The entries use the guide's own objects below, NOT the exercise's `Exec`, `Step`, `HB` and clocks:
a road network `Roads` whose field `ferry` lists ferry crossings, the one-move relation `Move`
(drive one block along a street, or take a ferry), and its chains `Reach`. Vectors are plain
functions `u v w : ι → ℕ` on an index type `ι`.
Part W: worked combinations on objects that are NOT the exercise's.
Assumed: Lean basics (E001–E033), in particular `structure`, `inductive`, `induction` and `cases`.
-/
import Mathlib

namespace H131Guide

/-- A position: street `s` (one of three) and block `b` along it. -/
abbrev Pos := Fin 3 × ℕ

/-- A road network: `ferry q = some p` means a ferry runs from `p` to `q`; `none` means no ferry
arrives at `q`. -/
structure Roads where
  ferry : Pos → Option Pos

/-- One move: drive one block along street `s`, or take a ferry. The ferry's premise is named `hf`. -/
inductive Move (R : Roads) : Pos → Pos → Prop
  | drive (s : Fin 3) (b : ℕ) : Move R (s, b) (s, b + 1)
  | sail (p q : Pos) (hf : R.ferry q = some p) : Move R p q

/-- `Reach R p q`: a chain of one or more moves leads from `p` to `q`. -/
def Reach (R : Roads) : Pos → Pos → Prop := Relation.TransGen (Move R)

/-- A function defined by cases on the block number: 0 on block 0, `2 * b` on block `b + 1`. -/
def climb : Pos → ℕ
  | (_, 0) => 0
  | (_, b + 1) => 2 * b

/-! # Part R · Reference entries -/

/-! ## A vector equation, read in one slot -/

/-! ### R1. `have h := congrFun huv i` · context gains the equation of two functions at one argument
`congrFun : f = g → ∀ a, f a = g a`. -/
example {ι : Type} (u v : ι → ℕ) (i : ι) (G : Prop) (huv : u = v) (g : u i = v i → G) : G := by
  have h := congrFun huv i
  exact g h

/-! ### R2. `rw [Pi.add_apply] at h` · context: a slot of a sum → the sum of the slots -/
example {ι : Type} (u v : ι → ℕ) (i : ι) (P : ℕ → Prop) (G : Prop) (h : P ((u + v) i))
    (g : P (u i + v i) → G) : G := by
  rw [Pi.add_apply] at h
  exact g h

/-! ### R3. `rw [Pi.sup_apply] at h` · context: a slot of `u ⊔ v` → the larger of the two slots -/
example {ι : Type} (u v : ι → ℕ) (i : ι) (P : ℕ → Prop) (G : Prop) (h : P ((u ⊔ v) i))
    (g : P (max (u i) (v i)) → G) : G := by
  rw [Pi.sup_apply] at h
  exact g h

/-! ### R4. `rw [Pi.single_apply] at h` · context: a slot of `Pi.single j x` → an `if`
`Pi.single j x` is `x` in slot `j` and 0 in every other slot. -/
example {ι : Type} [DecidableEq ι] (i j : ι) (x : ℕ) (P : ℕ → Prop) (G : Prop)
    (h : P ((Pi.single j x : ι → ℕ) i)) (g : P (if i = j then x else 0) → G) : G := by
  rw [Pi.single_apply] at h
  exact g h

/-! ## One step raises a vector -/

/-! ### R5. `cases hm with | drive s b => ?_ | sail _ _ hf => ?_` · goal list: one goal per constructor
In case `drive`, `p` and `q` are replaced by `(s, b)` and `(s, b + 1)`. In case `sail` they stay, and the
premise enters the context as `hf`. The two `_` skip the constructor's arguments `p` and `q`. -/
example (R : Roads) (p q : Pos) (P : Pos → Pos → Prop) (hm : Move R p q)
    (g₁ : ∀ s b, P (s, b) (s, b + 1)) (g₂ : R.ferry q = some p → P p q) : P p q := by
  cases hm with
  | drive s b => ?_
  | sail _ _ hf => ?_
  · exact g₁ s b
  · exact g₂ hf

/-! ### R6. `rw [h, Option.elim_some]` · goal: `o.elim d u` → `u a`, when `h : o = some a`
`o.elim d u` reads an optional value `o`: it is `u a` when `o = some a`, and `d` when `o = none`. -/
example {α β : Type} (o : Option α) (a : α) (d : β) (u : α → β) (P : β → Prop) (h : o = some a)
    (g : P (u a)) : P (o.elim d u) := by
  rw [h]
  rw [Option.elim_some]
  exact g

/-! ### R7. `exact le_max_left _ _`, `exact le_max_right _ _` · closes `a ≤ max a b`, `b ≤ max a b` -/
example (a b : ℕ) : a ≤ max a b := by
  exact le_max_left _ _

example (a b : ℕ) : b ≤ max a b := by
  exact le_max_right _ _

/-! `exact` also evaluates a function defined by cases: `climb (s, b + 1)` is `2 * b`. -/
example (s : Fin 3) (b c : ℕ) : 2 * b ≤ max (climb (s, b + 1)) c := by
  exact le_max_left _ _

/-! ### R8. `rw [Pi.lt_def, Pi.le_def]` · goal: `<` on vectors → `≤` in every slot and `<` in one -/
example {ι : Type} (u v : ι → ℕ) (g : (∀ i, u i ≤ v i) ∧ ∃ i, u i < v i) : u < v := by
  rw [Pi.lt_def]
  rw [Pi.le_def]
  exact g

/-! ### R9. `rw [if_pos rfl] at h`, `rw [if_neg hp, add_zero] at h` · context: an `if` → its value -/
example {α : Type} [DecidableEq α] (a : α) (m : ℕ) (P : ℕ → Prop) (G : Prop)
    (h : P (m + if a = a then 5 else 0)) (g : P (m + 5) → G) : G := by
  rw [if_pos rfl] at h
  exact g h

example {α : Type} [DecidableEq α] (a b : α) (m : ℕ) (P : ℕ → Prop) (G : Prop) (hp : a ≠ b)
    (h : P (m + if a = b then 5 else 0)) (g : P m → G) : G := by
  rw [if_neg hp] at h
  rw [add_zero] at h
  exact g h

/-! ### R10. `omega` · closes a goal that follows by linear arithmetic over `ℕ` or `ℤ`, `max` included
Anything it cannot read, such as `u i` or an `if` over `ℕ`, is an unknown number. It also closes any goal when the
hypotheses contradict each other. -/
example (a b m : ℕ) (h : m = max a b + 4) : b + 2 < m := by
  omega

example (b : ℕ) (G : Prop) (h : b < 0) : G := by
  omega

/-! ## Along one line -/

/-! ### R11. `induction c with | zero => ?_ | succ m ih => ?_` · goal list: `c = 0` and `c = m + 1`
A hypothesis `h` about `c` stays in the context, evaluated in each case, and becomes a premise of `ih`. -/
example (P : ℕ → ℕ → Prop) (b c : ℕ) (h : b < c) (g₀ : b < 0 → P b 0)
    (g₁ : ∀ m, (b < m → P b m) → b < m + 1 → P b (m + 1)) : P b c := by
  induction c with
  | zero => ?_
  | succ m ih => ?_
  · exact g₀ h
  · exact g₁ m ih h

/-! ### R12. `simp only [climb] at h` · context: a function defined by cases → its value -/
example (s : Fin 3) (b m : ℕ) (G : Prop) (h : m = climb (s, b + 1) + 5) (g : m = 2 * b + 5 → G) :
    G := by
  simp only [climb] at h
  exact g h

/-! ### R13. `rcases Nat.lt_succ_iff_lt_or_eq.mp h with hm | rfl` · goal list: `b < m + 1` → `b < m`, `b = m`
`Nat.lt_succ_iff_lt_or_eq : a < b.succ ↔ a < b ∨ a = b`; `.mp` uses it from left to right. The pattern `rfl`
replaces one of the two variables by the other. -/
example (P : ℕ → ℕ → Prop) (b m : ℕ) (h : b < m + 1) (g₁ : b < m → P b m) (g₂ : P b b) : P b m := by
  rcases Nat.lt_succ_iff_lt_or_eq.mp h with hm | rfl
  · exact g₁ hm
  · exact g₂

/-! ### R14. `Relation.TransGen.single`, `.tail`, `.trans` · closes a chain
one step; a chain and one more step at its end; two chains. -/
example {α : Type} (r : α → α → Prop) (a b : α) (hab : r a b) : Relation.TransGen r a b := by
  exact Relation.TransGen.single hab

example {α : Type} (r : α → α → Prop) (a b c : α) (h : Relation.TransGen r a b) (hbc : r b c) :
    Relation.TransGen r a c := by
  exact h.tail hbc

example {α : Type} (r : α → α → Prop) (a b c : α) (h : Relation.TransGen r a b)
    (h' : Relation.TransGen r b c) : Relation.TransGen r a c := by
  exact h.trans h'

/-! ### R15. `exact Move.drive s b`, `exact Move.sail p q hf` · closes one step, by its constructor -/
example (R : Roads) (s : Fin 3) (b : ℕ) : Move R (s, b) (s, b + 1) := by
  exact Move.drive s b

example (R : Roads) (p q : Pos) (hf : R.ferry q = some p) : Move R p q := by
  exact Move.sail p q hf

/-! ### R16. `exact lt_trans h₁ h₂` · closes `u < w` from `h₁ : u < v` and `h₂ : v < w` -/
example {α : Type} [Preorder α] (u v w : α) (h₁ : u < v) (h₂ : v < w) : u < w := by
  exact lt_trans h₁ h₂

/-! ### R17. `obtain ⟨x, hA, hB⟩ := h` · context: an `∃`/`∧` → its parts, each with a name -/
example {α : Type} (A B : α → Prop) (G : Prop) (h : ∃ x, A x ∧ B x) (g : ∀ x, A x → B x → G) :
    G := by
  obtain ⟨x, hA, hB⟩ := h
  exact g x hA hB

/-! ## Where a number came from -/

/-! ### R18. `rw [h₁] at h₂ ⊢` · context and goal: `x` → `a` in `h₂` and in the goal -/
example {α : Type} (x a : α) (P Q : α → Prop) (h₁ : x = a) (h₂ : P x) (g : P a → Q a) : Q x := by
  rw [h₁] at h₂ ⊢
  exact g h₂

/-! With `←` the equation is used from right to left: `a` → `x`. -/
example {α : Type} (x a : α) (P Q : α → Prop) (h₁ : x = a) (h₂ : P a) (g : P x → Q x) : Q a := by
  rw [← h₁] at h₂ ⊢
  exact g h₂

/-! ### R19. `rcases max_choice a b with hm | hm` · goal list: the maximum is `a`, or it is `b`
`max_choice a b : max a b = a ∨ max a b = b`. -/
example (a b : ℕ) (P : ℕ → Prop) (g₁ : P a) (g₂ : P b) : P (max a b) := by
  rcases max_choice a b with hm | hm
  · rw [hm]
    exact g₁
  · rw [hm]
    exact g₂

/-! ### R20. `obtain ⟨s, b⟩ := q` · goal and context: a pair `q` → its two parts -/
example (P : Pos → Prop) (q : Pos) (g : ∀ s b, P (s, b)) : P q := by
  obtain ⟨s, b⟩ := q
  exact g s b

/-! ### R21. `cases b with | zero => ?_ | succ k => ?_` · goal list: `b = 0` and `b = k + 1` -/
example (P : Pos → Prop) (s : Fin 3) (b : ℕ) (g₀ : P (s, 0)) (g₁ : ∀ k, P (s, k + 1)) : P (s, b) := by
  cases b with
  | zero => ?_
  | succ k => ?_
  · exact g₀
  · exact g₁ k

/-! ### R22. `simp at h`, `simp [climb] at h` · closes the goal when `h` is false by computation
`none.elim 0 u` is the zero vector, so the first `h` says `0 < 0`. So does the second. -/
example {α ι : Type} (u : α → ι → ℕ) (i : ι) (G : Prop) (h : 0 < (none : Option α).elim 0 u i) :
    G := by
  simp at h

example (s : Fin 3) (G : Prop) (h : 0 < climb (s, 0)) : G := by
  simp [climb] at h

/-! ### R23. `exact ⟨a, ha, rfl⟩` · closes `∃ x, A x ∧ …`: the witness, then a proof of each part
`rfl` proves an equation whose sides compute to the same value. -/
example (A : Pos → Prop) (s : Fin 3) (b : ℕ) (ha : A (s, b)) :
    ∃ q, A q ∧ 2 * q.2 = climb (s, b + 1) := by
  exact ⟨(s, b), ha, rfl⟩

/-! ### R24. `cases ho : o with | none => ?_ | some a => ?_` · goal list: is there a value?
`ho :` keeps the answer as an equation. `o` is replaced in the goal, but not in the hypotheses. -/
example {α : Type} (o : Option α) (P Q : Option α → Prop) (h : Q o) (g₀ : Q none → P none)
    (g₁ : ∀ a, o = some a → P (some a)) : P o := by
  cases ho : o with
  | none => ?_
  | some a => ?_
  · rw [ho] at h
    exact g₀ h
  · exact g₁ a ho

/-! ## Walking back -/

/-! ### R25. `induction hk : size x using Nat.strong_induction_on generalizing x with | _ k ih => ?_`
goal: unchanged · context gains `ih`: the statement for every `x` of smaller size -/
example {α : Type} (size : α → ℕ) (Q P : α → Prop) (x : α) (h : Q x)
    (g : ∀ x, (∀ y, size y < size x → Q y → P y) → Q x → P x) : P x := by
  induction hk : size x using Nat.strong_induction_on generalizing x with
  | _ k ih => ?_
  subst hk
  exact g x (fun y hy hQ => ih (size y) hy y hQ rfl) h

/-! ### R26. `by_cases hp : A` · goal list: one goal with `hp : A`, one with `hp : ¬A`
`subst hp` then replaces a variable by the other side of the equation, everywhere. -/
example (P : Fin 3 → Pos → Prop) (s : Fin 3) (q : Pos) (g₁ : P q.1 q) (g₂ : s ≠ q.1 → P s q) :
    P s q := by
  by_cases hp : s = q.1
  · subst hp
    exact g₁
  · exact g₂ hp

/-! What `subst` changes: -/
example (P : Fin 3 → Pos → Prop) (s : Fin 3) (q : Pos) (hp : s = q.1) (g : P q.1 q) : P s q := by
  subst hp
  exact g

/-! ### R27. `Or.inl h`, `Or.inr h` · prove `A ∨ B`: choose the side that you can prove
`Or.inl` takes a proof of the left side `A`, `Or.inr` a proof of the right side `B`. -/
example (A B : Prop) (h : A) : A ∨ B := by
  exact Or.inl h

example (A B : Prop) (h : B) : A ∨ B := by
  exact Or.inr h

/-! Inside `⟨…⟩` they prove a part that is an `∨`. With `?_`, that side is the next goal. -/
example {α : Type} (A B C : α → Prop) (a : α) (ha : A a) (g : C a) : ∃ x, A x ∧ (B x ∨ C x) := by
  refine ⟨a, ha, Or.inr ?_⟩
  exact g

/-! ### R28. `rcases h with rfl | h` · goal list: an equation or something else
In the first goal the equation is used at once: one side is replaced by the other everywhere. -/
example (R : Roads) (P : Pos → Prop) (p : Pos) (s : Fin 3) (b : ℕ) (h : (s, b) = p ∨ Reach R (s, b) p)
    (g₁ : P (s, b)) (g₂ : Reach R (s, b) p → P p) : P p := by
  rcases h with rfl | h
  · exact g₁
  · exact g₂ h

/-! ## Comparing two events -/

/-! ### R29. `induction h with | single hm => ?_ | tail _ hm ih => ?_` · goal list: one goal per rule
`single` is a chain of one step; `tail` is a chain to `b✝`, then one step `hm : r b✝ c✝`. `ih` is the goal
for `b✝`. -/
example {α : Type} (r : α → α → Prop) (P : α → α → Prop) (a b : α) (g₁ : ∀ y, r a y → P a y)
    (g₂ : ∀ y z, r y z → P a y → P a z) (h : Relation.TransGen r a b) : P a b := by
  induction h with
  | single hm => ?_
  | tail _ hm ih => ?_
  · exact g₁ _ hm
  · exact g₂ _ _ hm ih

/-! ### R30. `have hi : u i ≤ v i := h.le i` · context gains `≤` in one slot, from `h : u < v`
Write the type out: without it, `omega` does not recognise the `≤`. -/
example {ι : Type} (u v : ι → ℕ) (i : ι) (G : Prop) (h : u < v) (g : u i ≤ v i → G) : G := by
  have hi : u i ≤ v i := h.le i
  exact g hi

/-! ### R31. `rcases lt_trichotomy b c with hlt | rfl | hgt` · goal list: `b < c`, `b = c`, `c < b` -/
example (P : ℕ → ℕ → Prop) (b c : ℕ) (g₁ : b < c → P b c) (g₂ : P b b) (g₃ : c < b → P b c) :
    P b c := by
  rcases lt_trichotomy b c with hlt | rfl | hgt
  · exact g₁ hlt
  · exact g₂
  · exact g₃ hgt

/-! ### R32. `exact absurd h (lt_irrefl _)` · closes any goal from `h : u < u` -/
example {α : Type} [Preorder α] (u : α) (G : Prop) (h : u < u) : G := by
  exact absurd h (lt_irrefl _)

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. Read a vector equation in one slot: R1, R2, R4, R10
The `if` stays: to `omega` it is some number `≥ 0`. -/
example {ι : Type} [DecidableEq ι] (u w : ι → ℕ) (j : ι) (hw : w = u + Pi.single j 3) (i : ι) :
    u i ≤ w i := by
  have h := congrFun hw i
  rw [Pi.add_apply] at h
  rw [Pi.single_apply] at h
  omega

/-! ### W2. Vectors compare slot by slot: R8, then `decide`
`(2, 0)` and `(1, 1)` are incomparable: each is larger in one slot. Two events with such clocks are
concurrent. -/
example : ¬ ![2, 0] < ![1, 1] ∧ ¬ ![1, 1] < ![2, 0] := by
  rw [Pi.lt_def, Pi.le_def, Pi.lt_def, Pi.le_def]
  decide

/-! ### W3. A chain along street `s`, by induction on the block: R11, R14, R15 -/
example (R : Roads) (s : Fin 3) (b : ℕ) : Reach R (s, 0) (s, b + 1) := by
  induction b with
  | zero => ?_
  | succ m ih => ?_
  · exact Relation.TransGen.single (Move.drive s 0)
  · exact ih.tail (Move.drive s (m + 1))

/-! ### W4. Walk back until you cannot: R25, R24, R27, R17, R28, R14
A folder tree: `parent x = some y` says that folder `x` lies in folder `y`, and `depth` is smaller for the
parent. Every folder is a top folder, or lies below one: a chain of `parent` steps leads down to it. -/
example {α : Type} (parent : α → Option α) (depth : α → ℕ)
    (hd : ∀ x y, parent x = some y → depth y < depth x) (x : α) :
    ∃ r, parent r = none ∧ (r = x ∨ Relation.TransGen (fun a b => parent b = some a) r x) := by
  induction hk : depth x using Nat.strong_induction_on generalizing x with
  | _ k ih => ?_
  cases hx : parent x with
  | none => ?_
  | some y => ?_
  · exact ⟨x, hx, Or.inl rfl⟩
  have hlt := hd x y hx
  rw [hk] at hlt
  obtain ⟨r, hr, hb⟩ := ih (depth y) hlt y rfl
  refine ⟨r, hr, Or.inr ?_⟩
  rcases hb with rfl | hb
  · exact Relation.TransGen.single hx
  · exact hb.tail hx

end H131Guide
