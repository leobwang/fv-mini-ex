/- Guide for M216 (Lamport clocks: the clock condition and its failed converse).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis named `g` in an entry is only there to finish the example.
The entries use the guide's own objects below, NOT the exercise's `Exec`, `Step`, `HB` and clocks:
a road network `Roads` whose field `ferry` lists ferry crossings, the one-move relation `Move`
(drive one block along a street, or take a ferry), its chains `Reach`, and the network `R₀`.
Part W: worked combinations on that road network.
Assumed: Lean basics (E001–E033), in particular `structure`, `inductive`, `induction` and `cases`.
-/
import Mathlib

namespace M216Guide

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

/-- One ferry, from street 2 block 4 to street 0 block 1. -/
def R₀ : Roads where
  ferry q := if q = (0, 1) then some (2, 4) else none

/-- A price list `c` is `Capped` when no position costs more than its block number plus 3. -/
def Capped (c : Pos → ℕ) : Prop := ∀ q, c q ≤ q.2 + 3

/-- A function defined by cases on the block number: 7 on block 0, `2 * b` on block `b + 1`. -/
def climb : Pos → ℕ
  | (_, 0) => 7
  | (_, b + 1) => 2 * b

/-! # Part R · Reference entries -/

/-! ## One step -/

/-! ### R1. `cases hm with | drive s b => ?_ | sail _ _ hf => ?_` · goal list: one goal per constructor
In case `drive`, `p` and `q` are replaced by `(s, b)` and `(s, b + 1)`. In case `sail` they stay, and the
premise enters the context as `hf`. The two `_` skip the constructor's arguments `p` and `q`. -/
example (R : Roads) (p q : Pos) (P : Pos → Pos → Prop) (hm : Move R p q)
    (g₁ : ∀ s b, P (s, b) (s, b + 1)) (g₂ : R.ferry q = some p → P p q) : P p q := by
  cases hm with
  | drive s b => ?_
  | sail _ _ hf => ?_
  · exact g₁ s b
  · exact g₂ hf

/-! ### R2. `have hq := hc (s, b + 1)` · context gains the rule at one point
`Capped c` is a name for `∀ q, …`; applying `hc` looks through the name, so no `unfold` is needed. -/
example (c : Pos → ℕ) (s : Fin 3) (b : ℕ) (G : Prop) (hc : Capped c)
    (g : c (s, b + 1) ≤ (s, b + 1).2 + 3 → G) : G := by
  have hq := hc (s, b + 1)
  exact g hq

/-! ### R3. `simp only [climb] at h` · context: a function defined by cases → its value -/
example (s : Fin 3) (b m : ℕ) (G : Prop) (h : m = climb (s, b + 1) + 5) (g : m = 2 * b + 5 → G) :
    G := by
  simp only [climb] at h
  exact g h

/-! ### R4. `rw [h₁] at h₂` · context: `x` → `a` inside `h₂` -/
example {α : Type} (x a : α) (P : α → Prop) (G : Prop) (h₁ : x = a) (h₂ : P x) (g : P a → G) : G := by
  rw [h₁] at h₂
  exact g h₂

/-! ### R5. `rw [Option.elim_some] at h` · context: `(some a).elim d u` → `u a`
`o.elim d u` reads an optional value `o`: it is `u a` when `o = some a`, and `d` when `o = none`. -/
example {α β : Type} (a : α) (d : β) (u : α → β) (P : β → Prop) (G : Prop)
    (h : P ((some a).elim d u)) (g : P (u a) → G) : G := by
  rw [Option.elim_some] at h
  exact g h

/-! ### R6. `omega` with `max` · closes a linear (in)equality over `ℕ` or `ℤ`
Anything it cannot read, such as `c p`, is an unknown number. -/
example (a b m : ℕ) (h : m = max a b + 4) : b + 2 < m := by
  omega

/-! ## A chain of steps -/

/-! ### R7. `induction h with | single hm => ?_ | tail _ hm ih => ?_` · goal list: one goal per rule
`Relation.TransGen r a b`: one or more `r`-steps lead from `a` to `b`. Its two rules are `single` (one step)
and `tail` (a chain to `b✝`, then one step `r b✝ c✝`). `ih` is the goal for `b✝`. -/
example {α : Type} (r : α → α → Prop) (P : α → α → Prop) (a b : α) (g₁ : ∀ y, r a y → P a y)
    (g₂ : ∀ y z, r y z → P a y → P a z) (h : Relation.TransGen r a b) : P a b := by
  induction h with
  | single hm => ?_
  | tail _ hm ih => ?_
  · exact g₁ _ hm
  · exact g₂ _ _ hm ih

/-! ### R8. `exact lt_trans h₁ h₂` · closes `a < c` from `h₁ : a < b` and `h₂ : b < c` -/
example (a b c : ℕ) (h₁ : a < b) (h₂ : b < c) : a < c := by
  exact lt_trans h₁ h₂

/-! ## Building a counterexample -/

/-! ### R9. `def … where` for a structure with proof fields · one line per field
A field that is a statement gets a proof, `by …`. -/
structure Lift where
  floor : ℕ → ℕ
  up : ∀ t, floor t < floor (t + 1)

def fastLift : Lift where
  floor t := 3 * t + 2
  up := by simp

/-! The goal of the field `up`, after Lean has put in the field `floor`: -/
example : ∀ t, 3 * t + 2 < 3 * (t + 1) + 2 := by
  simp

/-! ### R10. `simp [R₀] at hf` · closes the goal when `hf` is false for the concrete `R₀`
`R₀.ferry (1, 0)` evaluates to `none`, and `none = some p` is impossible. -/
example (p : Pos) (G : Prop) (hf : R₀.ferry (1, 0) = some p) : G := by
  simp [R₀] at hf

/-! ### R11. `refine ⟨a, b, ?_, ?_⟩` · goal: `∃ x y, …` → the parts of the `∧`, for `x := a`, `y := b` -/
example {α β : Type} (a : α) (b : β) (P : α → Prop) (T : α → β → Prop) (hP : P a) (hT : ¬ T a b) :
    ∃ x y, P x ∧ ¬ T x y := by
  refine ⟨a, b, ?_, ?_⟩
  exacts [hP, hT]

/-! ### R12. `obtain ⟨s, b⟩ := q` · goal and context: a pair `q` → its two parts -/
example (P : Pos → Prop) (q : Pos) (g : ∀ s b, P (s, b)) : P q := by
  obtain ⟨s, b⟩ := q
  exact g s b

/-! ### R13. `cases b with | zero => ?_ | succ k => ?_` · goal list: `b = 0` and `b = k + 1` -/
example (P : Pos → Prop) (s : Fin 3) (b : ℕ) (g₀ : P (s, 0)) (g₁ : ∀ k, P (s, k + 1)) : P (s, b) := by
  cases b with
  | zero => ?_
  | succ k => ?_
  · exact g₀
  · exact g₁ k

/-! ### R14. `intro h` on `¬ A` · context gains `h : A`, goal → `False` -/
example (A : Prop) (g : A → False) : ¬ A := by
  intro h
  exact g h

/-! ### R15. `simp at h` · closes the goal when `h` is false by computation
Here `h` says that street 2 is street 1. -/
example (G : Prop) (h : ((2, 0) : Pos).1 = ((1, 5) : Pos).1) : G := by
  simp at h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A rule that reads the ferry's start: R2, R4, R5, R6
The price of `q` is twice the price at the start of the ferry to `q`, or 2 if no ferry arrives. -/
example (R : Roads) (c : Pos → ℕ) (hc : ∀ q, c q = 2 * (R.ferry q).elim 1 c) (p q : Pos)
    (hf : R.ferry q = some p) (hp : 1 ≤ c p) : c p < c q := by
  have hq := hc q
  rw [hf] at hq
  rw [Option.elim_some] at hq
  omega

/-! ### W2. One move in `R₀` never enters street 1 from outside: R1, R10
In case `sail`, `simp [R₀] at hf` does not close the goal, because `R₀` has one ferry. It leaves what `hf`
says about that ferry: where it arrives and where it starts. -/
theorem off_street_one_move (p q : Pos) (hm : Move R₀ p q) (hp : p.1 ≠ 1) : q.1 ≠ 1 := by
  cases hm with
  | drive s b => ?_
  | sail _ _ hf => ?_
  · exact hp
  simp [R₀] at hf
  rw [hf.1]
  simp

/-! ### W3. The same for every chain, by R7 and W2 -/
theorem off_street_one (p q : Pos) (h : Reach R₀ p q) (hp : p.1 ≠ 1) : q.1 ≠ 1 := by
  induction h with
  | single hm => ?_
  | tail _ hm ih => ?_
  · exact off_street_one_move _ _ hm hp
  · exact off_street_one_move _ _ hm ih

/-! ### W4. So some chains do not exist: R14, W3, then a contradiction
`hq` says `1 ≠ 1`, which `simp` refutes as in R15. -/
example : ¬ Reach R₀ (0, 0) (1, 5) := by
  intro h
  have hq := off_street_one _ _ h (by simp)
  simp at hq

end M216Guide
