/- Guide for E148 (Security labels and low-equivalence).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
The label entries use the type `Lvl` below (`pub | priv`) and `Lvl.meet`, NOT the exercise's `Lbl`
and `Lbl.join`.
Part W: worked combinations on objects that are NOT the exercise's.
Assumed: Lean basics up to E033, in particular `inductive` and `cases` on an enumeration (E018),
`Iff` (E005), `rfl` (E001) and `<;>` (E016, E031).
-/

namespace E148Guide

/-- Two levels: `pub` (anyone may read) and `priv` (owner only). -/
inductive Lvl where
  | pub | priv
  deriving DecidableEq

/-- Greatest lower bound: `a.meet b` is `priv` only when both are `priv`. It matches on its first
argument only; the second is passed through or ignored. -/
def Lvl.meet : Lvl → Lvl → Lvl
  | .priv, b => b
  | .pub, _ => .pub

/-! # Part R · Reference entries -/

/-! ## Labels: case analysis and computation -/

/-! ### R1. `cases a` · context loses `a : Lvl`; goal → one goal per constructor -/
example (P : Lvl → Prop) (hp : P .pub) (hq : P .priv) (a : Lvl) : P a := by
  cases a
  exact hp
  exact hq

/-! ### R2. `simp only [Lvl.meet]` · goal: `meet` on a constructor FIRST argument → that arm
The second argument `b` may stay a variable: the match looks only at the first one. -/
example (P : Lvl → Prop) (b : Lvl) (h : P b) : P (Lvl.priv.meet b) := by
  simp only [Lvl.meet]
  exact h

/-! ### R3. `simp` · closes a goal that becomes `p ↔ p` after `c = c ↦ True`,
`c₁ = c₂ ↦ False` (different constructors), `True ∧ q ↦ q`, `False ∧ q ↦ False` -/
example (Q : Prop) : (Lvl.priv = Lvl.priv ∧ Q) ↔ Q := by
  simp

/-! ## Equivalence relations -/

/-! ### R4. `constructor` on `Equivalence r` · goal → three goals: `refl`, `symm`, `trans`
`Equivalence r` is a structure; `constructor` asks for its three fields. The term form is the
anonymous constructor `⟨hr, hs, ht⟩`. -/
example {α : Type} (r : α → α → Prop) (hr : ∀ x, r x x) (hs : ∀ {x y}, r x y → r y x)
    (ht : ∀ {x y z}, r x y → r y z → r x z) : Equivalence r := by
  constructor
  exact hr
  exact hs
  exact ht

/-! ### R5. `intro x y h` on `∀ {x y}, r x y → r y x` · context gains `x y` and `h`
Binders in braces `{x y}` (implicit) are introduced exactly like `(x y)`. -/
example {α : Type} (r : α → α → Prop) (h : ∀ x y, r x y → r y x) :
    ∀ {x y : α}, r x y → r y x := by
  intro x y hxy
  exact h x y hxy

/-! ### R6. `intro n` on a defined predicate · `intro` unfolds the definition to reach its `∀`
`Bounded f c` is not literally a `∀`, but its body is, and `intro` looks through the name. -/
def Bounded (f : Nat → Int) (c : Int) : Prop := ∀ n, f n ≤ c

example (f : Nat → Int) (c : Int) (h : ∀ n, f n ≤ c) : Bounded f c := by
  intro n
  exact h n

/-! ### R7. `have e := h x hx` · context gains `e`: a `∀ … → …` hypothesis applied to a point
`h x hx` feeds `h` the value `x` and then the proof `hx` of its premise. -/
example {β γ : Type} (S : β → Prop) (f g : β → γ) (h : ∀ x, S x → f x = g x) (x : β) (hx : S x)
    (P : Prop) (k : f x = g x → P) : P := by
  have e := h x hx
  exact k e

/-! ### R8. `Eq.symm` · `e : a = b` gives `e.symm : b = a`; closes the flipped goal -/
example {γ : Type} (a b : γ) (e : a = b) : b = a := by
  exact e.symm

/-! ### R9. `Eq.trans` · `e₁ : a = b` and `e₂ : b = c` give `e₁.trans e₂ : a = c` -/
example {γ : Type} (a b c : γ) (e₁ : a = b) (e₂ : b = c) : a = c := by
  exact e₁.trans e₂

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. `meet` is `pub` when either side is: R1, then R2 → R3 on each goal -/
example (a b : Lvl) : a.meet b = .pub ↔ a = .pub ∨ b = .pub := by
  cases a
  all_goals simp only [Lvl.meet]
  all_goals simp

/-! ### W2. Same remainder mod 2 is an equivalence: R4, then R5 and rfl / R8 / R9 -/
example : Equivalence (fun a b : Nat => a % 2 = b % 2) := by
  constructor
  · intro a
    rfl
  · intro a b h
    exact h.symm
  · intro a b c h₁ h₂
    exact h₁.trans h₂

end E148Guide
