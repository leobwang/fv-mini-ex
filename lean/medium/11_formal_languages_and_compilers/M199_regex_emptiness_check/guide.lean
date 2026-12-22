/- Guide for M199 (Deciding whether a regular expression matches nothing).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`F` stands for "the rest of your goal": the step changes only the part shown inside `F (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (counting letters, two
languages with no common word, one language that is not `0`).
Assumed: Lean basics.
-/
import Mathlib.Computability.RegularExpressions
import Mathlib.Tactic

namespace M199Guide

/-- `true` when no letter occurs in the expression. -/
def letterFree {β : Type} : RegularExpression β → Bool
  | .zero | .epsilon => true
  | .char _ => false
  | .star P => letterFree P
  | .plus P Q | .comp P Q => letterFree P && letterFree Q

/-- How many letters occur in the expression. -/
def letters {β : Type} : RegularExpression β → ℕ
  | .zero | .epsilon => 0
  | .char _ => 1
  | .star P => letters P
  | .plus P Q | .comp P Q => letters P + letters Q

/-- How many constructors the expression is built from. -/
def size {β : Type} : RegularExpression β → ℕ
  | .zero | .epsilon | .char _ => 1
  | .star P => size P + 1
  | .plus P Q | .comp P Q => size P + size Q + 1

/-! # Part R · Reference entries -/

/-! ## A language and its words -/

/-! ### R1. `constructor` · goal list: `A ↔ B` → the two directions -/
example (A B : Prop) (h1 : A → B) (h2 : B → A) : A ↔ B := by
  constructor
  · exact h1
  · exact h2

/-! ### R2. `ext w` · goal `L = K` (languages) → context gains the word `w`, goal is an `↔` -/
example {α : Type} (L K : Language α) (h : ∀ w, w ∈ L ↔ w ∈ K) : L = K := by
  ext w
  exact h w

/-! ### R3. `Language.notMem_zero w` · closes `w ∉ 0`: the language `0` has no words -/
example {α : Type} (w : List α) : w ∉ (0 : Language α) := by
  exact Language.notMem_zero w

/-! ### R4. `refine iff_of_false ?_ ?_` · goal list: `A ↔ B` → `¬A` and `¬B`
Put a proof in place of a `?_` when you have one. -/
example (A B : Prop) (ha : ¬A) (hb : ¬B) : A ↔ B := by
  refine iff_of_false ?_ ?_
  · exact ha
  · exact hb

/-! ### R5. `refine iff_of_true ?_ ?_` · goal list: `A ↔ B` → `A` and `B` -/
example (A B : Prop) (ha : A) (hb : B) : A ↔ B := by
  refine iff_of_true ?_ ?_
  · exact ha
  · exact hb

/-! ## Proof by contradiction, and getting a word out of a negation -/

/-! ### R6. `by_contra hne` · context gains the negated goal; goal → `False` -/
example (A : Prop) (h : ¬A → False) : A := by
  by_contra hne
  exact h hne

/-! ### R7. `rw [not_or] at h` · context: `¬(A ∨ B)` → `¬A ∧ ¬B` -/
example (A B C : Prop) (h : ¬(A ∨ B)) (hC : ¬A ∧ ¬B → C) : C := by
  rw [not_or] at h
  exact hC h

/-! ### R8. `rw [not_forall_not]` · "not every `x` fails `p`" → "some `x` satisfies `p`"
`x ∉ L` is short for `¬(x ∈ L)`, so the lemma applies to it. Add `at h` to rewrite a hypothesis. -/
example {α : Type} (L : Language α) (h : ∃ w, w ∈ L) : ¬∀ w, w ∉ L := by
  rw [not_forall_not]
  exact h

/-! ### R9. `obtain ⟨⟨u, hu⟩, v, hv⟩ := h` · context: `h : (∃ …) ∧ (∃ …)` → its parts -/
example {β : Type} (p q : β → Prop) (C : Prop) (h : (∃ x, p x) ∧ ∃ y, q y)
    (hC : ∀ u v, p u → q v → C) : C := by
  obtain ⟨⟨u, hu⟩, v, hv⟩ := h
  exact hC u v hu hv

/-! ### R10. `rw [e] at h` with `e : ∀ x, p x ↔ q x` · context: `h : p a` → `h : q a`
`rw` finds the `a` by itself. Without `at h` it rewrites the goal. -/
example {β : Type} (p q : β → Prop) (e : ∀ x, p x ↔ q x) (a : β) (C : Prop) (h : p a) (hC : q a → C) :
    C := by
  rw [e] at h
  exact hC h

/-! ### R11. `apply h w` with `h : ∀ w, w ∉ L` · goal `False` → `w ∈ L`
`w ∉ L` means `w ∈ L → False`. You choose the word `w`. -/
example {α : Type} (L : Language α) (w : List α) (hw : w ∈ L) (h : ∀ w, w ∉ L) : False := by
  apply h w
  exact hw

/-! ## Products of languages -/

/-! ### R12. `apply Language.append_mem_mul` · goal → two goals, one per part of the word -/
example {α : Type} (L K : Language α) (u v : List α) (hu : u ∈ L) (hv : v ∈ K) : u ++ v ∈ L * K := by
  apply Language.append_mem_mul
  · exact hu
  · exact hv

/-! ### R13. `rcases h with h | h` · goal list: one goal for each side of `h : A ∨ B` -/
example (A B C : Prop) (h : A ∨ B) (h1 : A → C) (h2 : B → C) : C := by
  rcases h with h | h
  · exact h1 h
  · exact h2 h

/-! ### R14. `zero_mul`, `mul_zero` · goal: a product with the language `0` → `0` -/
example {α : Type} (L : Language α) (F : Language α → Prop) (h : F 0) : F (0 * L) := by
  rw [zero_mul]
  exact h

example {α : Type} (L : Language α) (F : Language α → Prop) (h : F 0) : F (L * 0) := by
  rw [mul_zero]
  exact h

/-! ## Induction on a regular expression -/

/-! ### R15. `induction P with …` · goal list: one goal per constructor, with a hypothesis per part
The entry writes `=> ?_` so that all cases show up as goals; in the exercise you may put the tactics
right after each `=>` instead. -/
example {α : Type} (T : RegularExpression α → Prop) (h0 : T .zero) (h1 : T .epsilon)
    (hc : ∀ a, T (.char a)) (hp : ∀ P Q, T P → T Q → T (.plus P Q))
    (hm : ∀ P Q, T P → T Q → T (.comp P Q)) (hs : ∀ P, T P → T (.star P))
    (P : RegularExpression α) : T P := by
  induction P with
  | zero => ?_ | epsilon => ?_ | char a => ?_
  | plus P Q ihP ihQ => ?_ | comp P Q ihP ihQ => ?_ | star P ih => ?_
  · exact h0
  · exact h1
  · exact hc a
  · exact hp P Q ihP ihQ
  · exact hm P Q ihP ihQ
  · exact hs P ih

/-! ### R16. `Bool.false_ne_true` · closes `¬(b = true)` when `b` computes to `false` -/
example {α : Type} (c : α) : ¬letterFree (.char c) = true := by
  exact Bool.false_ne_true

/-! ### R17. `rfl` · closes what holds by computing: a `Bool` equation, or a word in a one-word language
`1` is the language whose only word is `[]`. -/
example {α : Type} : letterFree (.epsilon : RegularExpression α) = true := by
  rfl

example {α : Type} (c d : α) : [c, d] ∈ ({[c, d]} : Language α) := by
  rfl

example {α : Type} : [] ∈ (1 : Language α) := by
  rfl

/-! ### R18. `change T` · goal → `T`, if the two are equal by unfolding definitions
Here it unfolds `letterFree` and `matches'` by one constructor each. -/
example {α : Type} (P Q : RegularExpression α) (F : Bool → Language α → Prop)
    (h : F (letterFree P && letterFree Q) (P.matches' + Q.matches')) :
    F (letterFree (.plus P Q)) (RegularExpression.plus P Q).matches' := by
  change F (letterFree P && letterFree Q) (P.matches' + Q.matches')
  exact h

/-! ### R19. `Bool.and_eq_true`, `Bool.or_eq_true` · goal: `&&`, `||` on `Bool` → `∧`, `∨` -/
example (b c : Bool) (F : Prop → Prop) (h : F (b = true ∧ c = true)) : F ((b && c) = true) := by
  rw [Bool.and_eq_true]
  exact h

example (b c : Bool) (F : Prop → Prop) (h : F (b = true ∨ c = true)) : F ((b || c) = true) := by
  rw [Bool.or_eq_true]
  exact h

/-! ### R20. `add_eq_zero` · goal: a sum is `0` → both parts are `0` (languages, `ℕ`, …) -/
example {α : Type} (L K : Language α) (F : Prop → Prop) (h : F (L = 0 ∧ K = 0)) : F (L + K = 0) := by
  rw [add_eq_zero]
  exact h

/-! ### R21. `apply and_congr`, `apply or_congr` · goal list: one `↔` for each side -/
example (A B C D : Prop) (h1 : A ↔ C) (h2 : B ↔ D) : A ∧ B ↔ C ∧ D := by
  apply and_congr
  · exact h1
  · exact h2

example (A B C D : Prop) (h1 : A ↔ C) (h2 : B ↔ D) : A ∨ B ↔ C ∨ D := by
  apply or_congr
  · exact h1
  · exact h2

/-! ### R22. `Language.nil_mem_kstar L` · closes `[] ∈ L∗`: a star always contains the empty word -/
example {α : Type} (L : Language α) : [] ∈ KStar.kstar L := by
  exact Language.nil_mem_kstar L

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A fact about every expression, one constructor at a time: R15, then R18 in each case
Each hypothesis `ih…` speaks about a smaller expression; `omega` combines them. -/
example {α : Type} (P : RegularExpression α) : letters P ≤ size P := by
  induction P with
  | zero => ?_ | epsilon => ?_ | char a => ?_
  | plus P Q ihP ihQ => ?_ | comp P Q ihP ihQ => ?_ | star P ih => ?_
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · exact Nat.le_refl 1
  · change letters P + letters Q ≤ size P + size Q + 1
    omega
  · change letters P + letters Q ≤ size P + size Q + 1
    omega
  · change letters P ≤ size P + 1
    omega

/-- The case `P * Q` of W1 on its own, so that you can step through it. -/
example {α : Type} (P Q : RegularExpression α) (ihP : letters P ≤ size P) (ihQ : letters Q ≤ size Q) :
    letters (.comp P Q) ≤ size (.comp P Q) := by
  change letters P + letters Q ≤ size P + size Q + 1
  omega

/-! ### W2. From "this language is `0`" to a statement about words, and back: R2 → R4 with R3 | `rw [h] at hw`, then R3
`L ⊓ K` is the language of the words that are in both `L` and `K`. -/
example {α : Type} (L K : Language α) (h : ∀ w, w ∈ L → w ∉ K) : L ⊓ K = 0 := by
  ext w
  refine iff_of_false ?_ (Language.notMem_zero w)
  intro hw
  exact h w hw.1 hw.2

example {α : Type} (L K : Language α) (h : L ⊓ K = 0) (w : List α) (hL : w ∈ L) : w ∉ K := by
  intro hK
  have hw : w ∈ L ⊓ K := ⟨hL, hK⟩
  rw [h] at hw
  exact Language.notMem_zero w hw

/-! ### W3. A language is not `0` because you can name one of its words -/
example (K : Language ℕ) : ¬({[1, 2]} * K + {[7]} : Language ℕ) = 0 := by
  intro h
  have hw : [7] ∈ ({[1, 2]} * K + {[7]} : Language ℕ) := Or.inr rfl
  rw [h] at hw
  exact Language.notMem_zero [7] hw

end M199Guide
