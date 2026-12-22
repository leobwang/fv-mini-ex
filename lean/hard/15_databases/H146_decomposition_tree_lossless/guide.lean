/- Guide for H146 (BCNF-style decomposition trees are lossless).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`G` is any goal and `P` is "the rest of your goal". A hypothesis `k` in an entry is only there to finish
the example; it shows what the step produced.
Part W: worked combinations on objects that are NOT the exercise's (upper bounds, a rod that is cut
into pieces).
Assumed: Lean basics.
-/
import Mathlib

namespace H146Guide

/-- `c` is an upper bound for `f` on the finite set `S`. -/
def Below {α : Type} (S : Finset α) (f : α → ℤ) (c : ℤ) : Prop :=
  ∀ x ∈ S, f x ≤ c

/-- The integers that lie at or above some member of `S`. -/
def above (S : Set ℤ) : Set ℤ :=
  {n | ∃ a ∈ S, a ≤ n}

/-- A plan for cutting a rod. `cut k l r`: cut off a piece of length `k`, then follow `l` on that piece
and `r` on the rest. -/
inductive Cut : Type
  | stop
  | cut (k : ℕ) (l r : Cut)

/-- The lengths of the pieces when the plan is used on a rod of length `n`. -/
def pieces : Cut → ℕ → List ℕ
  | .stop, n => [n]
  | .cut k l r, n => pieces l k ++ pieces r (n - k)

/-- Every cut fits in the piece it is made in. -/
def Fits : Cut → ℕ → Prop
  | .stop, _ => True
  | .cut k l r, n => k ≤ n ∧ Fits l k ∧ Fits r (n - k)

/-! # Part R · Reference entries -/

/-! ## Set-builder membership and bounded `∀` -/

/-! ### R1. `rintro n ⟨a, ha, h⟩` · goal `S ⊆ T` → context gains a member of `S`, taken apart
`above S ⊆ T` is, by definition, `∀ n, n ∈ above S → n ∈ T`, and `n ∈ above S` is `∃ a ∈ S, a ≤ n`. -/
example (S T : Set ℤ) (k : ∀ n, ∀ a ∈ S, a ≤ n → n ∈ T) : above S ⊆ T := by
  rintro n ⟨a, ha, h⟩
  exact k n a ha h

/-! ### R2. `refine ⟨a, ha, ?_⟩` · goal: set-builder membership → the property of your witness `a` -/
example (S : Set ℤ) (n a : ℤ) (ha : a ∈ S) (k : a ≤ n) : n ∈ above S := by
  refine ⟨a, ha, ?_⟩
  exact k

/-! ### R3. `intro x hx` on a defined predicate · context gains `x`, `hx`; goal: the body, at `x` -/
example {α : Type} (S : Finset α) (f : α → ℤ) (c : ℤ) (k : ∀ x, x ∈ S → f x ≤ c) :
    Below S f c := by
  intro x hx
  exact k x hx

/-! ### R4. `have e := h x (hST hx)` · context gains the fact that `h` states for `x`
`hST : S ⊆ T` is a function from proofs of `x ∈ S` to proofs of `x ∈ T`; the element is implicit there,
and explicit in `h`. -/
example {α : Type} (S T : Finset α) (f : α → ℤ) (c : ℤ) (x : α) (G : Prop) (k : f x ≤ c → G)
    (h : Below T f c) (hST : S ⊆ T) (hx : x ∈ S) : G := by
  have e := h x (hST hx)
  exact k e

/-! ## Equality of sets, and `∩` -/

/-! ### R5. `ext x` (lemma `Set.ext`) · goal: `S = T` → an "iff" about one element `x` -/
example {α : Type} (S T : Set α) (k : ∀ x, x ∈ S ↔ x ∈ T) : S = T := by
  ext x
  exact k x

/-! ### R6. `constructor` on `↔` · goal → two goals, one per direction -/
example (A B : Prop) (k₁ : A → B) (k₂ : B → A) : A ↔ B := by
  constructor
  exacts [k₁, k₂]

/-! ### R7. `rintro ⟨⟨a, ha, h₁⟩, b, hb, h₂⟩` · context gains the parts of a membership in `∩`
`n ∈ above S ∩ above T` is, by definition, `n ∈ above S ∧ n ∈ above T`. -/
example (S T : Set ℤ) (n : ℤ) (G : Prop) (k : ∀ a ∈ S, a ≤ n → ∀ b ∈ T, b ≤ n → G) :
    n ∈ above S ∩ above T → G := by
  rintro ⟨⟨a, ha, h₁⟩, b, hb, h₂⟩
  exact k a ha h₁ b hb h₂

/-! ## Finite sets: `∪` and `\` -/

/-! ### R8. `Finset.mem_union_left T hx`, `Finset.mem_union_right S hy` · context gains `_ ∈ S ∪ T`
The explicit argument is the OTHER set, the one you know nothing about. -/
example {α : Type} [DecidableEq α] (S T : Finset α) (x y : α) (G : Prop)
    (k : x ∈ S ∪ T → y ∈ S ∪ T → G) (hx : x ∈ S) (hy : y ∈ T) : G := by
  have hx' := Finset.mem_union_left T hx
  have hy' := Finset.mem_union_right S hy
  exact k hx' hy'

/-! ### R9. `refine Finset.mem_sdiff.mpr ⟨hx, ?_⟩` · goal: `x ∈ S \ T` → `x ∉ T`
Then `intro h`: `x ∉ T` means `x ∈ T → False`. -/
example {α : Type} [DecidableEq α] (S T : Finset α) (x : α) (hx : x ∈ S) (k : x ∈ T → False) :
    x ∈ S \ T := by
  refine Finset.mem_sdiff.mpr ⟨hx, ?_⟩
  intro h
  exact k h

/-! ### R10. `have hx' := Finset.mem_sdiff.mp hx` · context: `x ∈ S \ T` → `x ∈ S ∧ x ∉ T` -/
example {α : Type} [DecidableEq α] (S T : Finset α) (x : α) (G : Prop) (k : x ∈ S ∧ x ∉ T → G)
    (hx : x ∈ S \ T) : G := by
  have hx' := Finset.mem_sdiff.mp hx
  exact k hx'

/-! ### R11. `have e := e₁.symm.trans e₂` · context gains `b = c`, from `a = b` and `a = c`
`e₁.symm : b = a` turns an equation around; `.trans` glues two equations at their common value. -/
example {β : Type} (a b c : β) (G : Prop) (k : b = c → G) (e₁ : a = b) (e₂ : a = c) : G := by
  have e := e₁.symm.trans e₂
  exact k e

/-! ### R12. `by_cases h : x ∈ T` · goal → two goals, one with `h : x ∈ T`, one with `h : x ∉ T` -/
example {α : Type} (T : Finset α) (x : α) (G : Prop) (k₁ : x ∈ T → G) (k₂ : x ∉ T → G) : G := by
  by_cases h : x ∈ T
  exacts [k₁ h, k₂ h]

/-! ### R13. `Finset.sdiff_subset` · closes `S \ T ⊆ S` -/
example {α : Type} [DecidableEq α] (S T : Finset α) : S \ T ⊆ S := by
  exact Finset.sdiff_subset

/-! ## Intersections over a list -/

/-! ### R14. `Set.mem_inter_iff`, `Set.mem_iInter₂`, `List.mem_append` · goal: membership → logic
`⋂ a ∈ l, f a` is the set of the `x` that are in `f a` for every `a` in the list `l`. In a proof, give all
three names to one `simp only [...]`: it also rewrites under the `∀`, where `rw` cannot. -/
example {α : Type} (S T : Set α) (x : α) (P : Prop → Prop) (k : P (x ∈ S ∧ x ∈ T)) :
    P (x ∈ S ∩ T) := by
  simp only [Set.mem_inter_iff]
  exact k

example {α ι : Type} (l : List ι) (f : ι → Set α) (x : α) (P : Prop → Prop)
    (k : P (∀ a ∈ l, x ∈ f a)) : P (x ∈ ⋂ a ∈ l, f a) := by
  simp only [Set.mem_iInter₂]
  exact k

example {ι : Type} (l₁ l₂ : List ι) (a : ι) (P : Prop → Prop) (k : P (a ∈ l₁ ∨ a ∈ l₂)) :
    P (a ∈ l₁ ++ l₂) := by
  simp only [List.mem_append]
  exact k

/-! ### R15. `have e := h a (Or.inl ha)` · context gains the fact that `h` states for `a`
`Or.inl` proves `A ∨ B` from a proof of `A`; `Or.inr` proves it from a proof of `B`. -/
example {ι : Type} (l₁ l₂ : List ι) (Q : ι → Prop) (a : ι) (G : Prop) (k : Q a → G)
    (h : ∀ a, a ∈ l₁ ∨ a ∈ l₂ → Q a) (ha : a ∈ l₁) : G := by
  have e := h a (Or.inl ha)
  exact k e

/-! ### R16. `rintro a (ha | ha)` · context gains `a`; goal → two goals, one per side of the `∨` -/
example {ι : Type} (l₁ l₂ : List ι) (Q : ι → Prop) (k₁ : ∀ a ∈ l₁, Q a) (k₂ : ∀ a ∈ l₂, Q a) :
    ∀ a, a ∈ l₁ ∨ a ∈ l₂ → Q a := by
  rintro a (ha | ha)
  exacts [k₁ a ha, k₂ a ha]

/-! ## Equality of functions -/

/-! ### R17. `funext x` · goal: `f = g` → `f x = g x` -/
example {α β : Type} (f g : α → β) (k : ∀ x, f x = g x) : f = g := by
  funext x
  exact k x

/-! ### R18. `Finset.mem_univ x` · closes `x ∈ Finset.univ`, the set of all elements of a finite type -/
example {α : Type} [Fintype α] (x : α) : x ∈ Finset.univ := by
  exact Finset.mem_univ x

/-! ## Recursion over a tree with a second argument that changes -/

/-! ### R19. `induction c generalizing n with` · goal → one goal per constructor; each `ih` is about ALL `n`
Without `generalizing n`, `ihl` would be only `Q l n`, for the `n` of the whole tree. Normally you write
each proof after its `=>`; `?_` postpones it, so that the infoview shows the goals together. -/
example (Q : Cut → ℕ → Prop) (k₁ : ∀ n, Q .stop n)
    (k₂ : ∀ k l r, (∀ n, Q l n) → (∀ n, Q r n) → ∀ n, Q (.cut k l r) n) (c : Cut) (n : ℕ) :
    Q c n := by
  induction c generalizing n with
  | stop => ?_
  | cut k l r ihl ihr => ?_
  · exact k₁ n
  · exact k₂ k l r ihl ihr n

/-! ### R20. `simp [pieces]` · closes an intersection over a list that computes to one element -/
example {α : Type} (f : ℕ → Set α) (n : ℕ) : (⋂ a ∈ pieces .stop n, f a) = f n := by
  simp [pieces]

/-! ### R21. `obtain ⟨hk, hl, hr⟩ := h` · context: a recursive predicate at a constructor → its parts
`Fits (.cut k l r) n` computes to an `∧` of three facts, and `obtain` looks through the name. -/
example (k n : ℕ) (l r : Cut) (G : Prop) (g : k ≤ n → Fits l k → Fits r (n - k) → G)
    (h : Fits (.cut k l r) n) : G := by
  obtain ⟨hk, hl, hr⟩ := h
  exact g hk hl hr

/-! ### R22. `rw [pieces]` · goal: a recursive function at a constructor → the matching right side -/
example (k n : ℕ) (l r : Cut) (P : List ℕ → Prop) (h : P (pieces l k ++ pieces r (n - k))) :
    P (pieces (.cut k l r) n) := by
  rw [pieces]
  exact h

/-! ### R23. `rw [ih _ h]` · goal rewritten with an equation that has a premise, `h` proves the premise
`_` is found from the type of `h`. -/
example (c : Cut) (k : ℕ) (F E : ℕ → ℕ) (P : ℕ → Prop) (ih : ∀ n, Fits c n → F n = E n)
    (h : Fits c k) (g : P (E k)) : P (F k) := by
  rw [ih _ h]
  exact g

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. Bounds on `T` and on the rest of `S` give a bound on `S`: R3, R12, R4, R9 -/
example {α : Type} [DecidableEq α] (S T : Finset α) (f : α → ℤ) (c d : ℤ) (hcd : c ≤ d)
    (hT : Below T f c) (hr : Below (S \ T) f d) : Below S f d := by
  intro x hx
  by_cases h : x ∈ T
  · exact le_trans (hT x h) hcd
  · exact hr x (Finset.mem_sdiff.mpr ⟨hx, h⟩)

/-! ### W2. A longer list gives a smaller intersection: R14 with `List.mem_cons`, R15
`List.mem_cons : a ∈ b :: l ↔ a = b ∨ a ∈ l`. -/
example {α ι : Type} (l : List ι) (b : ι) (f : ι → Set α) :
    (⋂ a ∈ b :: l, f a) ⊆ ⋂ a ∈ l, f a := by
  intro x
  simp only [Set.mem_iInter₂, List.mem_cons]
  intro h a ha
  exact h a (Or.inr ha)

/-! ### W3. Cutting a rod always leaves at least one piece: R19, R20, R22
The left part has length `k`, not `n`, so the proof uses `ihl` at `k`. -/
example (c : Cut) (n : ℕ) : pieces c n ≠ [] := by
  induction c generalizing n with
  | stop => simp [pieces]
  | cut k l r ihl ihr => ?_
  rw [pieces]
  have h := ihl k
  simp [h]

end H146Guide
