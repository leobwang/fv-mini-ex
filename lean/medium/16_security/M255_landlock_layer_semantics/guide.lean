/- Guide for M255 (Landlock layers only restrict).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
The entries work on toy objects (operations `Op`, check lists `passAll`, badges `Badge` with
`Badge.addZone` and `Badge.near`), NOT on the exercise's `Access`, `allowed`, `Layer`, `Layer.addRule`
and `Layer.allows`; every tactic behaves the same way on both.
Part W: worked combinations on the toy objects and on plain propositions.
Assumed: Lean basics (E001–E033). Core Lean only.
-/

namespace M255Guide

/-! ## Toy objects used by the entries (not the exercise's) -/

/-- Two operations. `deriving DecidableEq` gives `==` and makes `List.contains` usable. -/
inductive Op where
  | get | put
  deriving DecidableEq

/-- `n` passes the check list `fs` when every check says `true` on `n`. -/
def passAll (fs : List (Nat → Bool)) (n : Nat) : Bool := fs.all (fun f => f n)

/-- A badge: the operations it may do, and the zones it opens. -/
structure Badge where
  ops : List Op
  zones : List Nat

/-- The same badge with one more zone in front. -/
def Badge.addZone (b : Badge) (z : Nat) : Badge := { b with zones := z :: b.zones }

/-- Does the badge open zone `n`? -/
def Badge.near (b : Badge) (n : Nat) : Bool := b.zones.any (fun z => z == n)

/-! # Part R · Reference entries -/

/-! ## Bool facts → logic -/

/-! ### R1. `simp only [d] at h` · context: the defined name `d` inside `h` → its body
Without `at h` it works on the goal; `at h ⊢` does both. -/
example (fs : List (Nat → Bool)) (n : Nat) (h : passAll fs n = true) (Q : Prop)
    (k : (fs.all fun f => f n) = true → Q) : Q := by
  simp only [passAll] at h
  exact k h

/-! ### R2. `List.all_cons`, `Bool.and_eq_true` · context: `all` over `x :: l` → `f x` and the rest
`List.all_cons : (x :: l).all f = (f x && l.all f)`;
`Bool.and_eq_true : ((a && b) = true) = (a = true ∧ b = true)`. -/
example {α : Type} (f : α → Bool) (x : α) (l : List α) (h : (x :: l).all f = true) (Q : Prop)
    (k : f x = true ∧ l.all f = true → Q) : Q := by
  simp only [List.all_cons] at h
  simp only [Bool.and_eq_true] at h
  exact k h

/-! ### R3. `exact h.2` · closes the goal with the right half of `h : A ∧ B`
`h.1` is the left half. `exact` unfolds definitions when it compares: the goal `passAll fs n = true`
IS `(fs.all fun f => f n) = true`. -/
example (fs : List (Nat → Bool)) (n : Nat) (A : Prop) (h : A ∧ (fs.all fun f => f n) = true) :
    passAll fs n = true := by
  exact h.2

/-! ### R4. `List.Perm.all_eq` · `l₁.Perm l₂ → l₁.all f = l₂.all f` · closes the goal
`l₁.Perm l₂`: `l₂` is a reordering of `l₁`. With `h : l₁.Perm l₂`, write `h.all_eq`. -/
example {α : Type} (f : α → Bool) (l₁ l₂ : List α) (h : l₁.Perm l₂) : l₁.all f = l₂.all f := by
  exact h.all_eq

/-! ### R5. `List.all_eq_true` · `l.all f = true ↔ ∀ x, x ∈ l → f x = true` · goal and context
`at h ⊢` rewrites the hypothesis and the goal in one call. -/
example {α : Type} (f g : α → Bool) (l : List α) (h : l.all f = true)
    (k : (∀ x, x ∈ l → f x = true) → ∀ x, x ∈ l → g x = true) : l.all g = true := by
  simp only [List.all_eq_true] at h ⊢
  exact k h

/-! ### R6. `Bool.or_eq_true`, `List.any_eq_true` · context: `||` → `∨`, `any` → `∃`
`Bool.or_eq_true : ((a || b) = true) = (a = true ∨ b = true)`;
`List.any_eq_true : l.any f = true ↔ ∃ x, x ∈ l ∧ f x = true`. -/
example {α : Type} (b : Bool) (f : α → Bool) (l : List α) (h : (b || l.any f) = true) (Q : Prop)
    (k : b = true ∨ (∃ x, x ∈ l ∧ f x = true) → Q) : Q := by
  simp only [Bool.or_eq_true] at h
  simp only [List.any_eq_true] at h
  exact k h

/-! ## Logic -/

/-! ### R7. `intro x hx` · goal `∀ x, x ∈ l → A x` → context gains `x` and `hx : x ∈ l` -/
example {α : Type} (l : List α) (A : α → Prop) (h : ∀ x, x ∈ l → A x) : ∀ x, x ∈ l → A x := by
  intro x hx
  exact h x hx

/-! ### R8. `rcases h with h₁ | ⟨y, hy, hb⟩` · context and goal list: split an `∨`, open an `∃ … ∧ …`
One goal per side of the `∨`. `rcases h x hx with …` first feeds `h` its arguments. -/
example {α β : Type} (A : α → Prop) (m : α → List β) (B : β → Prop) (x : α) (G : Prop)
    (h : A x ∨ ∃ y, y ∈ m x ∧ B y) (k1 : A x → G) (k2 : ∀ y, y ∈ m x → B y → G) : G := by
  rcases h with h₁ | ⟨y, hy, hb⟩
  exact k1 h₁
  exact k2 y hy hb

/-! ### R9. `exact Or.inr ⟨y, hy, hb⟩` · closes an `∨` goal with its right side
`Or.inl` picks the left side. `⟨y, hy, hb⟩` builds `∃ z, z ∈ m ∧ B z` (and `⟨ha, hb⟩` builds `A ∧ B`). -/
example {β : Type} (A : Prop) (m : List β) (B : β → Prop) (y : β) (hy : y ∈ m) (hb : B y) :
    A ∨ ∃ z, z ∈ m ∧ B z := by
  exact Or.inr ⟨y, hy, hb⟩

/-! ## Prefixes and membership -/

/-! ### R10. `List.isPrefixOf_iff_prefix` · context: the Bool test `isPrefixOf` → the relation `<+:`
`l₁ <+: l₂` means `l₂ = l₁ ++ t` for some `t`. Needs a lawful `==` on the elements (`Nat`, `String`,
any `deriving DecidableEq` type). -/
example (l₁ l₂ : List Nat) (h : l₁.isPrefixOf l₂ = true) (Q : Prop) (k : l₁ <+: l₂ → Q) : Q := by
  simp only [List.isPrefixOf_iff_prefix] at h
  exact k h

/-! ### R11. `h.trans (List.prefix_append l₂ l₃)` · closes `l₁ <+: l₂ ++ l₃` from `h : l₁ <+: l₂`
`List.prefix_append l₂ l₃ : l₂ <+: l₂ ++ l₃` (both lists explicit); `List.IsPrefix.trans` chains two
prefixes. -/
example (l₁ l₂ l₃ : List Nat) (h : l₁ <+: l₂) : l₁ <+: l₂ ++ l₃ := by
  exact h.trans (List.prefix_append l₂ l₃)

/-! ## Computing on a cons without unfolding everything; membership -/

/-! ### R12. `have hc : ∀ …, d (x :: l) … = (… && d l …) := fun _ _ => rfl`, then `simp only [hc]`
The equation holds by computation, so `rfl` proves it. `simp only [hc]` then computes `d` on a cons
only, and `d l` stays folded; `simp only [d]` would unfold every `d`. -/
example (n : Nat) (g : Nat → Bool) (gs : List (Nat → Bool)) (P : Bool → Prop)
    (k : P (g n && passAll gs n)) : P (passAll (g :: gs) n) := by
  have hc : ∀ (f : Nat → Bool) (fs : List (Nat → Bool)),
      passAll (f :: fs) n = (f n && passAll fs n) := fun _ _ => rfl
  simp only [hc]
  exact k

/-! ### R13. `List.contains_iff_mem` · context: `l.contains x = true` → `x ∈ l` -/
example (ops : List Op) (o : Op) (h : ops.contains o = true) (Q : Prop) (k : o ∈ ops → Q) : Q := by
  simp only [List.contains_iff_mem] at h
  exact k h

/-! ### R14. `simp only [f]` on a structure update, then `List.any_cons` · goal: fields read off, `any` split
`{ b with zones := … }` is `b` with one field replaced; `simp` reads its fields off directly.
`List.any_cons : (x :: l).any f = (f x || l.any f)`. -/
example (b : Badge) (z n : Nat) (P : Bool → Prop) (k : P ((z == n) || b.zones.any (fun z => z == n))) :
    P ((b.addZone z).near n) := by
  simp only [Badge.addZone]
  simp only [Badge.near]
  simp only [List.any_cons]
  exact k

/-! ### R15. `constructor` on `A ↔ B` · goal list: `A → B` (`case mp`) and `B → A` (`case mpr`) -/
example (A B : Prop) (f : A → B) (g : B → A) : A ↔ B := by
  constructor
  exact f
  exact g

/-! ### R16. `rintro ⟨ha | hb, hs⟩` · `intro` plus `rcases` in one pattern · goal list, context
Here the hypothesis is `(A ∨ B) ∧ S`: one goal per side of the `∨`, each with `hs : S`. When the
hypothesis itself is an `∨`, wrap the pattern in parentheses: `rintro (⟨ha, hs⟩ | hb)`. -/
example (A B S G : Prop) (k : A → S → G) (k2 : B → S → G) : (A ∨ B) ∧ S → G := by
  rintro ⟨ha | hb, hs⟩
  exact k ha hs
  exact k2 hb hs

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. The first check of a list: R1 → R2, then the LEFT half `h.1` -/
example (f : Nat → Bool) (fs : List (Nat → Bool)) (n : Nat) (h : passAll (f :: fs) n = true) :
    f n = true := by
  simp only [passAll, List.all_cons, Bool.and_eq_true] at h
  exact h.1

/-! ### W2. A `∀ … ∨ ∃ …` fact, with one part weakened: R7, R8, R9 -/
example {α β : Type} (l : List α) (A : α → Prop) (m : α → List β) (B C : β → Prop)
    (h : ∀ x, x ∈ l → A x ∨ ∃ y, y ∈ m x ∧ B y) (hBC : ∀ y, B y → C y) :
    ∀ x, x ∈ l → A x ∨ ∃ y, y ∈ m x ∧ C y := by
  intro x hx
  rcases h x hx with h₁ | ⟨y, hy, hb⟩
  · exact Or.inl h₁
  · exact Or.inr ⟨y, hy, hBC y hb⟩

/-! ### W3. Distributing `∧` over `∨`: R15, R16 (both pattern shapes), R9 -/
example (A B S : Prop) : (A ∨ B) ∧ S ↔ A ∧ S ∨ B ∧ S := by
  constructor
  · rintro ⟨ha | hb, hs⟩
    · exact Or.inl ⟨ha, hs⟩
    · exact Or.inr ⟨hb, hs⟩
  · rintro (⟨ha, hs⟩ | ⟨hb, hs⟩)
    · exact ⟨Or.inl ha, hs⟩
    · exact ⟨Or.inr hb, hs⟩

end M255Guide
