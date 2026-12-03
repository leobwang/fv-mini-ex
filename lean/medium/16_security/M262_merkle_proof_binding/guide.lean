/- Guide for M262 (Merkle proof binding).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
The entries work on toy objects (a left fold `walk f c ks` over a list of naturals, and lists of
`(Nat × Bool)` pairs), NOT on the exercise's `root` and `Collision`; every tactic behaves the same
way on both.
Part W: worked combinations on the toy objects.
Assumed: Lean basics (E001–E033). Core Lean only.
-/

namespace M262Guide

/-! ## Toy object used by the entries (not the exercise's) -/

/-- Fold the list into the start value `c` with `f`: `walk f c [k₁, k₂] = f (f c k₁) k₂`. -/
def walk (f : Nat → Nat → Nat) : Nat → List Nat → Nat
  | c, [] => c
  | c, k :: ks => walk f (f c k) ks

/-! # Part R · Reference entries -/

/-! ## Splitting into cases and picking a side -/

/-! ### R1. `by_cases h : p` · goal list: one goal with `h : p`, one with `h : ¬p` -/
example (p Q : Prop) (k1 : p → Q) (k2 : ¬p → Q) : Q := by
  by_cases h : p
  exact k1 h
  exact k2 h

/-! ### R2. `left` / `right` · goal: `A ∨ B` → `A` (left) or `B` (right) -/
example (A B : Prop) (hb : B) : A ∨ B := by
  right
  exact hb

/-! ### R3. `exact ⟨u, v, huv, h⟩` · closes `∃ u v, A u v ∧ B u v` in one go
The brackets flatten: one list gives every witness, then the proof of each part of the `∧`. -/
example {γ δ : Type} (g : γ → δ) (u v : γ) (huv : u ≠ v) (h : g u = g v) :
    ∃ u v, u ≠ v ∧ g u = g v := by
  exact ⟨u, v, huv, h⟩

/-! ## Making room for the induction -/

/-! ### R4. `generalize e = d at h₁ h₂` · context: the expression `e` → a fresh variable `d`
in `h₁` and `h₂`. Without `at`, only the goal is changed. -/
example (g : Nat → Nat) (c : Nat) (P Q : Nat → Prop) (G : Prop) (k : ∀ d, P d → Q d → G)
    (h₁ : P (g c)) (h₂ : Q (g c)) : G := by
  generalize g c = d at h₁ h₂
  exact k d h₁ h₂

/-! ### R5. `induction l generalizing m c d` · goal list: `nil` and `cons`; the IH holds for
EVERY `m`, `c` and `d`, and a hypothesis that mentions them (here `h`) becomes a premise of the IH.
With `with | nil => … | cons x l ih => …` you name the IH yourself; here `next` does the naming. -/
example (Q : List Nat → List Nat → Nat → Nat → Prop) (R : Nat → Nat → Prop) (l m : List Nat)
    (c d : Nat) (k0 : ∀ m c d, R c d → Q [] m c d)
    (k1 : ∀ x l, (∀ m c d, R c d → Q l m c d) → ∀ m c d, R c d → Q (x :: l) m c d)
    (h : R c d) : Q l m c d := by
  induction l generalizing m c d
  next => exact k0 m c d h
  next x l ih => exact k1 x l ih m c d h

/-! ## Taking one step apart -/

/-! ### R6. `obtain ⟨r, s⟩ := st` · context: a pair `st` → its two components -/
example (P : Nat × Bool → Prop) (k : ∀ s r, P (s, r)) (st : Nat × Bool) : P st := by
  obtain ⟨s, r⟩ := st
  exact k s r

/-! ### R7. `cases r` · goal list: one goal per constructor.
On `r : Bool`: `false` and `true`. On a list `m`: `nil` and `cons`. -/
example (P : Bool → Prop) (h0 : P false) (h1 : P true) (r : Bool) : P r := by
  cases r
  exact h0
  exact h1

example (P : List Nat → Prop) (h0 : P []) (h1 : ∀ x m, P (x :: m)) (m : List Nat) : P m := by
  cases m
  exact h0
  next x m => exact h1 x m

/-! ### R8. `simp at h` · context: simplify `h`. `List.map` on `[]` and `_ :: _` computes, and
an equation of two `::` lists splits into "heads equal ∧ tails equal". When `h` becomes `False`
(`[] = _ :: _` can never hold), the goal is closed. -/
example (Q : Prop) (st : Nat × Bool) (l : List (Nat × Bool))
    (h : List.map Prod.snd ([] : List (Nat × Bool)) = List.map Prod.snd (st :: l)) : Q := by
  simp at h

example (Q : Prop) (c d : Nat) (r r' : Bool) (l m : List (Nat × Bool))
    (k : r = r' ∧ List.map Prod.snd l = List.map Prod.snd m → Q)
    (h : List.map Prod.snd ((c, r) :: l) = List.map Prod.snd ((d, r') :: m)) : Q := by
  simp at h
  exact k h

/-! ### R9. `obtain ⟨rfl, h⟩ := h` · context: from `h : r = r' ∧ B`, the variable `r'` is
replaced by `r` EVERYWHERE (the `rfl` pattern substitutes), and `h` becomes `B` -/
example (P : Bool → Bool → Prop) (B : Prop) (r r' : Bool) (k : ∀ r, B → P r r)
    (h : r = r' ∧ B) : P r r' := by
  obtain ⟨rfl, h⟩ := h
  exact k r h

/-! ### R10. `exact absurd h hn` · closes ANY goal from `h : p` and `hn : ¬p` -/
example (p Q : Prop) (h : p) (hn : ¬p) : Q := by
  exact absurd h hn

/-! ## Explicit witnesses -/

/-! ### R11. `refine ⟨u, v, ?_, h⟩` · goal: the witnesses and `h` go in now, `?_` stays a goal -/
example (A : Nat → Nat → Prop) (B : Nat → Nat → Prop) (u v : Nat) (h : B u v) (ha : A u v) :
    ∃ u v, A u v ∧ B u v := by
  refine ⟨u, v, ?_, h⟩
  exact ha

/-! ### R12. `simp [hn]` · closes `(c, k) ≠ (d, k')` from `hn : ¬c = d`
`simp` turns the pair equation into `c = d ∧ k = k'`; `hn` turns `c = d` into `False`. -/
example (c d k k' : Nat) (hn : ¬c = d) : (c, k) ≠ (d, k') := by
  simp [hn]

/-! ### R13. `exact ih _ hm _ _ h1 h2` · closes the goal with the IH at NEW values
The `_` are found from the types of `hm`, `h1` and `h2`. -/
example (R S : Nat → Nat → Prop) (G : Prop) (T : List Nat → Prop)
    (ih : ∀ m, T m → ∀ c d, R c d → S c d → G) (m : List Nat) (hm : T m) (c d : Nat)
    (h1 : R (c * 2) (d * 2)) (h2 : S (c * 2) (d * 2)) : G := by
  exact ih _ hm _ _ h1 h2

/-! # Part W · Worked combinations on the toy objects (not the exercise's) -/

/-! ### W1. Two folds over two lists of the same length, from start values `g u`, `g v`
If `f` cancels on the left, equal folds mean equal start values. R4 twice, R5, R7 on the second
list, R8 on the length equation, R13. `exact` sees through `walk` on `[]` and `_ :: _`. -/
example (f : Nat → Nat → Nat) (hinj : ∀ c d k k', f c k = f d k' → c = d) (g : Nat → Nat)
    (u v : Nat) (ks ms : List Nat) (hlen : ks.length = ms.length)
    (h : walk f (g u) ks = walk f (g v) ms) : g u = g v := by
  generalize g u = c at h ⊢
  generalize g v = d at h ⊢
  induction ks generalizing ms c d with
  | nil =>
    cases ms with
    | nil => exact h
    | cons k' ms => simp at hlen
  | cons k ks ih =>
    cases ms with
    | nil => simp at hlen
    | cons k' ms =>
      simp at hlen
      exact hinj _ _ _ _ (ih _ hlen _ _ h)

/-! ### W2. Two steps with the same `Bool`: R6 twice, R8, R9, R7, R2 -/
example (st st' : Nat × Bool) (l m : List (Nat × Bool))
    (h : List.map Prod.snd (st :: l) = List.map Prod.snd (st' :: m)) :
    (st.2 = true ∧ st'.2 = true) ∨ (st.2 = false ∧ st'.2 = false) := by
  obtain ⟨c, r⟩ := st
  obtain ⟨d, r'⟩ := st'
  simp at h
  obtain ⟨rfl, h⟩ := h
  cases r with
  | false =>
    right
    exact ⟨rfl, rfl⟩
  | true =>
    left
    exact ⟨rfl, rfl⟩

/-! ### W3. Two different pairs with the same image: R11, then R12 for the `≠` part -/
example (g : Nat → Nat → Nat) (c d k k' : Nat) (hn : ¬c = d) (h : g c k = g d k') :
    ∃ p q : Nat × Nat, p ≠ q ∧ g p.1 p.2 = g q.1 q.2 := by
  refine ⟨(c, k), (d, k'), ?_, h⟩
  simp [hn]

end M262Guide
