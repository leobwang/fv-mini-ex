/- Guide for H148 (Strict two-phase locking: serializable and cascadeless).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal". A hypothesis `g` or `k` in an entry is only there to finish the
example; it shows what the state became.
Part W: worked combinations on objects that are NOT the exercise's (lamps, bookings, messages).
Assumed: Lean basics (E001–E033).
-/
import Mathlib

namespace H148Guide

/-- `f p` is what happens to a lamp at time `p`: 1 = switched on, 0 = switched off. `Lit f i`: it was
switched on at some time `p ≤ i`, and not switched off since. A name whose body is `∃ p ≤ i, _ ∧ _`. -/
def Lit (f : ℕ → ℕ) (i : ℕ) : Prop := ∃ p ≤ i, f p = 1 ∧ ∀ c, p ≤ c → c ≤ i → f c ≠ 0

/-- Rules for a meeting room; `busy i a` says that person `a` uses it at hour `i`. A structure whose
fields are rules. -/
structure Booking (busy : ℕ → ℕ → Prop) : Prop where
  opened : ∀ (i a : ℕ), busy i a → 8 ≤ i
  single : ∀ (i a b : ℕ), busy i a → b ≠ a → ¬ busy i b

/-- A type with two constructors. -/
inductive Msg
  | ping (n : ℕ)
  | text (w : String)

/-- Some visitor of `x` comes before some visitor of `y`: a name whose body is a longer `∃`. -/
def Before (r : ℕ → ℕ) (x y : ℕ) : Prop := ∃ i j : ℕ, i < j ∧ (0 < i ∧ 0 < j) ∧ r i = x ∧ r j = y

/-! # Part R · Reference entries -/

/-! ## Taking facts apart and comparing positions -/

/-! ### R1. `obtain ⟨p, hpi, hp, hnc⟩ := h` · context: `h` → the witness and its facts
`h` is stated with a defined name; `obtain` looks through it, so no `unfold` is needed. -/
example (f : ℕ → ℕ) (i : ℕ) (G : Prop)
    (g : ∀ p, p ≤ i → f p = 1 → (∀ c, p ≤ c → c ≤ i → f c ≠ 0) → G) (h : Lit f i) : G := by
  obtain ⟨p, hpi, hp, hnc⟩ := h
  exact g p hpi hp hnc

/-! ### R2. `rcases lt_trichotomy p q with h | h | h` · one goal → three goals, for `<`, `=`, `>` -/
example (p q : ℕ) (G : Prop) (g₁ : p < q → G) (g₂ : p = q → G) (g₃ : q < p → G) : G := by
  rcases lt_trichotomy p q with h | h | h
  · exact g₁ h
  · exact g₂ h
  · exact g₃ h

/-! ### R3. `by_contra hno` · context gains the negated goal; goal → `False` -/
example (A : Prop) (g : ¬ A → False) : A := by
  by_contra hno
  exact g hno

/-! ### R4. `push Not at hno` · context: `¬∃ c, _` → `∀ c, _`, with the `¬` at the end -/
example (P : ℕ → Prop) (i j : ℕ) (G : Prop) (g : (∀ c, i < c → c ≤ j → ¬ P c) → G)
    (hno : ¬ ∃ c, i < c ∧ c ≤ j ∧ P c) : G := by
  push Not at hno
  exact g hno

/-! ### R5. `apply h.single i a b ha hne` · goal: `False` → the statement the rule forbids
The rule ends in `¬ busy i b`, which means `busy i b → False`. -/
example (busy : ℕ → ℕ → Prop) (h : Booking busy) (i a b : ℕ) (ha : busy i a) (hne : b ≠ a)
    (g : busy i b) : False := by
  apply h.single i a b ha hne
  exact g

/-! ### R6. `refine ⟨p, by omega, hp, ?_⟩` · goal: a defined name with body `∃ p ≤ i, _ ∧ _` → its
last part. Each `?_` becomes a goal; the other parts are given on the spot. -/
example (f : ℕ → ℕ) (p i : ℕ) (hpi : p < i) (hp : f p = 1)
    (g : ∀ c, p ≤ c → c ≤ i → f c ≠ 0) : Lit f i := by
  refine ⟨p, by omega, hp, ?_⟩
  exact g

/-! ### R7. `rcases le_or_gt c i with h | h` · one goal → two goals, for `c ≤ i` and `i < c` -/
example (c i : ℕ) (G : Prop) (g₁ : c ≤ i → G) (g₂ : i < c → G) : G := by
  rcases le_or_gt c i with h | h
  · exact g₁ h
  · exact g₂ h

/-! ### R8. `omega` · closes a linear goal over `ℕ` or `ℤ` from the facts in the context -/
example (c q j : ℕ) (h₁ : c < q) (h₂ : q ≤ j) : c ≤ j := by
  omega

/-! It also closes ANY goal when the facts in the context contradict each other. -/
example {α : Type} (x y : α) (m n k : ℕ) (h₁ : m = n + k) (h₂ : m < n) : x = y := by
  omega

/-! ## Two events at the same position -/

/-! ### R9. `subst h` · context: `h : p = q` is used up; `q` is replaced by `p` everywhere -/
example (P Q : ℕ → Prop) (p q : ℕ) (k : P p → Q p → False) (hp : P p) (hq : Q q) (h : p = q) :
    False := by
  subst h
  exact k hp hq

/-! ### R10. `rw [hp] at hq`, then `simp at hq` · context: two values of `l[p]?` → what follows
Same constructor: its arguments are equal. -/
example (l : List Msg) (p m n : ℕ) (G : Prop) (g : m = n → G) (hp : l[p]? = some (.ping m))
    (hq : l[p]? = some (.ping n)) : G := by
  rw [hp] at hq
  simp at hq
  exact g hq

/-! Different constructors: impossible, so `simp at hq` closes the goal. -/
example (l : List Msg) (p m : ℕ) (w : String) (G : Prop) (hp : l[p]? = some (.ping m))
    (hq : l[p]? = some (.text w)) : G := by
  rw [hp] at hq
  simp at hq

/-! ### R11. `exact absurd h hn` · closes any goal from `h : A` and `hn : ¬A` (or `x = y`, `x ≠ y`) -/
example {α : Type} (x y : α) (G : Prop) (h : x = y) (hn : x ≠ y) : G := by
  exact absurd h hn

/-! ### R12. `exfalso` · goal: anything → `False`; use it when the context is contradictory -/
example (G : Prop) (g : False) : G := by
  exfalso
  exact g

/-! ## Using a rule, and sharpening `≤` to `<` -/

/-! ### R13. `have e := h.opened i a ha` · context gains what the rule says for these arguments -/
example (busy : ℕ → ℕ → Prop) (h : Booking busy) (i a : ℕ) (ha : busy i a) (G : Prop)
    (g : 8 ≤ i → G) : G := by
  have e := h.opened i a ha
  exact g e

/-! ### R14. `refine lt_of_le_of_ne h ?_` · goal: `c < j` → `c ≠ j` -/
example (c j : ℕ) (h : c ≤ j) (g : c ≠ j) : c < j := by
  refine lt_of_le_of_ne h ?_
  exact g

/-! ### R15. `rintro rfl` · goal: `c ≠ j` → `False`; `j` is replaced by `c` everywhere
`c ≠ j` means `c = j → False`. `rfl` in a pattern uses the equation up, as `subst` does. -/
example (P : ℕ → Prop) (c j : ℕ) (k : P c → False) (hj : P j) : c ≠ j := by
  rintro rfl
  exact k hj

/-! ## Defining a number by cases -/

/-! ### R16. `classical`, then `refine ⟨fun x => if h : _ then _ else _, ?_⟩` · goal: `∃ r, _` → the
claim about this `r`. `if h : A then u else v` gives the name `h` to the proof of `A` inside `u`.
`Nat.find h` is the least number with the property that `h : ∃ n, _` promises. -/
example {α : Type} (Q : α → ℕ → Prop) (P : (α → ℕ) → Prop) (g : ∀ r, P r) : ∃ r : α → ℕ, P r := by
  classical
  refine ⟨fun x => if h : ∃ n, Q x n then Nat.find h else 0, ?_⟩
  exact g _

/-! ### R17. `intro x y hxy`, then `dsimp only at hxy` · `intro` looks through a defined name
(`Function.Injective r` is `∀ x y, r x = r y → x = y`); `dsimp only` computes `(fun x => _) x`. -/
example (g : ∀ x y : ℕ, x + 3 = y + 3 → x = y) : Function.Injective (fun x : ℕ => x + 3) := by
  intro x y hxy
  dsimp only at hxy
  exact g x y hxy

/-! ### R18. `split_ifs with h` · one goal → one goal per branch of the `if`, with its condition
For an `if` in a hypothesis, write `split_ifs at hxy with h₁ h₂ …`. -/
example (A : Prop) [Decidable A] (P : ℕ → Prop) (m n : ℕ) (g₁ : A → P m) (g₂ : ¬ A → P n) :
    P (if A then m else n) := by
  split_ifs with h
  · exact g₁ h
  · exact g₂ h

/-! ### R19. `have h₁ := Nat.find_spec h` · context gains: `Nat.find h` has the property -/
example (Q : ℕ → Prop) [DecidablePred Q] (h : ∃ n, Q n) (G : Prop) (g : Q (Nat.find h) → G) : G := by
  have h₁ := Nat.find_spec h
  exact g h₁

/-! ### R20. `obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp h` · context gains `n < l.length`
The lemma: `l[n]? = some a ↔ ∃ (h : n < l.length), l[n] = a`. `-` throws the second part away. -/
example {α : Type} (l : List α) (n : ℕ) (a : α) (G : Prop) (g : n < l.length → G)
    (h : l[n]? = some a) : G := by
  obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp h
  exact g hlt

/-! ### R21. `apply (Fintype.equivFin α).injective`, then `apply Fin.ext` · goal: `x = y` → an equation
between numbers. `Fintype.equivFin α` numbers the elements of a finite type `α` from 0. -/
example {α : Type} [Fintype α] (x y : α)
    (g : (Fintype.equivFin α x : ℕ) = (Fintype.equivFin α y : ℕ)) : x = y := by
  apply (Fintype.equivFin α).injective
  apply Fin.ext
  exact g

/-! ### R22. `rw [dif_pos ha]` · goal: `if h : A then u h else v` → `u ha`, when `ha : A` -/
example (A : Prop) [Decidable A] (u : A → ℕ) (v : ℕ) (P : ℕ → Prop) (ha : A) (g : P (u ha)) :
    P (if h : A then u h else v) := by
  rw [dif_pos ha]
  exact g

/-! ### R23. `exact Nat.find_min' h hn` · closes `Nat.find h ≤ n` when `n` has the property -/
example (Q : ℕ → Prop) [DecidablePred Q] (h : ∃ n, Q n) (n : ℕ) (hn : Q n) : Nat.find h ≤ n := by
  exact Nat.find_min' h hn

/-! ## Opening a long statement in one step -/

/-! ### R24. `rintro x y ⟨i, j, hij, ⟨hi, -⟩, rfl, rfl⟩` · goal: a `∀` whose premise is a defined name
→ its conclusion; the context gains the parts. `-` throws a part away; `rfl` uses an equation up. -/
example (r : ℕ → ℕ) (P : ℕ → ℕ → Prop) (g : ∀ i j, i < j → 0 < i → P (r i) (r j)) :
    ∀ x y, Before r x y → P x y := by
  rintro x y ⟨i, j, hij, ⟨hi, -⟩, rfl, rfl⟩
  exact g i j hij hi

/-! ### R25. `apply hr x j hj` · goal: the conclusion of `hr` → the premise not given yet -/
example {α : Type} (Q : α → ℕ → Prop) (r : α → ℕ) (m : ℕ)
    (hr : ∀ x j, j < m → (∀ c, Q x c → j < c) → j < r x) (x : α) (j : ℕ) (hj : j < m)
    (g : ∀ c, Q x c → j < c) : j < r x := by
  apply hr x j hj
  exact g

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A search between two points: R3 → R4 → R1 → R7
The value 7 does not occur up to `i`, and it does occur up to `j`. So it occurs between them. -/
example (f : ℕ → ℕ) (i j : ℕ) (h₁ : ∀ c, c ≤ i → f c ≠ 7) (h₂ : ∃ c ≤ j, f c = 7) :
    ∃ c, i < c ∧ c ≤ j ∧ f c = 7 := by
  by_contra hno
  push Not at hno
  obtain ⟨c, hcj, hc⟩ := h₂
  rcases le_or_gt c i with hci | hci
  · exact h₁ c hci hc
  · exact hno c hci hcj hc

/-! ### W2. The least number with a property, or 100 if there is none: R16 → R18 → R19, R8 -/
example (Q : ℕ → Prop) (h50 : ∀ n, Q n → n < 50) :
    ∃ m : ℕ, (m < 50 → Q m) ∧ (50 ≤ m → ∀ n, ¬ Q n) := by
  classical
  refine ⟨if h : ∃ n, Q n then Nat.find h else 100, ?_⟩
  split_ifs with h
  · have h₁ := Nat.find_spec h
    have h₂ := h50 _ h₁
    exact ⟨fun _ => h₁, by omega⟩
  · push Not at h
    exact ⟨by omega, fun _ => h⟩

/-! ### W3. A ping and a text cannot be at the same position: R15, then R10 -/
example (l : List Msg) (i j m : ℕ) (w : String) (hi : l[i]? = some (.ping m))
    (hj : l[j]? = some (.text w)) : i ≠ j := by
  rintro rfl
  rw [hi] at hj
  simp at hj

end H148Guide
