/- Guide for M334 (A Clos network with m ≥ 2n − 1 never blocks).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (a 6-person, 4-slot booking table).
Assumed: Lean basics.
-/
import Mathlib

namespace M334Guide

/-! # Part R · Reference entries -/

/-! ## Taking a definition apart -/

/-! ### R1. `obtain ⟨h1, h2, h3⟩ := h` · context: a hypothesis whose DEFINITION is a conjunction →
its parts
`obtain` looks through the name `Both3` to the `∧` it stands for; no unfolding needed. -/
def Both3 (A B C : Prop) : Prop := A ∧ B ∧ C

example (A B C G : Prop) (h : Both3 A B C) (g : A → B → C → G) : G := by
  obtain ⟨h1, h2, h3⟩ := h
  exact g h1 h2 h3

/-! ## Counting busy values -/

/-! ### R2. `refine lt_of_le_of_lt h ?_` · goal `a < c` → `b < c`, given `h : a ≤ b`
Use it with `_` for the bound you want to go through: `lt_of_le_of_lt (Finset.card_union_le _ _) ?_`
lets Lean fill in the two sets from the goal. -/
example (a b c : ℕ) (h : a ≤ b) (g : b < c) : a < c := by
  refine lt_of_le_of_lt h ?_
  exact g

/-! ### R3. `Finset.card_union_le s t` · `(s ∪ t).card ≤ s.card + t.card` · a term for R2 -/
example {α : Type} [DecidableEq α] (s t : Finset α) (c : ℕ) (g : s.card + t.card < c) :
    (s ∪ t).card < c := by
  refine lt_of_le_of_lt (Finset.card_union_le _ _) ?_
  exact g

/-! ### R4. `Finset.card_image_le` · `(s.image f).card ≤ s.card` · context, with `have`
`s.image f` is `{f x | x ∈ s}`: the values `f` takes on `s`. Several `x` may give the same value, so
the image is never bigger. The arguments are implicit (in `{…}`), so name them: `(s := …) (f := …)`.
`f` may be a structure field such as `Prod.fst`. -/
example {α β : Type} [DecidableEq β] (s : Finset α) (f : α → β) (G : Prop)
    (g : (Finset.image f s).card ≤ s.card → G) : G := by
  have hi := Finset.card_image_le (s := s) (f := f)
  exact g hi

/-! ### R5. `Finset.card_univ`, then `Fintype.card_fin` · goal: the size of `univ` in `Fin m` → `m` -/
example (m : ℕ) (P : ℕ → Prop) (h : P m) : P (Finset.univ : Finset (Fin m)).card := by
  rw [Finset.card_univ]
  rw [Fintype.card_fin]
  exact h

/-! ### R6. `omega` · closes linear arithmetic over `ℕ`, truncated subtraction included
Each `.card` is an unknown, written the same way in the goal and the hypotheses. In `ℕ`,
`2 * n - 1` is `0` when `n = 0`; omega knows this. -/
example (a b n m : ℕ) (ha : a < n) (hb : b < n) (hm : 2 * n - 1 ≤ m) : a + b < m := by
  omega

/-! ### R7. `Finset.exists_mem_notMem_of_card_lt_card` · `s.card < t.card → ∃ e ∈ t, e ∉ s`
(pigeonhole) · context, with `obtain`
The pattern `-` drops a part you do not need (here `k ∈ t`). -/
example {α : Type} (s t : Finset α) (h : s.card < t.card) (G : Prop) (g : ∀ k, k ∉ s → G) : G := by
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card h
  exact g k hk

/-! ### R8. `simp at hk` · context: `k ∉ (image of a filter) ∪ (image of a filter)` → two `∀`
statements about the elements
`simp` uses `Finset.mem_union`, `Finset.mem_image`, `Finset.mem_filter` and pushes the `¬` inside. -/
example {α β : Type} [DecidableEq β] (s : Finset α) (p q : α → Prop) [DecidablePred p]
    [DecidablePred q] (f : α → β) (k : β)
    (hk : k ∉ Finset.image f (s.filter p) ∪ Finset.image f (s.filter q))
    (G : Prop) (g : (∀ x ∈ s, p x → ¬f x = k) ∧ (∀ x ∈ s, q x → ¬f x = k) → G) : G := by
  simp at hk
  exact g hk

/-! ## Putting a definition together -/

/-! ### R9. `refine ⟨k, ?_, ?_, ?_⟩` · goal `∃ k, C k ∧ D k` with `D` DEFINED as a conjunction →
one goal per part
As in R1, the anonymous constructor looks through the name `Both` to its `∧`, so one flat list of
`?_` covers the outer `∧` and the parts of `Both`. -/
def Both (A B : ℕ → Prop) (k : ℕ) : Prop := A k ∧ B k

example (A B C : ℕ → Prop) (k : ℕ) (hc : C k) (ha : A k) (hb : B k) : ∃ j, C j ∧ Both A B j := by
  refine ⟨k, ?_, ?_, ?_⟩
  exact hc
  exact ha
  exact hb

/-- A booking: person `who` holds time slot `slot`. A toy, not the exercise's object. -/
structure Booking where
  who : Fin 6
  slot : Fin 4
  deriving DecidableEq

/-! ## The new element is not already there -/

/-! ### R10. `intro h`, then `exact ht _ h rfl rfl` · goal `c ∉ s` → `False` → closed, from a `∀`
that forbids `c`
`c ∉ s` means `c ∈ s → False`, so `intro h` takes `h : c ∈ s`. Then `ht` applied to `c` and `h`
needs `c.who = p`, which holds by definition for a literal: `rfl`. Its result `¬c.slot = t` needs
`c.slot = t`, again `rfl`, and gives `False`. -/
example (B : Finset Booking) (p : Fin 6) (t : Fin 4) (ht : ∀ b ∈ B, b.who = p → ¬b.slot = t) :
    (⟨p, t⟩ : Booking) ∉ B := by
  intro h
  exact ht _ h rfl rfl

/-! ## Membership in an insert -/

/-! ### R11. `rw [Finset.mem_insert] at hx hy` · context: `x ∈ insert a s` → `x = a ∨ x ∈ s`
`insert a s` is the finite set `s` with `a` added. One `rw … at` rewrites several hypotheses. -/
example {α : Type} [DecidableEq α] (a x y : α) (s : Finset α) (hx : x ∈ insert a s)
    (hy : y ∈ insert a s) (G : Prop) (g : (x = a ∨ x ∈ s) → (y = a ∨ y ∈ s) → G) : G := by
  rw [Finset.mem_insert] at hx hy
  exact g hx hy

/-! ### R12. `rcases hx with rfl | hx` · goal list: `hx : x = (a, b) ∨ x ∈ s` → two goals; in the
first, the variable `x` is REPLACED by `(a, b)` everywhere
`rfl` as a pattern substitutes the equation. Chain two with `<;>` to get all four cases of `x`
and `y`. -/
example {α : Type} (a b : α) (x : α × α) (s : Finset (α × α)) (P : α × α → Prop) (hab : P (a, b))
    (hs : ∀ y ∈ s, P y) (hx : x = (a, b) ∨ x ∈ s) : P x := by
  rcases hx with rfl | hx
  exact hab
  exact hs x hx

/-! ### R13. `exact absurd h hn` · closes any goal from `h : A` and `hn : ¬A`
Here `A` is an equation, and `hm.symm` turns `hm : a = b` into `b = a` when the sides are the wrong
way round. -/
example (a b : ℕ) (G : Prop) (hm : a = b) (hn : ¬b = a) : G := by
  exact absurd hm.symm hn

/-! ## Counting after an insert -/

/-! ### R14. `rw [Finset.filter_insert]` · goal: the filter of an insert → an `if` on the new element
`Finset.filter_insert : filter p (insert a s) = if p a then insert a (filter p s) else filter p s`.
`{x ∈ s | p x}` is how Lean prints `s.filter p`. -/
example {α : Type} [DecidableEq α] (p : α → Prop) [DecidablePred p] (a : α) (s : Finset α)
    (P : Finset α → Prop) (h : P (if p a then insert a (s.filter p) else s.filter p)) :
    P ((insert a s).filter p) := by
  rw [Finset.filter_insert]
  exact h

/-! ### R15. `split_ifs with ha` · goal list: a goal with `if c then u else v` → two goals,
with `ha : c` and with `ha : ¬c` -/
example (c : Prop) [Decidable c] (u v : ℕ) (P : ℕ → Prop) (hu : c → P u) (hv : ¬c → P v) :
    P (if c then u else v) := by
  split_ifs with ha
  exact hu ha
  exact hv ha

/-! ### R16. `Finset.card_insert_le a s` · `(insert a s).card ≤ s.card + 1` · context, with `have`
Write the element's type when it is a structure literal: `(⟨p, t⟩ : Booking)`. -/
example {α : Type} [DecidableEq α] (a : α) (s : Finset α) (G : Prop)
    (g : (insert a s).card ≤ s.card + 1 → G) : G := by
  have hc := Finset.card_insert_le a s
  exact g hc

/-! ### R17. `simp only at ha` · context: a field of a structure literal → the field's value
`{ who := p, slot := t }` is the structure built from its fields; `.who` of it is `p`, but Lean
does not print it that way until you simplify. `subst` works without this step, but then the
unreduced `{ … }.who` stays inside every filter it reaches, and `omega` sees that filter as a new
unknown (W3). -/
example (p q : Fin 6) (t : Fin 4) (ha : ({ who := p, slot := t } : Booking).who = q) (G : Prop)
    (g : p = q → G) : G := by
  simp only at ha
  exact g ha

/-! ### R18. `subst ha` · context: `ha : p = q` with `q` a variable → `q` replaced by `p` everywhere -/
example (p q : Fin 6) (P : Fin 6 → Prop) (ha : p = q) (h : P p) : P q := by
  subst ha
  exact h

/-! # Part W · Worked combinations (a booking table, not the exercise's objects) -/

/-! ### W1. Two people with at most one booking each leave a slot free for both: R2–R8 -/
example (B : Finset Booking) (p q : Fin 6) (hp : (B.filter (fun b => b.who = p)).card < 2)
    (hq : (B.filter (fun b => b.who = q)).card < 2) :
    ∃ t : Fin 4, (∀ b ∈ B, b.who = p → ¬b.slot = t) ∧ (∀ b ∈ B, b.who = q → ¬b.slot = t) := by
  have hlt : (Finset.image Booking.slot (B.filter (fun b => b.who = p)) ∪
      Finset.image Booking.slot (B.filter (fun b => b.who = q))).card <
      (Finset.univ : Finset (Fin 4)).card := by
    refine lt_of_le_of_lt (Finset.card_union_le _ _) ?_
    have h1 := Finset.card_image_le (s := B.filter (fun b => b.who = p)) (f := Booking.slot)
    have h2 := Finset.card_image_le (s := B.filter (fun b => b.who = q)) (f := Booking.slot)
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨t, -, ht⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp at ht
  exact ⟨t, ht⟩

/-! ### W2. A new booking in a free slot keeps "one person per slot": R11–R13 -/
example (B : Finset Booking) (p : Fin 6) (t : Fin 4)
    (hB : ∀ x ∈ B, ∀ y ∈ B, x.slot = y.slot → x = y) (ht : ∀ b ∈ B, ¬b.slot = t) :
    ∀ x ∈ insert ⟨p, t⟩ B, ∀ y ∈ insert ⟨p, t⟩ B, x.slot = y.slot → x = y := by
  intro x hx y hy hxy
  rw [Finset.mem_insert] at hx hy
  rcases hx with rfl | hx <;> rcases hy with rfl | hy
  · rfl
  · exact absurd hxy.symm (ht y hy)
  · exact absurd hxy (ht x hx)
  · exact hB x hx y hy hxy

/-! ### W3. A new booking for someone below the cap of 3 keeps everyone at most 3: R14–R18, R6 -/
example (B : Finset Booking) (p : Fin 6) (t : Fin 4)
    (hp : (B.filter (fun b => b.who = p)).card < 3)
    (hcap : ∀ q, (B.filter (fun b => b.who = q)).card ≤ 3) :
    ∀ q, ((insert ⟨p, t⟩ B).filter (fun b => b.who = q)).card ≤ 3 := by
  intro q
  rw [Finset.filter_insert]
  split_ifs with ha
  · have hc := Finset.card_insert_le (⟨p, t⟩ : Booking) (B.filter (fun b => b.who = q))
    simp only at ha
    subst ha
    omega
  · exact hcap q

end M334Guide
