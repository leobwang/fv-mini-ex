/- Guide for H193 (Recursive-doubling (butterfly) all-reduce on 2^k nodes and a warp of 32).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (a list accumulator, the halves
of `Fin 6`, the mirror map `Fin.rev`).
Assumed: Lean basics.
-/
import Mathlib

namespace H193Guide

/-! # Part R · Reference entries -/

/-! ## Sets of nodes as filters -/

/-! ### R1. `Finset.mem_filter`, `Finset.mem_univ`, `true_and` · goal: membership in a filter → the predicate
`Finset.univ.filter p` is the finite set of all `a : α` with `p a`. Lean prints it `{x | p x}` when
the predicate is written as a `fun`; an opaque `p`, as here, prints as `Finset.filter p Finset.univ`. -/
example {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] (a : α) (h : p a) :
    a ∈ Finset.univ.filter p := by
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact h

/-! ### R2. `#eval e` · no goal: Lean prints the value of `e` (hover over `#eval`)
A filter over `univ` is computable, so it prints. `10 ^ i` summed over a set has digit `i` equal to
1 exactly when `i` is in the set. `n.testBit j` is bit `j` of the number `n`: the second command
prints the bit vectors of the numbers 0–3. -/
#eval ∑ i ∈ Finset.univ.filter (fun i : Fin 6 => i.val % 2 = 0), 10 ^ i.val

#eval (List.finRange 4).map fun n => (List.finRange 2).map fun j => n.val.testBit j

/-! ## Updating one coordinate of a function -/

/-! ### R3. `Function.update_self` · goal: `Function.update f a b` read at `a` → `b` -/
example {α β : Type} [DecidableEq α] (f : α → β) (a : α) (b : β) (P : β → Prop) (h : P b) :
    P (Function.update f a b a) := by
  rw [Function.update_self]
  exact h

/-! ### R4. `Bool.not_not`, `Function.update_idem`, `Function.update_eq_self` · goal: merge two updates
at the same point; an update to the value already there changes nothing. `simp` applies all three. -/
example {α : Type} [DecidableEq α] (f : α → Bool) (a : α) (b : Bool) (P : (α → Bool) → Prop)
    (h : P f) : P (Function.update (Function.update f a b) a (!!f a)) := by
  rw [Bool.not_not]
  rw [Function.update_idem]
  rw [Function.update_eq_self]
  exact h

/-! ## Equations between finite sets -/

/-! ### R5. `ext u` (lemma `Finset.ext`) · goal `s = t` → context gains `u`, goal `u ∈ s ↔ u ∈ t` -/
example {α : Type} (s t : Finset α) (h : ∀ u, u ∈ s ↔ u ∈ t) : s = t := by
  ext u
  exact h u

/-! ### R6. `Finset.mem_union` · goal: `a ∈ s ∪ t` → `a ∈ s ∨ a ∈ t` -/
example {α : Type} [DecidableEq α] (s t : Finset α) (a : α) (P : Prop → Prop)
    (h : P (a ∈ s ∨ a ∈ t)) : P (a ∈ s ∪ t) := by
  rw [Finset.mem_union]
  exact h

/-! ### R7. `List.mem_cons`, `not_or` · goal: `a ∉ b :: l` → `¬a = b ∧ a ∉ l` -/
example {α : Type} (a b : α) (l : List α) (P : Prop → Prop) (h : P (¬a = b ∧ a ∉ l)) :
    P (a ∉ b :: l) := by
  simp only [List.mem_cons, not_or]
  exact h

/-! ## Case splits and choices -/

/-! ### R8. `by_cases h : p` · goal list: two goals, the context gains `h : p`, then `h : ¬p` -/
example (p G : Prop) (hp : p → G) (hn : ¬p → G) : G := by
  by_cases h : p
  · exact hp h
  · exact hn h

/-! ### R9. `left`, `right` · goal `A ∨ B` → `A` (or `B`) -/
example (A B : Prop) (hb : B) : A ∨ B := by
  right
  exact hb

/-! ### R10. `subst h` · context: with `h : j = t` between two variables, `t` is replaced by `j`
everywhere and `t` and `h` disappear. -/
example {α : Type} (j t : α) (P : α → α → Prop) (hP : P j j) (h : j = t) : P j t := by
  subst h
  exact hP

/-! ### R11. `Bool.eq_not` · `a = !b ↔ ¬a = b`; `Bool.eq_not.mpr` turns `¬a = b` into `a = !b` -/
example (a b : Bool) (h : ¬a = b) : a = !b := by
  exact Bool.eq_not.mpr h

/-! ### R12. `Function.update_of_ne` · `a' ≠ a → Function.update f a b a' = f a'` · goal -/
example {α β : Type} [DecidableEq α] (f : α → β) (a a' : α) (b : β) (hne : a' ≠ a) (P : β → Prop)
    (h : P (f a')) : P (Function.update f a b a') := by
  rw [Function.update_of_ne hne]
  exact h

/-! ### R13. `rintro (h | h) j ⟨h1, h2⟩` · goal `A ∨ B → ∀ j, Q j ∧ S j → G j` → two goals,
one per side of `∨`; the context gains `h`, `j`, and the two halves of the `∧`. -/
example {α : Type} (A B : Prop) (Q S G : α → Prop) (ha : A → ∀ j, Q j → G j)
    (hb : B → ∀ j, S j → G j) : A ∨ B → ∀ j, Q j ∧ S j → G j := by
  rintro (h | h) j ⟨h1, h2⟩
  · exact ha h j h1
  · exact hb h j h2

/-! ## Disjointness and contradictions -/

/-! ### R14. `Finset.disjoint_left` · goal `Disjoint s t` → `∀ ⦃a⦄, a ∈ s → a ∉ t`
`a ∉ t` is `a ∈ t → False`, so `intro a h1 h2` leaves the goal `False`. -/
example {α : Type} (s t : Finset α) (h : ∀ a, a ∈ s → a ∈ t → False) : Disjoint s t := by
  rw [Finset.disjoint_left]
  intro a h1 h2
  exact h a h1 h2

/-! ### R15. `h1.symm.trans h2` · from `h1 : a = b` and `h2 : a = c`, the term proves `b = c` -/
example {α : Type} (a b c : α) (h1 : a = b) (h2 : a = c) (G : Prop) (hG : b = c → G) : G := by
  have h := h1.symm.trans h2
  exact hG h

/-! ### R16. `rw [l] at h` · context: hypothesis `h` rewritten, goal unchanged -/
example {α β : Type} [DecidableEq α] (f : α → β) (a : α) (b c : β) (h : c = Function.update f a b a)
    (G : Prop) (hG : c = b → G) : G := by
  rw [Function.update_self] at h
  exact hG h

/-! ### R17. `simp at h` · closes the goal when `h` simplifies to `False`, such as `h : b = !b` -/
example (b : Bool) (G : Prop) (h : b = !b) : G := by
  simp at h

/-! ## Moving and splitting sums -/

/-! ### R18. `Finset.sum_nbij' i j hi hj left_inv right_inv h` · goal: two sums equal → five goals
`i` maps `s` into `t`, `j` maps back, they are inverse, and the summands agree along `i`. -/
example {ι κ M : Type} [AddCommMonoid M] (s : Finset ι) (t : Finset κ) (f : ι → M) (g : κ → M)
    (i : ι → κ) (j : κ → ι) (hi : ∀ a ∈ s, i a ∈ t) (hj : ∀ a ∈ t, j a ∈ s)
    (hl : ∀ a ∈ s, j (i a) = a) (hr : ∀ a ∈ t, i (j a) = a) (h : ∀ a ∈ s, f a = g (i a)) :
    ∑ a ∈ s, f a = ∑ b ∈ t, g b := by
  apply Finset.sum_nbij' i j
  exacts [hi, hj, hl, hr, h]

/-! ### R19. `induction l generalizing b` · goal list: one goal for `[]`, one for `a :: l`;
in the second, the induction hypothesis holds for EVERY `b`, not only the one in the goal.
Without names Lean calls the new variables `head✝ tail✝ tail_ih✝`; name them with
`case cons a l ih => …`, or write `induction l generalizing b with | nil => … | cons a l ih => …`. -/
example {α β : Type} (P : List α → β → Prop) (hnil : ∀ b, P [] b)
    (hcons : ∀ a l, (∀ b, P l b) → ∀ b, P (a :: l) b) (l : List α) (b : β) : P l b := by
  induction l generalizing b
  case nil => exact hnil b
  case cons a l ih => exact hcons a l ih b

/-! ### R20. `Finset.mem_singleton`, `funext_iff` · goal: `u ∈ {v}` → `u = v` → `∀ x, u x = v x` -/
example {α β : Type} [DecidableEq (α → β)] (u v : α → β) (h : ∀ x, u x = v x) :
    u ∈ ({v} : Finset (α → β)) := by
  rw [Finset.mem_singleton]
  rw [funext_iff]
  exact h

/-! ### R21. `rw [d]` on a definition by pattern matching · goal: one equation of `d` applied
`addAll` adds the entries of a list to an accumulator `b`; its second equation is used here. -/
def addAll : List ℕ → ℕ → ℕ
  | [], b => b
  | a :: l, b => addAll l (b + a)

example (a : ℕ) (l : List ℕ) (b : ℕ) (P : ℕ → Prop) (h : P (addAll l (b + a))) :
    P (addAll (a :: l) b) := by
  rw [addAll]
  exact h

/-! ### R22. `Finset.sum_singleton` · goal: `∑ x ∈ {a}, f x` → `f a` -/
example {ι M : Type} [AddCommMonoid M] (f : ι → M) (a : ι) (P : M → Prop) (h : P (f a)) :
    P (∑ x ∈ {a}, f x) := by
  rw [Finset.sum_singleton]
  exact h

/-! ### R23. `List.nodup_cons` · `(a :: l).Nodup ↔ a ∉ l ∧ l.Nodup`; here `rw … at h` -/
example {α : Type} (a : α) (l : List α) (h : (a :: l).Nodup) (G : Prop) (hG : a ∉ l ∧ l.Nodup → G) :
    G := by
  rw [List.nodup_cons] at h
  exact hG h

/-! ### R24. `obtain ⟨h1, h2⟩ := h` · context: `h : A ∧ B` → `h1 : A`, `h2 : B`
`h` may be any term, such as a lemma applied to arguments. -/
example (A B G : Prop) (h : A ∧ B) (hG : A → B → G) : G := by
  obtain ⟨h1, h2⟩ := h
  exact hG h1 h2

/-! ### R25. `unfold d` · goal: `d` replaced by its body everywhere, also under `∑` and `fun`
`rw [d]` cannot rewrite `d u` where `u` is the bound variable of a sum. -/
def twice {ι : Type} (f : ι → ℤ) (u : ι) : ℤ := f u + f u

example {ι : Type} (s : Finset ι) (f : ι → ℤ) (P : ℤ → Prop) (h : P (∑ u ∈ s, (f u + f u))) :
    P (∑ u ∈ s, twice f u) := by
  unfold twice
  exact h

/-! ### R26. `Finset.sum_add_distrib` · goal: `∑ i ∈ s, (f i + g i)` → `∑ i ∈ s, f i + ∑ i ∈ s, g i` -/
example {ι M : Type} [AddCommMonoid M] (s : Finset ι) (f g : ι → M) (P : M → Prop)
    (h : P (∑ i ∈ s, f i + ∑ i ∈ s, g i)) : P (∑ i ∈ s, (f i + g i)) := by
  rw [Finset.sum_add_distrib]
  exact h

/-! ### R27. `Finset.sum_union` · `Disjoint s t → ∑ x ∈ s ∪ t, f x = ∑ x ∈ s, f x + ∑ x ∈ t, f x`
Right to left, `rw [← Finset.sum_union hd]` merges two sums into one over the union. -/
example {ι M : Type} [DecidableEq ι] [AddCommMonoid M] (s t : Finset ι) (f : ι → M)
    (hd : Disjoint s t) (P : M → Prop) (h : P (∑ x ∈ s ∪ t, f x)) :
    P (∑ x ∈ s, f x + ∑ x ∈ t, f x) := by
  rw [← Finset.sum_union hd]
  exact h

/-! ## The whole set, contradictions, counting -/

/-! ### R28. `Finset.filter_true_of_mem` · `(∀ x ∈ s, p x) → s.filter p = s` · `apply` leaves that goal -/
example {α : Type} (s : Finset α) (p : α → Prop) [DecidablePred p] (h : ∀ x ∈ s, p x) :
    s.filter p = s := by
  apply Finset.filter_true_of_mem
  exact h

/-! ### R29. `absurd h hn` · from `h : a` and `hn : ¬a`, proves any goal -/
example (a G : Prop) (h : a) (hn : ¬a) : G := by
  exact absurd h hn

/-! ### R30. `Fintype.card_fun` · goal: the number of functions `α → β` → `card β ^ card α`
`simp` applies it and evaluates the rest: `Fin 3 → Bool` has `2 ^ 3 = 8` elements. -/
example (P : ℕ → Prop) (h : P (Fintype.card Bool ^ Fintype.card (Fin 3))) :
    P (Fintype.card (Fin 3 → Bool)) := by
  rw [Fintype.card_fun]
  exact h

example : Fintype.card (Fin 3 → Bool) = 8 := by
  simp

/-! ### R31. `decide` on list facts; `(by decide)` as an argument
`List.Nodup` (no entry twice) and `∀ t : Fin 3, t ∈ l` are decidable for a literal list. -/
example : [2, 0, 1].Nodup ∧ ∀ t : Fin 3, t ∈ [2, 0, 1] := by
  decide

example (Q : List (Fin 3) → Prop) (hQ : ∀ l : List (Fin 3), l.Nodup → (∀ t, t ∈ l) → Q l) :
    Q [2, 0, 1] := by
  exact hQ [2, 0, 1] (by decide) (by decide)

/-! ### R32. `decide` on a closed `≠` · closes it by evaluation, sums over `Fin m → Bool` included
Values must be in a type with decidable `=` such as `ℤ` (not `ℝ`). -/
example : (∑ u : Fin 2 → Bool, if u = (fun _ => false) then (1 : ℤ) else 0) ≠ 2 := by
  decide

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. An accumulator needs `generalizing`: R19, then R21 in both cases
Without `generalizing b`, `ih` is about the original `b` only and does not fit `addAll l (b + a)`. -/
example (l : List ℕ) (b : ℕ) : addAll l b = b + l.sum := by
  induction l generalizing b with
  | nil =>
    rw [addAll]
    simp
  | cons a l ih =>
    rw [addAll, ih (b + a)]
    simp only [List.sum_cons]
    ring

/-! ### W2. Split a sum over `Fin 6` into its two halves: R5, R1, R14, R27 -/
example (f : Fin 6 → ℤ) :
    ∑ i, f i = ∑ i ∈ Finset.univ.filter (fun i : Fin 6 => i.val < 3), f i +
      ∑ i ∈ Finset.univ.filter (fun i : Fin 6 => 3 ≤ i.val), f i := by
  have hcup : (Finset.univ : Finset (Fin 6)) = Finset.univ.filter (fun i : Fin 6 => i.val < 3) ∪
      Finset.univ.filter (fun i : Fin 6 => 3 ≤ i.val) := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    omega
  have hdisj : Disjoint (Finset.univ.filter (fun i : Fin 6 => i.val < 3))
      (Finset.univ.filter (fun i : Fin 6 => 3 ≤ i.val)) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    omega
  rw [← Finset.sum_union hdisj, ← hcup]

/-! ### W3. Reindex by a map that is its own inverse: the mirror `Fin.rev i = 5 - i` on `Fin 6`
R18 with `Fin.rev` both ways; the membership goals by R1 and `omega`, the inverses by
`Fin.rev_rev`, the summands by `rfl`. -/
example (f : Fin 6 → ℤ) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin 6 => i.val < 3), f (Fin.rev i) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin 6 => 3 ≤ i.val), f i := by
  apply Finset.sum_nbij' Fin.rev Fin.rev
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_rev] at hi ⊢
    omega
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_rev] at hi ⊢
    omega
  · intro i _
    exact Fin.rev_rev i
  · intro i _
    exact Fin.rev_rev i
  · intro i _
    rfl

end H193Guide
