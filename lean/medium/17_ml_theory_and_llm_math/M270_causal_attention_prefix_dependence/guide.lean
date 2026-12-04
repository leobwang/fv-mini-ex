/- Guide for M270 (Causal attention sees only the past, and stacking preserves it).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (a mask `j < s` instead of
`j ≤ s`, a layer that reads only position 0, a run of functions on numbers).
Assumed: Lean basics (E001–E033: `apply` E003, list induction E015, Prop-valued defs E030),
E151 and M263 (`unfold`, `Finset.sum_div`, `.ne'`).
-/
import Mathlib

open Finset Real Matrix

namespace M270Guide

/-! # Part R · Reference entries -/

/-! ## A masked sum: `if … else 0` and filters -/

/-- `msk f s j` keeps the entries `j ≤ s` of `f` and zeroes the rest. -/
def msk {m : ℕ} (f : Fin m → ℝ) (s j : Fin m) : ℝ := if j ≤ s then f j else 0

/-! ### R1. `unfold msk` · goal: the name → its body, here an `if … then … else …` -/
example {m : ℕ} (f : Fin m → ℝ) (s : Fin m) (P : ℝ → Prop)
    (h : P (∑ j, if j ≤ s then f j else 0)) : P (∑ j, msk f s j) := by
  unfold msk
  exact h

/-! ### R2. `rw [← Finset.sum_filter]` · goal: a sum of `if p j then f j else 0` → a sum over a filter
`Finset.sum_filter : ∑ a ∈ s with p a, f a = ∑ a ∈ s, if p a then f a else 0`; `←` reads it right
to left. `∑ j with j ≤ s, f j` is how Lean prints `∑ j ∈ univ.filter (· ≤ s), f j`. -/
example {m : ℕ} (f : Fin m → ℝ) (s : Fin m) (P : ℝ → Prop)
    (h : P (∑ j ∈ univ.filter (· ≤ s), f j)) : P (∑ j, if j ≤ s then f j else 0) := by
  rw [← Finset.sum_filter]
  exact h

/-! ### R3. `rw [← Finset.sum_div]` · goal: `∑ j with …, f j / c` → `(∑ j with …, f j) / c`
The same lemma as in M263, over a filtered sum. -/
example {m : ℕ} (f : Fin m → ℝ) (s : Fin m) (c : ℝ) (P : ℝ → Prop)
    (h : P ((∑ j ∈ univ.filter (· ≤ s), f j) / c)) : P (∑ j ∈ univ.filter (· ≤ s), f j / c) := by
  rw [← Finset.sum_div]
  exact h

/-! ### R4. `Finset.mem_filter.2 ⟨Finset.mem_univ s, le_rfl⟩` · context gains `s ∈ filter`
`Finset.mem_filter : a ∈ s.filter p ↔ a ∈ s ∧ p a`; `.2` builds membership from the two parts.
`le_rfl : a ≤ a`. -/
example {m : ℕ} (s : Fin m) (G : Prop) (g : s ∈ univ.filter (· ≤ s) → G) : G := by
  have hs : s ∈ univ.filter (· ≤ s) := Finset.mem_filter.2 ⟨Finset.mem_univ s, le_rfl⟩
  exact g hs

/-! ### R5. `Finset.sum_pos` · context gains `0 < ∑ k ∈ A, f k`
`Finset.sum_pos : (∀ i ∈ A, 0 < f i) → A.Nonempty → 0 < ∑ i ∈ A, f i`. `A.Nonempty` is
`∃ x, x ∈ A`, so `⟨s, hs⟩` proves it from one member. Write the type of `hS`, so that `_`
can be filled in. -/
example {m : ℕ} (f : Fin m → ℝ) (s : Fin m) (hs : s ∈ univ.filter (· ≤ s)) (G : Prop)
    (g : 0 < ∑ k ∈ univ.filter (· ≤ s), exp (f k) → G) : G := by
  have hS : 0 < ∑ k ∈ univ.filter (· ≤ s), exp (f k) :=
    Finset.sum_pos (fun k _ => Real.exp_pos _) ⟨s, hs⟩
  exact g hS

/-! ### R6. `rw [div_self h]` · goal: `a / a` → `1`, given `h : a ≠ 0`; `rw` then closes `1 = 1`
`div_self : a ≠ 0 → a / a = 1`. Get `h` from a positivity fact with `.ne'`. -/
example (a : ℝ) (h : a ≠ 0) : a / a = 1 := by
  rw [div_self h]

/-! ## Statements wrapped in a definition -/

/-- `Agree F`: the number `F f` depends only on the value `f 0`. -/
def Agree (F : (ℕ → ℕ) → ℕ) : Prop := ∀ f g, f 0 = g 0 → F f = F g

/-! ### R7. `intro f g h` · goal `Agree F` (a `def` whose body is `∀ …`) → context gains `f g h`
`intro` unfolds the definition by itself: no `unfold` is needed first. -/
example (F : (ℕ → ℕ) → ℕ) (hF : ∀ f g, f 0 = g 0 → F f = F g) : Agree F := by
  intro f g h
  exact hF f g h

/-! ### R8. `rw [h s le_rfl]` · goal: `f s` → `g s`, given `h : ∀ j ≤ s, f j = g j`
Giving `h` the point `s` and the proof `le_rfl : s ≤ s` produces the equation `f s = g s`. -/
example {m : ℕ} (f g : Fin m → ℝ) (s : Fin m) (h : ∀ j ≤ s, f j = g j) (P : ℝ → Prop)
    (hP : P (g s)) : P (f s) := by
  rw [h s le_rfl]
  exact hP

/-! ### R9. `refine Finset.sum_congr rfl (fun k hk => ?_)` · goal: two sums over `A` → one term
`Finset.sum_congr : s₁ = s₂ → (∀ x ∈ s₂, f x = g x) → s₁.sum f = s₂.sum g`. `rfl` says the index
sets are the same; the new goal compares the terms at `k`, and `hk : k ∈ A` says where `k` lives. -/
example {m : ℕ} (u v : Fin m → ℝ) (s : Fin m) (h : ∀ k ∈ univ.filter (· ≤ s), u k = v k) :
    ∑ k ∈ univ.filter (· ≤ s), u k = ∑ k ∈ univ.filter (· ≤ s), v k := by
  refine Finset.sum_congr rfl (fun k hk => ?_)
  exact h k hk

/-- `tot u` is the sum of all entries of `u`. -/
def tot {m : ℕ} (u : Fin m → ℝ) : ℝ := ∑ k, u k

/-! `refine Finset.sum_congr …` also sees through a `def` whose body is a sum: no `unfold tot`. -/
example {m : ℕ} (u v : Fin m → ℝ) (h : ∀ k, u k = v k) : tot u = tot v := by
  refine Finset.sum_congr rfl (fun k _ => ?_)
  exact h k

/-! ### R10. `rw [Finset.mem_filter] at hk` · context: `hk : k ∈ filter` → `k ∈ univ ∧ k ≤ s`
Then `hk.2 : k ≤ s`. -/
example {m : ℕ} (k s : Fin m) (hk : k ∈ univ.filter (· ≤ s)) (G : Prop) (g : k ≤ s → G) : G := by
  rw [Finset.mem_filter] at hk
  exact g hk.2

/-! ### R11. `split_ifs with hj` · goal with `if j ≤ s then a else b` → two goals
The first goal has `hj : j ≤ s` and `a`, the second `hj : ¬j ≤ s` and `b`, for every `if` on
the same condition at once. -/
example {m : ℕ} (j s : Fin m) (a b c : ℝ) (P : ℝ → ℝ → Prop) (ha : P a c) (hb : P b c) :
    P (if j ≤ s then a else b) c := by
  split_ifs with hj
  · exact ha
  · exact hb

/-! ### R12. `rw [zero_smul]` · goal: `0 • v` → `0` (zero times a vector is the zero vector)
`zero_smul : 0 • v = 0`; each `rw` rewrites one pattern, so `rw [zero_smul, zero_smul]` clears both
sides of `0 • u = 0 • v`. -/
example {n : ℕ} (u v : Fin n → ℝ) : (0 : ℝ) • u = (0 : ℝ) • v := by
  rw [zero_smul]
  rw [zero_smul]

/-! ### R13. `rw [hF f g h]` · goal: `F f` → `F g`, given `hF : Agree F` and `h : f 0 = g 0`
A hypothesis or theorem whose statement is a `def` with a `∀` body is used like a function: give it
the arguments and it becomes the equation `F f = F g`. -/
example (F : (ℕ → ℕ) → ℕ) (hF : Agree F) (f g : ℕ → ℕ) (h : f 0 = g 0) (P : ℕ → Prop)
    (hP : P (F g)) : P (F f) := by
  rw [hF f g h]
  exact hP

/-! ## Lists of layers -/

/-! ### R14. `induction l with | nil => … | cons a l ih => …` · goal → one goal per list shape
A hypothesis `h` about `l` is carried along: in the `cons` goal, `ih` asks for it on the tail `l`
and `h` speaks about the whole list `a :: l`. Writing `?_` for each case leaves both goals open, so
the infoview shows them side by side; in your proof write the tactics after `=>` directly. -/
example {β : Type} (R : β → Prop) (Q : List β → Prop) (l : List β) (h : ∀ a ∈ l, R a)
    (h0 : Q []) (hs : ∀ a l, R a → Q l → Q (a :: l)) : Q l := by
  induction l with
  | nil => ?_
  | cons a l ih => ?_
  · exact h0
  · exact hs a l (h a List.mem_cons_self) (ih (fun b hb => h b (List.mem_cons_of_mem a hb)))

/-! ### R15. `List.mem_cons_self` · `a ∈ a :: l`: the head is in the list -/
example {β : Type} (R : β → Prop) (a : β) (l : List β) (h : ∀ b ∈ a :: l, R b) (G : Prop)
    (g : R a → G) : G := by
  have ha := h a List.mem_cons_self
  exact g ha

/-! ### R16. `List.mem_cons_of_mem a hb` · `b ∈ l → b ∈ a :: l`: tail members are list members
`fun b hb => h b (List.mem_cons_of_mem a hb)` turns a fact about `a :: l` into one about `l`. -/
example {β : Type} (R : β → Prop) (a : β) (l : List β) (h : ∀ b ∈ a :: l, R b) (G : Prop)
    (g : (∀ b ∈ l, R b) → G) : G := by
  have hl : ∀ b ∈ l, R b := fun b hb => h b (List.mem_cons_of_mem a hb)
  exact g hl

/-- `run fs a` applies the functions of `fs` to `a`, first function first. -/
def run : List (ℕ → ℕ) → ℕ → ℕ
  | [] => fun a => a
  | f :: fs => fun a => run fs (f a)

/-! ### R17. `exact` sees through a list recursion on `[]` and on `f :: fs`
`run [] a` is `a`, and `run (f :: fs) a` is `run fs (f a)`, by the definition. `exact` and `apply`
unfold such a step by themselves, so no `unfold` is needed. -/
example (a : ℕ) (P : ℕ → Prop) (h : P a) : P (run [] a) := by
  exact h

example (f : ℕ → ℕ) (fs : List (ℕ → ℕ)) (a : ℕ) (P : ℕ → Prop) (h : P (run fs (f a))) :
    P (run (f :: fs) a) := by
  exact h

/-! `apply` matches its conclusion against the goal the same way: `h` concludes about
`run fs (f a)`, the goal is about `run (f :: fs) a`, and `apply h` still works. -/
example (f : ℕ → ℕ) (fs : List (ℕ → ℕ)) (a : ℕ) (P : ℕ → Prop) (Q : Prop)
    (h : Q → P (run fs (f a))) (hq : Q) : P (run (f :: fs) a) := by
  apply h
  exact hq

/-! ### R18. `apply hF f g` · goal `F f = F g` → goal `f 0 = g 0` (the missing hypothesis)
`hF f g : f 0 = g 0 → F f = F g`; `apply` matches its conclusion with the goal and leaves its
hypothesis as the new goal. -/
example (F : (ℕ → ℕ) → ℕ) (hF : Agree F) (f g : ℕ → ℕ) (h : f 0 = g 0) : F f = F g := by
  apply hF f g
  exact h

/-! ### R19. `hi.trans hj` · `i ≤ j → j ≤ s → i ≤ s` (`le_trans`) -/
example {m : ℕ} (i j s : Fin m) (hi : i ≤ j) (hj : j ≤ s) : i ≤ s := by
  exact hi.trans hj

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A strict mask `j < s`: a sum of `if … else 0` over a filter, one common divisor
(R2, R3, then R6 with `.ne'`). -/
example {m : ℕ} (f : Fin m → ℝ) (s : Fin m) (c : ℝ) (hc : 0 < c)
    (hsum : ∑ j ∈ univ.filter (· < s), f j = c) :
    (∑ j, if j < s then f j / c else 0) = 1 := by
  rw [← Finset.sum_filter]
  rw [← Finset.sum_div]
  rw [hsum]
  rw [div_self hc.ne']

/-! ### W2. Two sums agree on a filter, term by term (R9, R10, R8) -/
example {m : ℕ} (f g : Fin m → ℝ) (s : Fin m) (h : ∀ j ≤ s, f j = g j) :
    ∑ k ∈ univ.filter (· ≤ s), exp (f k) = ∑ k ∈ univ.filter (· ≤ s), exp (g k) := by
  refine Finset.sum_congr rfl (fun k hk => ?_)
  rw [Finset.mem_filter] at hk
  rw [h k hk.2]

/-! ### W3. Feeding one `Agree` layer into another: outputs agree, so the next layer agrees
(R7, R18 twice; the layers here read only position 0). -/
example (F : (ℕ → ℕ) → ℕ → ℕ) (G : (ℕ → ℕ) → ℕ) (hG : Agree G)
    (hF : ∀ f g, f 0 = g 0 → F f 0 = F g 0) : Agree (fun f => G (F f)) := by
  intro f g h
  apply hG (F f) (F g)
  apply hF f g
  exact h

end M270Guide
