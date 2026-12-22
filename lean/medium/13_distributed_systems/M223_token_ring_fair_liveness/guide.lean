/- Guide for M223 (Fair token ring: every node gets the token infinitely often).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
A hypothesis such as `h` or `next` in an entry is only there to finish the example; it shows what the
goal or the context became.
Part W: worked combinations on objects that are NOT the exercise's (a door sensor, a battery, a counter).
Assumed: Lean basics (E001–E033).
-/
import Mathlib

namespace M223Guide

/-- A door sensor: `d t = true` when the door is open at time `t`. `Often d`: it opens again and again. -/
def Often (d : ℕ → Bool) : Prop := ∀ t, ∃ t' ≥ t, d t' = true

/-! # Part R · Reference entries -/

/-! ## The first time something happens -/

/-! ### R1. `have h := hd t` · context gains the rule `hd : ∀ t, …` at one time `t`
Lean looks through the name `Often` by itself, so no `unfold` is needed here. -/
example (d : ℕ → Bool) (t : ℕ) (G : Prop) (hd : Often d) (next : (∃ t' ≥ t, d t' = true) → G) : G := by
  have h := hd t
  exact next h

/-! ### R2. `have hs := Nat.find_spec h` · context gains: `P` holds at the least number `Nat.find h`
For `h : ∃ n, P n`, `Nat.find h` is the smallest `n` with `P n`. -/
example (P : ℕ → Prop) [DecidablePred P] (G : Prop) (h : ∃ n, P n) (next : P (Nat.find h) → G) : G := by
  have hs := Nat.find_spec h
  exact next hs

/-! ### R3. `have hn := Nat.find_min h hm` · context gains: `P` fails at every smaller number `m` -/
example (P : ℕ → Prop) [DecidablePred P] (G : Prop) (h : ∃ n, P n) (m : ℕ) (hm : m < Nat.find h)
    (next : ¬P m → G) : G := by
  have hn := Nat.find_min h hm
  exact next hn

/-! ### R4. `obtain ⟨u, hu, hmin⟩ : ∃ u, P u ∧ ∀ m < u, ¬P m := …` · context gains `u` and two facts
R2 and R3 in one step, with the short name `u` in place of `Nat.find h`. If `P u` is a conjunction, keep it
in parentheses: `(A ∧ B) ∧ ∀ m < u, …` (W1). -/
example (P : ℕ → Prop) [DecidablePred P] (G : Prop) (h : ∃ n, P n)
    (next : ∀ u, P u → (∀ m < u, ¬P m) → G) : G := by
  obtain ⟨u, hu, hmin⟩ : ∃ u, P u ∧ ∀ m < u, ¬P m :=
    ⟨Nat.find h, Nat.find_spec h, fun m hm => Nat.find_min h hm⟩
  exact next u hu hmin

/-! ## A fact about every time from `s` on -/

/-! ### R5. `induction k, hk using Nat.le_induction with …` · goal → two goals: at `s`, and from `k` to `k + 1`
`?_` leaves a case as a goal for later. You can also write its tactics right there, below `| base =>`. -/
example (P : ℕ → Prop) (s k : ℕ) (hk : k ≥ s) (h0 : P s) (hstep : ∀ j ≥ s, P j → P (j + 1)) : P k := by
  induction k, hk using Nat.le_induction with | base => ?_ | succ k hk ih => ?_
  · exact h0
  · exact hstep k hk ih

/-! ### R6. `by_contra hc` · goal: `G` → `False`; context gains `hc : ¬G` -/
example (G : Prop) (next : ¬G → False) : G := by
  by_contra hc
  exact next hc

/-! ### R7. `exact hn ⟨ha, hb⟩` · closes the goal `False` from `hn : ¬(A ∧ B)`, `ha : A` and `hb : B` -/
example (A B : Prop) (hn : ¬(A ∧ B)) (ha : A) (hb : B) : False := by
  exact hn ⟨ha, hb⟩

/-! ### R8. `omega` · closes a linear (in)equality over `ℕ`, or an equation in a concrete `Fin n`
It knows that `+` wraps around in `Fin n`. Anything else (`x t`) is an unknown. -/
example (a b c : ℕ) (h₁ : b ≥ a) (h₂ : c ≥ b) : c + 1 ≥ a := by
  omega

example (a b : Fin 2) : b = a ∨ b = a + 1 := by
  omega

/-! ## Times that exist, and cases -/

/-! ### R9. `refine ⟨a, ?_, ?_⟩` · goal: `∃ t' ≥ t, P t'` → `a ≥ t` and `P a` -/
example (P : ℕ → Prop) (t a : ℕ) (ha : a ≥ t) (hP : P a) : ∃ t' ≥ t, P t' := by
  refine ⟨a, ?_, ?_⟩
  · exact ha
  · exact hP

/-! ### R10. `rcases h with h | h` · goal → two goals, one with each side of `h : A ∨ B`
For three cases, `A ∨ B ∨ C`, write `rcases h with h | h | h`. -/
example (A B G : Prop) (h : A ∨ B) (ha : A → G) (hb : B → G) : G := by
  rcases h with h | h
  · exact ha h
  · exact hb h

/-! ### R11. `exact absurd h hn` · closes any goal from `h : A` and `hn : ¬A`
`a ≠ b` is `¬(a = b)`, so `h : a = b` and `hn : a ≠ b` work too. -/
example {α : Type} (a b : α) (G : Prop) (h : a = b) (hn : a ≠ b) : G := by
  exact absurd h hn

/-! ### R12. `obtain ⟨a, ha, h1⟩ := h t` · context gains a time `a`, `a ≥ t`, and what holds at `a`
Any theorem or hypothesis that ends in `∃ t' ≥ t, …` can stand after `:=`. -/
example (P : ℕ → Prop) (t : ℕ) (G : Prop) (h : ∀ t, ∃ t' ≥ t, P t')
    (next : ∀ a, a ≥ t → P a → G) : G := by
  obtain ⟨a, ha, h1⟩ := h t
  exact next a ha h1

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. The first time the door is open; before it, the door was closed: R1, R4, R6, R7
`simpa using hc` turns `hc : ¬d m = false` into `d m = true`. The exercise does not need it. -/
example (d : ℕ → Bool) (hd : Often d) : ∃ u, d u = true ∧ ∀ m < u, d m = false := by
  have h := hd 0
  obtain ⟨u, ⟨hu, hopen⟩, hmin⟩ : ∃ u, (u ≥ 0 ∧ d u = true) ∧ ∀ m < u, ¬(m ≥ 0 ∧ d m = true) :=
    ⟨Nat.find h, Nat.find_spec h, fun m hm => Nat.find_min h hm⟩
  refine ⟨u, hopen, ?_⟩
  intro m hm
  by_contra hc
  have hm' : d m = true := by simpa using hc
  exact hmin m hm ⟨by omega, hm'⟩

/-! ### W2. A battery only drains until it is next charged at time `u`: R5, R8
`x k` is the charge at time `k`. The bound `k ≤ u` is part of the statement, so `ih` has it too: `ih` is
usable only once you prove `k ≤ u`. -/
example (x : ℕ → ℕ) (s u : ℕ) (hx : ∀ k < u, x (k + 1) ≤ x k) : ∀ k ≥ s, k ≤ u → x k ≤ x s := by
  intro k hk
  induction k, hk using Nat.le_induction with | base => ?_ | succ k hk ih => ?_
  · intro _
    omega
  · intro hle
    have h1 : x (k + 1) ≤ x k := hx k (by omega)
    have h2 : x k ≤ x s := ih (by omega)
    omega

/-! ### W3. A counter that always goes up by one later goes up by two later: R12 twice, R9, R8 -/
example (x : ℕ → ℕ) (h : ∀ t, ∃ t' ≥ t, x t' = x t + 1) (t : ℕ) : ∃ t' ≥ t, x t' = x t + 2 := by
  obtain ⟨a, ha, h1⟩ := h t
  obtain ⟨b, hb, h2⟩ := h a
  refine ⟨b, ?_, ?_⟩
  · omega
  · rw [h2, h1]

/-! ### W4. On a ring of two, one of two known times fits: R8, R10, R9 -/
example (x : ℕ → Fin 2) (t a : ℕ) (ha : a ≥ t) (h1 : x a = x t + 1) (q : Fin 2) :
    ∃ t' ≥ t, x t' = q := by
  have hq : q = x t ∨ q = x t + 1 := by omega
  rcases hq with h | h
  · refine ⟨t, ?_, ?_⟩
    · omega
    · rw [h]
  · refine ⟨a, ?_, ?_⟩
    · exact ha
    · rw [h1, h]

end M223Guide
