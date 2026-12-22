/- Guide for M230 (Updating routes destination-first keeps every packet delivered).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`Q` stands for "what you want to know about `x`", and `P` for "the rest of your goal": the step changes
only the part shown inside `P (…)`. A hypothesis `h` in an entry is only there to finish the example.
Part W: worked combinations on objects that are NOT the exercise's (two jugs, and adding 2).
Assumed: Lean basics.
-/
import Mathlib

namespace M230Guide

/-- Toy property: repeating `f` leads from every start to `a`. -/
def AllReach {α : Type} (a : α) (f : α → α) : Prop := ∀ x, ∃ k : ℕ, f^[k] x = a

/-- Toy definition by `if`: numbers above 10 are cut to 10. -/
def cap (n : ℕ) : ℕ := if n ≤ 10 then n else 10

/-- Toy finite check: `f` moves every element except `a`. -/
def Moves (a : Fin 3) (f : Fin 3 → Fin 3) : Prop := ∀ x, x ≠ a → f x ≠ x

/-- Toy step: two jugs hold `p.1` and `p.2` cups. Take a cup from the first, or from the second
once the first is empty. -/
def pour (p : ℕ × ℕ) : ℕ × ℕ := if p.1 = 0 then (0, p.2 - 1) else (p.1 - 1, p.2)

/-- The number of cups left. It is the rank for `pour`. -/
def cups (p : ℕ × ℕ) : ℕ := p.1 + p.2

theorem cups_pour (p : ℕ × ℕ) (h : p ≠ (0, 0)) : cups (pour p) < cups p := by
  obtain ⟨a, b⟩ := p
  simp only [ne_eq, Prod.mk.injEq] at h
  simp only [cups, pour]
  split_ifs <;> simp only <;> omega

/-- Toy step for a function that misses its goal. -/
def add2 (n : ℕ) : ℕ := n + 2

/-! # Part R · Reference entries -/

/-! ## Induction on a rank -/

/-! ### R1. `intro x` · goal: `∀ x, …` → context gains `x`; also when a definition hides the `∀` -/
example {α : Type} (a : α) (f : α → α) (h : ∀ x, ∃ k : ℕ, f^[k] x = a) : AllReach a f := by
  intro x
  exact h x

/-! ### R2. `induction hr : r x using Nat.strong_induction_on generalizing x with` · context: gains `ih`
Strong induction on the number `r x`. `ih` covers every `x` with a smaller `r x`. The one alternative
is `| _ n ih => …`; `?_` there only leaves the goal open for the next line. -/
example {α : Type} (r : α → ℕ) (Q : α → Prop) (g : ∀ x, (∀ y, r y < r x → Q y) → Q x) (x : α) :
    Q x := by
  induction hr : r x using Nat.strong_induction_on generalizing x with
  | _ n ih => ?_
  exact g x fun y hy => ih (r y) (hr ▸ hy) y rfl

/-! ### R3. `subst hr` · context: `hr : r x = n` is used up, and `n` becomes `r x` everywhere -/
example {α : Type} (r : α → ℕ) (Q : α → Prop) (x : α) (n : ℕ) (ih : ∀ m < n, ∀ y, r y = m → Q y)
    (g : (∀ m < r x, ∀ y, r y = m → Q y) → Q x) (hr : r x = n) : Q x := by
  subst hr
  exact g ih

/-! ### R4. `by_cases hd : x = a` · goal → two goals, one with `hd : x = a`, one with `hd : ¬x = a`
`¬x = a` and `x ≠ a` are the same statement. Any proposition can stand in place of `x = a`. -/
example {α : Type} (a x : α) (Q : α → Prop) (g : x = a → Q x) (g' : x ≠ a → Q x) : Q x := by
  by_cases hd : x = a
  · exact g hd
  · exact g' hd

/-! ### R5. `exact ⟨0, hd⟩` · closes "some number of steps leads to `a`" when `x` is `a` already
`f^[0] x` is `x` by computation. -/
example {α : Type} (a x : α) (f : α → α) (hd : x = a) : ∃ k : ℕ, f^[k] x = a := by
  exact ⟨0, hd⟩

/-! ### R6. `have hc : D x = … := if_pos h` · context: the value of a definition by `if`
`if_pos` takes a proof of the condition, `if_neg` a proof of its negation. -/
example (n : ℕ) (P : ℕ → Prop) (h : n ≤ 10) (g : cap n = n → P (cap n)) : P (cap n) := by
  have hc : cap n = n := if_pos h
  exact g hc

example (n : ℕ) (P : ℕ → Prop) (h : ¬n ≤ 10) (g : cap n = 10 → P (cap n)) : P (cap n) := by
  have hc : cap n = 10 := if_neg h
  exact g hc

/-! ### R7. `rcases hu x hx with h | h` · goal → one goal per side of the `∨`
`hu x hx` applies the "for every" fact to `x` and to the proof of its premise. -/
example {α : Type} (A B C : α → Prop) (x : α) (G : Prop) (g : B x → G) (g' : C x → G)
    (hu : ∀ y, A y → B y ∨ C y) (hx : A x) : G := by
  rcases hu x hx with h | h
  · exact g h
  · exact g' h

/-! ### R8. `have hy := ih (r y) hlt y rfl` · context: the induction hypothesis of R3 for one `y`
`hlt` proves that the rank is smaller. `rfl` proves `r y = r y`. -/
example {α : Type} (r : α → ℕ) (Q : α → Prop) (x y : α) (G : Prop) (g : Q y → G)
    (ih : ∀ m < r x, ∀ z, r z = m → Q z) (hlt : r y < r x) : G := by
  have hy := ih (r y) hlt y rfl
  exact g hy

/-! ## Counting steps -/

/-! ### R9. `obtain ⟨k, hk⟩ := h` · context: `h : ∃ k, …` → a number `k` and its property `hk` -/
example {α : Type} (a x : α) (f : α → α) (G : Prop) (g : ∀ k : ℕ, f^[k] x = a → G)
    (h : ∃ k : ℕ, f^[k] x = a) : G := by
  obtain ⟨k, hk⟩ := h
  exact g k hk

/-! ### R10. `refine ⟨k + 1, ?_⟩` · goal: `∃ k, …` → the statement for the number you give -/
example {α : Type} (a x : α) (f : α → α) (k : ℕ) (h : f^[k + 1] x = a) :
    ∃ j : ℕ, f^[j] x = a := by
  refine ⟨k + 1, ?_⟩
  exact h

/-! ### R11. `rw [Function.iterate_succ_apply]` · goal: split off the FIRST step
The lemma is `f^[k + 1] x = f^[k] (f x)`. -/
example {α : Type} (f : α → α) (x : α) (k : ℕ) (P : α → Prop) (h : P (f^[k] (f x))) :
    P (f^[k + 1] x) := by
  rw [Function.iterate_succ_apply]
  exact h

/-! ## A concrete counterexample -/

/-! ### R12. `refine ⟨![1, 2, 2], ?_, ?_⟩` · goal: `∃ f, …` → one goal per `?_`
`![1, 2, 2]` is the function on `Fin 3 = {0, 1, 2}` with these three values. -/
example (A B : (Fin 3 → Fin 3) → Prop) (ha : A ![1, 2, 2]) (hb : B ![1, 2, 2]) :
    ∃ f, A f ∧ B f := by
  refine ⟨![1, 2, 2], ?_, ?_⟩
  · exact ha
  · exact hb

/-! ### R13. `unfold D`, then `decide` · goal: the name `D` → its body; then closed by checking all cases -/
example : Moves 1 ![2, 1, 0] := by
  unfold Moves
  decide

/-! ### R14. `intro h` on a negation · goal: `¬A` → context gains `h : A`, goal is `False` -/
example (A : Prop) (g : A → False) : ¬A := by
  intro h
  exact g h

/-! ### R15. `induction k with` · goal → one goal for `0`, one for `k + 1` with `ih` for `k`
The alternatives are `| zero => …` and `| succ k ih => …`. -/
example (Q : ℕ → Prop) (h0 : Q 0) (h1 : ∀ k, Q k → Q (k + 1)) (k : ℕ) : Q k := by
  induction k with
  | zero => ?_
  | succ k ih => ?_
  · exact h0
  · exact h1 k ih

/-! ### R16. `rw [Function.iterate_succ_apply']` · goal: split off the LAST step
The lemma, with a prime, is `f^[k + 1] x = f (f^[k] x)`. -/
example {α : Type} (f : α → α) (x : α) (k : ℕ) (P : α → Prop) (h : P (f (f^[k] x))) :
    P (f^[k + 1] x) := by
  rw [Function.iterate_succ_apply']
  exact h

/-! ### R17. `decide` · closes an `∨` of equations between concrete values
It computes both sides, through the definition of `cap`. After a case split, `t <;> decide` runs it on
every goal that `t` leaves. -/
example : cap 12 = 10 ∨ cap 12 = 11 := by
  decide

example (x : ℕ) (h : x = 3 ∨ x = 12) : cap x = 3 ∨ cap x = 10 := by
  rcases h with h0 | h0 <;> rw [h0]
  · decide
  · decide

/-! ### R18. `rw [h0] at hk`, then `exact absurd hk (by decide)` · context, then closes any goal
`hk` turns into a false equation between numerals, and `decide` proves its negation. -/
example (x : Fin 4) (G : Prop) (h0 : x = 1) (hk : x = 3) : G := by
  rw [h0] at hk
  exact absurd hk (by decide)

/-! # Part W · Worked combinations -/

/-! ### W1. One induction on a rank: from any two jugs, `pour` leads to `(0, 0)` (R1–R5, R8–R11) -/
example : AllReach (0, 0) pour := by
  intro p
  induction hr : cups p using Nat.strong_induction_on generalizing p with
  | _ n ih => ?_
  subst hr
  by_cases hd : p = (0, 0)
  · exact ⟨0, hd⟩
  obtain ⟨k, hk⟩ := ih (cups (pour p)) (cups_pour p hd) (pour p) rfl
  refine ⟨k + 1, ?_⟩
  rw [Function.iterate_succ_apply]
  exact hk

/-! ### W2. A goal that is never reached: adding 2 keeps an odd number odd (R14–R16, R9, R18) -/
example (k : ℕ) (ih : add2^[k] 1 % 2 = 1) : add2^[k + 1] 1 % 2 = 1 := by
  rw [Function.iterate_succ_apply']
  unfold add2 at ih ⊢
  omega

example (hodd : ∀ k : ℕ, add2^[k] 1 % 2 = 1) : ¬AllReach 4 add2 := by
  intro h
  obtain ⟨k, hk⟩ := h 1
  have h0 := hodd k
  rw [hk] at h0
  exact absurd h0 (by decide)

end M230Guide
