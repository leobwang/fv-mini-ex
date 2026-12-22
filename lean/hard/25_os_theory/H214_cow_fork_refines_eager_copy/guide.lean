/- Guide for H214 (Copy-on-write fork refines eager copying).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `k` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on an object that is NOT the exercise's, a tally of button presses.
Assumed: Lean basics.
-/
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Int.Notation
import Mathlib.Data.Nat.Notation
import Mathlib.Logic.Function.Basic

namespace H214Guide

/-- A tally counts presses of a button: full bundles of five, and single strokes. -/
structure Tally where
  fives : ℕ
  ones : ℕ

/-- One more press. The fifth stroke closes a bundle. -/
def press (t : Tally) : Tally :=
  if t.ones < 4 then { t with ones := t.ones + 1 } else ⟨t.fives + 1, 0⟩

/-- `n` more presses. -/
def presses (t : Tally) : ℕ → Tally
  | 0 => t
  | n + 1 => presses (press t) n

/-- The number that a tally stands for. -/
def count (t : Tally) : ℕ := 5 * t.fives + t.ones

/-- A key of a small calculator: add `n`, or clear the display. -/
inductive Key
  | add (n : ℕ)
  | clear

/-! # Part R · Reference entries -/

/-! ## Tables and updates -/

/-! ### R1. `by_cases h : p` · goal → the same goal twice, with `h : p`, then with `h : ¬p` -/
example (p G : Prop) (k1 : p → G) (k2 : ¬p → G) : G := by
  by_cases h : p
  · exact k1 h
  · exact k2 h

/-! ### R2. `subst h` for `h : x = a` · context and goal: `a` disappears, `x` takes its place -/
example (x a : ℕ) (P : ℕ → Prop) (h : x = a) (k : P x) : P a := by
  subst h
  exact k

/-! ### R3. `Function.update_self`, `Function.update_of_ne` · goal: a read at the updated place → the new
value; a read at another place → the old function
The second one needs a proof of `x ≠ a`: first the place that is read, then the place that is written. -/
example {A C : Type} [DecidableEq A] (f : A → C) (a : A) (y : C) (P : C → Prop) (k : P y) :
    P (Function.update f a y a) := by
  rw [Function.update_self]
  exact k
example {A C : Type} [DecidableEq A] (f : A → C) (a x : A) (y : C) (P : C → Prop) (h : x ≠ a)
    (k : P (f x)) : P (Function.update f a y x) := by
  rw [Function.update_of_ne h]
  exact k

/-! ### R4. `simp only [e, …]` · goal: rewrites with every `e`; a definition becomes its body, and
`Function.update_apply` turns a read into an `if` -/
example (t : Tally) (P : ℕ → Prop) (k : P (5 * t.fives + t.ones)) : P (count t) := by
  simp only [count]
  exact k
example {A C : Type} [DecidableEq A] (f : A → C) (a x : A) (y : C) (P : C → Prop)
    (k : P (if x = a then y else f x)) : P (Function.update f a y x) := by
  simp only [Function.update_apply]
  exact k

/-! ### R5. `if_pos`, `if_neg` · goal: an `if` with a known condition → its branch -/
example {C : Type} (p : Prop) [Decidable p] (x y : C) (P : C → Prop) (h : p) (k : P x) :
    P (if p then x else y) := by
  rw [if_pos h]
  exact k
example {C : Type} (p : Prop) [Decidable p] (x y : C) (P : C → Prop) (h : ¬p) (k : P y) :
    P (if p then x else y) := by
  rw [if_neg h]
  exact k

/-! ## Unfolding and splitting -/

/-! ### R6. `funext x y` · goal: `f = g` → `f x y = g x y` for new `x`, `y` -/
example {A B C : Type} (f g : A → B → C) (k : ∀ x y, f x y = g x y) : f = g := by
  funext x y
  exact k x y

/-! ### R7. `unfold f` · goal: every `f …` → its body; `rw [f]` · goal: only the first `f …`, read from
outside to inside. Both take `at e` for a hypothesis `e`. -/
example (t : Tally) (P : ℕ → Prop) (k : P (5 * t.fives + t.ones)) : P (count t) := by
  unfold count
  exact k
example (t : Tally) (P : Tally → Prop)
    (k : P (if (press t).ones < 4 then { press t with ones := (press t).ones + 1 }
      else ⟨(press t).fives + 1, 0⟩)) : P (press (press t)) := by
  rw [press]
  exact k

/-! ### R8. `split_ifs with h` · goal → one goal per branch of its `if`, with the condition named `h`
With several `if`s, give one name per split. `split_ifs at e with h` splits the `if`s in `e`. -/
example {C : Type} (p : Prop) [Decidable p] (x y : C) (P : C → Prop) (k1 : p → P x) (k2 : ¬p → P y) :
    P (if p then x else y) := by
  split_ifs with h
  · exact k1 h
  · exact k2 h

/-! ### R9. `dsimp only` · goal: the field of a structure that is written out → its value -/
example (t : Tally) (n : ℕ) (P : ℕ → Prop) (k : P n) : P ({ t with ones := n } : Tally).ones := by
  dsimp only
  exact k

/-! ## Using the facts of a case -/

/-! ### R10. `Nat.ne_of_lt` · `a < b → a ≠ b`; a term, given to a lemma that wants `a ≠ b` -/
example (a b : ℕ) (h : a < b) : a ≠ b := by
  exact Nat.ne_of_lt h

/-! ### R11. `obtain ⟨rfl, rfl⟩ := h` for `h : x = a ∧ y = b` · context: takes `h` apart and
substitutes both equations (R2) -/
example (x a y b : ℕ) (P : ℕ → ℕ → Prop) (h : x = a ∧ y = b) (k : P x y) : P a b := by
  obtain ⟨rfl, rfl⟩ := h
  exact k

/-! ### R12. `fun e => h ⟨x, hx, e⟩` for `h : ¬∃ …` · proves `¬r x`: with `e : r x`, the witness `x` would
contradict `h`. A statement `a ≠ b` is `a = b → False`, so the same term proves it. -/
example (q r : ℕ → Prop) (G : Prop) (h : ¬∃ x, q x ∧ r x) (x : ℕ) (hx : q x) (k : ¬r x → G) : G := by
  have hn : ¬r x := fun e => h ⟨x, hx, e⟩
  exact k hn

/-! ### R13. `cases o with` · goal → one goal per constructor, with names for its arguments
`=> ?_` leaves the goal of that case for the lines below; `=> tac` proves it on the spot. -/
example (o : Key) (P : Key → Prop) (k1 : ∀ n, P (.add n)) (k2 : P .clear) : P o := by
  cases o with
  | add n => ?_
  | clear => ?_
  · exact k1 n
  · exact k2

/-! ### R14. `omega` · closes linear facts about `ℕ` and `ℤ` from the hypotheses -/
example (a b : ℕ) (h : a < b) : a < b + 1 := by
  omega

/-! ## Runs and reachable states -/

/-! ### R15. `induction l generalizing b with` · goal → a goal for `[]` and one for `a :: l`; in the second,
`ih` holds for every `b`, not only for the one in the goal
`step b a` is any function that changes `b`. -/
example {A B : Type} (step : B → A → B) (Q : B → List A → Prop) (k0 : ∀ b, Q b [])
    (k1 : ∀ b a l, Q (step b a) l → Q b (a :: l)) (l : List A) (b : B) : Q b l := by
  induction l generalizing b with
  | nil => ?_
  | cons a l ih => ?_
  · exact k0 b
  apply k1
  exact ih (step b a)

/-! ### R16. `generalize e = x at h ⊢` · context and goal: the term `e` → a new variable `x` -/
example (f : ℕ → ℕ) (n : ℕ) (Q P : ℕ → Prop) (h : Q (f n)) (k : ∀ x, Q x → P x) : P (f n) := by
  generalize f n = x at h ⊢
  exact k x h

/-! ### R17. `rintro ⟨x, hx, e⟩` · goal: `¬∃ x, q x ∧ r x` → `False`; the context gains the witness -/
example (q r : ℕ → Prop) (k : ∀ x, q x → r x → False) : ¬∃ x, q x ∧ r x := by
  rintro ⟨x, hx, e⟩
  exact k x hx e

/-! # Part W · Worked combinations (a tally, not the exercise's kernel) -/

/-! ### W1. One step keeps a bound: R4, R8, R14 -/
theorem press_ones (t : Tally) (h : t.ones ≤ 4) : (press t).ones ≤ 4 := by
  simp only [press]
  split_ifs with h1
  all_goals dsimp only
  · omega
  · omega

/-! ### W2. One step, seen as a number. Without the bound this is false: 9 strokes become one bundle. -/
theorem count_press (t : Tally) (h : t.ones ≤ 4) : count (press t) = count t + 1 := by
  unfold count press
  split_ifs with h1
  all_goals dsimp only
  · omega
  · omega

/-! ### W3. A whole run: from any tally with the bound, not only from the empty one. R15 on a number -/
theorem count_presses (n : ℕ) (t : Tally) (h : t.ones ≤ 4) :
    count (presses t n) = count t + n ∧ (presses t n).ones ≤ 4 := by
  induction n generalizing t with
  | zero => ?_
  | succ n ih => ?_
  · exact ⟨rfl, h⟩
  have hs := count_press t h
  have h1 := ih (press t) (press_ones t h)
  simp only [presses]
  rw [hs] at h1
  exact ⟨by omega, h1.2⟩

example (n : ℕ) : count (presses ⟨0, 0⟩ n) = n := by
  have h0 : (⟨0, 0⟩ : Tally).ones ≤ 4 := by decide
  have h1 := (count_presses n ⟨0, 0⟩ h0).1
  rw [h1]
  exact Nat.zero_add n

/-! ### W4. Nothing of this kind exists: R16, R17, then R7, R8 and R9 in the hypothesis `e` -/
example (n : ℕ) : ¬∃ k, (press (presses ⟨0, 0⟩ n)).ones = k + 5 := by
  have h := (count_presses n ⟨0, 0⟩ (by decide)).2
  generalize presses ⟨0, 0⟩ n = t at h ⊢
  rintro ⟨k, e⟩
  unfold press at e
  split_ifs at e with h1
  all_goals dsimp only at e  -- the second goal is closed here: `e` became `0 = k + 5`, which is false
  omega

end H214Guide
