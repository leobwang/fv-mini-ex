/- Guide for M359 (A two-level page table implements its map).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `k` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (a reversed index, a visit counter).
Assumed: Lean basics.
-/
import Mathlib.Logic.Function.Basic

namespace M359Guide

/-! # Part R · Reference entries -/

/-! ## Equations between indices -/

/-! ### R1. `simp only [Fin.ext_iff]` · goal: every `i = j` in `Fin n` → `↑i = ↑j` in `Nat` -/
example (n : Nat) (i j : Fin n) (P : Prop → Prop) (k : P (i.val = j.val)) : P (i = j) := by
  simp only [Fin.ext_iff]
  exact k

/-! ### R2. `simp only [f]` · goal: a defined name → its body, and `↑⟨m, _⟩` → `m`
`back i` is the index `i` of 8 counted from the other end. -/
def back (i : Fin 8) : Fin 8 := ⟨7 - i.val, by omega⟩
example (i : Fin 8) (P : Nat → Prop) (k : P (7 - i.val)) : P (back i) := by
  simp only [back]
  exact k

/-! ### R3. `omega` · closes linear facts about `Nat` and `Int`, with `/` and `%` by numerals -/
example (a b : Nat) (h : a / 10 = b) (k : a % 10 = 3) : a = 10 * b + 3 := by
  omega

/-! ## Functions and updates -/

/-! ### R4. `funext x` · goal: `f = g` → `f x = g x` for a new `x` -/
example (f g : Nat → Nat) (k : ∀ x, f x = g x) : f = g := by
  funext x
  exact k x

/-! ### R5. `simp only [Function.update_apply]` · goal: an updated function, applied → an `if` -/
example (f : Nat → Nat) (a v x : Nat) (P : Nat → Prop) (k : P (if x = a then v else f x)) :
    P (Function.update f a v x) := by
  simp only [Function.update_apply]
  exact k

/-! ### R6. `simp only [e]` for `e : p ↔ q` · goal: the condition `p` of an `if` → `q` -/
example (p q : Prop) [Decidable p] [Decidable q] (x y : Nat) (P : Nat → Prop) (e : p ↔ q)
    (k : P (if q then x else y)) : P (if p then x else y) := by
  simp only [e]
  exact k

/-! ## Definitions and case splits -/

/-! ### R7. `unfold f` · goal: a defined name → its body
`visits c u` is the number of visits of user `u`; `c u = none` means that `u` was never seen.
`visit c u` records one more visit. -/
def visits (c : Nat → Option Nat) (u : Nat) : Nat := (c u).getD 0

def visit (c : Nat → Option Nat) (u : Nat) : Nat → Option Nat :=
  match c u with
  | some n => Function.update c u (some (n + 1))
  | none => Function.update c u (some 1)

example (c : Nat → Option Nat) (u : Nat) (P : Nat → Prop) (k : P ((c u).getD 0)) :
    P (visits c u) := by
  unfold visits
  exact k

/-! ### R8. `cases h : e` · goal → one goal per constructor of `e`; context gains the equation `h`
`cases h : e with | none => … | some n => …` does the same and lets you name the value `n`. -/
example (g : Nat → Option Nat) (a : Nat) (P : Option Nat → Prop) (k1 : P none)
    (k2 : ∀ n, P (some n)) : P (g a) := by
  cases h : g a
  · exact k1
  · exact k2 _

/-! ### R9. `by_cases h : p` · goal → the same goal twice, with `h : p`, then with `h : ¬p` -/
example (p G : Prop) (k1 : p → G) (k2 : ¬p → G) : G := by
  by_cases h : p
  · exact k1 h
  · exact k2 h

/-! ## What `simp` does with the facts of a case -/

/-! ### R10. `simp only` · goal: a `match` on a known constructor → its branch -/
example (n : Nat) (P : Nat → Prop) (k : P (n + 1)) :
    P (match some n with | some m => m + 1 | none => 0) := by
  simp only
  exact k

/-! ### R11. `Option.bind_some`, `Option.bind_none` · goal: `o.bind g` with `o` known → `g a`, or `none` -/
example (a : Nat) (g : Nat → Option Nat) (P : Option Nat → Prop) (k : P (g a)) :
    P ((some a).bind g) := by
  rw [Option.bind_some]
  exact k
example (g : Nat → Option Nat) (P : Option Nat → Prop) (k : P none) :
    P ((none : Option Nat).bind g) := by
  rw [Option.bind_none]
  exact k

/-! ### R12. `simp [h]` for `h : ¬x = a` · goal: reads past an update at `a`, and decides an `if` on `x = a` -/
example (f : Nat → Nat) (a v x : Nat) (P : Nat → Prop) (h : ¬x = a) (k : P (f x)) :
    P (Function.update f a v x) := by
  simp [h]
  exact k
example (q : Prop) [Decidable q] (a x y z : Nat) (P : Nat → Prop) (h : ¬x = a) (k : P z) :
    P (if x = a ∧ q then y else z) := by
  simp [h]
  exact k

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. An equation in `Fin 8` as arithmetic: R1, R2, R3 -/
example (i j : Fin 8) : back i = j ↔ i.val + j.val = 7 := by
  simp only [Fin.ext_iff, back]
  omega

/-! ### W2. An update that first looks whether an entry exists: R4, R5, R7, R8, R9, then `simp` -/
example (c : Nat → Option Nat) (u : Nat) :
    visits (visit c u) = Function.update (visits c) u (visits c u + 1) := by
  funext x
  simp only [Function.update_apply]
  unfold visits visit
  cases h : c u with
  | none =>
    by_cases hx : x = u
    · simp only [hx, h]
      simp
    · simp [hx]
  | some n =>
    by_cases hx : x = u
    · simp [hx]
    · simp [hx]

/-! ### W3. Why `h :`: the split replaces `c u` in the goal, but `c x` turns into `c u` only later -/
example (c : Nat → Option Nat) (u x : Nat) (hx : x = u) :
    visits (visit c u) x = visits c x + 1 := by
  unfold visits visit
  cases h : c u <;> simp only [hx, Function.update_self]
  · simp [h]
  · simp [h]

end M359Guide
