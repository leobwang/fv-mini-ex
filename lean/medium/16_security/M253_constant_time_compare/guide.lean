/- Guide for M253 (Constant-time byte comparison).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
The entries work on toy objects (a two-list loop `dot` with a sum `s` and a clock `t`, a one-list
clock `ticks`, and `zeros` on `BitVec 4` words), NOT on the exercise's `earlyEq`, `ctLoop` and
`ctEq`; every tactic behaves the same way on both.
Part W: worked combinations on the toy objects.
Assumed: Lean basics (E001–E033) and E149 (`BitVec`, `^^^`). Core Lean only.
-/

namespace M253Guide

/-! ## Toy objects used by the entries (not the exercise's) -/

/-- Walk two lists in step: add `x * y` to the sum `s` and 2 ticks to the clock `t` per pair. -/
def dot : List Nat → List Nat → Nat → Nat → Nat × Nat
  | x :: xs, y :: ys, s, t => dot xs ys (s + x * y) (t + 2)
  | [], _, s, t => (s, t)
  | _ :: _, [], s, t => (s, t)

/-- One list, 2 ticks per element, starting from the clock `t`. -/
def ticks : List Nat → Nat → Nat
  | _ :: xs, t => ticks xs (t + 2)
  | [], t => t

/-- How many leading words of a list are zero. -/
def zeros : List (BitVec 4) → Nat
  | x :: xs => if x = 0#4 then zeros xs + 1 else 0
  | [] => 0

/-! # Part R · Reference entries -/

/-! ## Concrete inputs -/

/-! ### R1. `decide` · closes a goal about recursive functions on concrete lists of words
Lean runs `zeros` on the given lists and checks the `=`, `≠` and `∧`. Numerals in a list of
`BitVec 4` are words: `[0, 5]` is `[0#4, 5#4]`. -/
example : zeros [0, 5] = zeros [0, 9] ∧ zeros [0, 0] ≠ zeros [3, 0] := by
  decide

/-! ## Induction with a changing accumulator -/

/-! ### R2. `induction a generalizing b s t with` · goal list, one per constructor of `a`
`generalizing` makes the IH hold for EVERY `b`, `s`, `t`, not just the ones in the goal; the
hypothesis `h` about `b` rides along as a premise. Without it the IH is about the original `s`, `t`
only, and the recursive call (which changes them) cannot use it. -/
example (Q : List Nat → List Nat → Nat → Nat → Prop) (hQ : ∀ a b s t, Q a b s t)
    (a b : List Nat) (s t : Nat) (h : a.length = b.length) : Q a b s t := by
  induction a generalizing b s t with
  | nil => ?_
  | cons x xs ih => ?_
  all_goals exact hQ _ _ _ _

/-! ### R3. `cases b with` · goal list: `b = []` and `b = y :: ys` -/
example (Q : List Nat → Prop) (hQ : ∀ b, Q b) (b : List Nat) : Q b := by
  cases b with
  | nil => ?_
  | cons y ys => ?_
  all_goals exact hQ _

/-! ### R4. `simp at h` · closes the goal when `h` is an impossible length equation
`simp` computes both lengths and turns `h` into `False`, which closes any goal. -/
example (x : Nat) (xs : List Nat) (G : Prop) (h : (x :: xs).length = ([] : List Nat).length) : G := by
  simp at h

/-! ### R5. `simp at h` · context: `(x :: xs).length = (y :: ys).length` → `xs.length = ys.length` -/
example (x y : Nat) (xs ys : List Nat) (G : Prop) (h : (x :: xs).length = (y :: ys).length)
    (k : xs.length = ys.length → G) : G := by
  simp at h
  exact k h

/-! ### R6. `simp only [f]` · goal: `f` on a constructor → that arm of `f`
Here one step of the loop. On a non-recursive `f` it unfolds the body, and it also computes
`(u, v).2` to `v`. -/
example (x y : Nat) (xs ys : List Nat) (s t : Nat) (P : Nat × Nat → Prop)
    (k : P (dot xs ys (s + x * y) (t + 2))) : P (dot (x :: xs) (y :: ys) s t) := by
  simp only [dot]
  exact k

/-! ### R7. `rw [ih ys _ _ h]` · goal: rewrite with a generalized IH
`ih : ∀ b s t, xs.length = b.length → …` is fed `b := ys`, its premise `h`, and `_` for `s`, `t`:
`rw` reads them off the goal (here `s + x * y` and `t + 2`). A proved lemma is used the same way. -/
example (x y : Nat) (xs ys : List Nat) (s t : Nat) (P : Nat → Prop)
    (ih : ∀ (b : List Nat) (s t : Nat), xs.length = b.length → (dot xs b s t).2 = t + 2 * xs.length)
    (h : xs.length = ys.length) (k : P (t + 2 + 2 * xs.length)) :
    P (dot xs ys (s + x * y) (t + 2)).2 := by
  rw [ih ys _ _ h]
  exact k

/-! ## Arithmetic on lengths -/

/-! ### R8. `rw [List.length_cons]` · goal: `(x :: xs).length` → `xs.length + 1` -/
example (x : Nat) (xs : List Nat) (P : Nat → Prop) (k : P (xs.length + 1)) :
    P (x :: xs).length := by
  rw [List.length_cons]
  exact k

/-! ### R9. `omega` · closes linear arithmetic over `Nat` and `Int`
`+`, `-`, `*` by a numeral, `≤`, `<`, `=`. Anything else (`xs.length`, `f x`) is an unknown number. -/
example (t n : Nat) : t + 2 + 2 * n = t + 2 * (n + 1) := by
  omega

/-! ## Words that are zero -/

/-! ### R10. `rw [BitVec.or_eq_zero_iff]` · goal: `u ||| v = 0#w` → `u = 0#w ∧ v = 0#w` -/
example {w : Nat} (u v : BitVec w) (P : Prop → Prop) (k : P (u = 0#w ∧ v = 0#w)) :
    P (u ||| v = 0#w) := by
  rw [BitVec.or_eq_zero_iff]
  exact k

/-! ### R11. `rw [BitVec.xor_eq_zero_iff]` · goal: `u ^^^ v = 0#w` → `u = v` -/
example {w : Nat} (u v : BitVec w) (P : Prop → Prop) (k : P (u = v)) : P (u ^^^ v = 0#w) := by
  rw [BitVec.xor_eq_zero_iff]
  exact k

/-! ## Equations between lists and `∧` -/

/-! ### R12. `rw [List.cons_eq_cons]` · goal: `x :: xs = y :: ys` → `x = y ∧ xs = ys` -/
example (x y : Nat) (xs ys : List Nat) (P : Prop → Prop) (k : P (x = y ∧ xs = ys)) :
    P (x :: xs = y :: ys) := by
  rw [List.cons_eq_cons]
  exact k

/-! ### R13. `rw [and_assoc]` · goal: `(A ∧ B) ∧ C` → `A ∧ B ∧ C`
`rw` rewrites the first match. If the goal then reads `X ↔ X`, `rw` closes it by itself. -/
example (A B C : Prop) (P : Prop → Prop) (k : P (A ∧ B ∧ C)) : P ((A ∧ B) ∧ C) := by
  rw [and_assoc]
  exact k

/-! ## From `Bool` to `Prop` -/

/-! ### R14. `rw [Bool.eq_iff_iff]` · goal: `p = q` on `Bool` → `p = true ↔ q = true` -/
example (p q : Bool) (k : p = true ↔ q = true) : p = q := by
  rw [Bool.eq_iff_iff]
  exact k

/-! ### R15. `rw [beq_iff_eq, decide_eq_true_iff]` · goal: `(n == m) = true` → `n = m` and
`decide Q = true` → `Q`
`n == m` is the `Bool` test, `n = m` the `Prop`; `decide Q` is the `Bool` that is `true` iff `Q`. -/
example (n m : Nat) (Q : Prop) [Decidable Q] (k : n = m ↔ Q) :
    (n == m) = true ↔ decide Q = true := by
  rw [beq_iff_eq, decide_eq_true_iff]
  exact k

/-! # Part W · Worked combinations on the toy objects (not the exercise's) -/

/-! ### W1. A one-list clock, `t` generalized: R2, then R6, R7, R8, R9 -/
example (l : List Nat) (t : Nat) : ticks l t = t + 2 * l.length := by
  induction l generalizing t with
  | nil => simp [ticks]
  | cons x xs ih =>
    simp only [ticks]
    rw [ih _]
    rw [List.length_cons]
    omega

/-! ### W2. Two lists that cannot both be empty: R3 on the second list, then R4 or R5 -/
example (x : Nat) (xs b : List Nat) (h : (x :: xs).length = b.length) :
    ∃ y ys, b = y :: ys ∧ xs.length = ys.length := by
  cases b with
  | nil => simp at h
  | cons y ys =>
    simp at h
    exact ⟨y, ys, rfl, h⟩

/-! ### W3. A `Bool` test against a `decide`: R14 → R15 -/
example (n m : Nat) (h : n = 0 ↔ m = 0) : (n == 0) = decide (m = 0) := by
  rw [Bool.eq_iff_iff]
  rw [beq_iff_eq, decide_eq_true_iff]
  exact h

end M253Guide
