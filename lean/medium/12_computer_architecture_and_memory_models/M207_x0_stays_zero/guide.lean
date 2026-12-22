/- Guide for M207 (x0 stays zero on every run).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (repeated doubling, and a machine
with four cells and the instructions `copy` and `inc`).
Assumed: Lean basics (E001–E033).
-/
import Mathlib.Logic.Function.Basic

namespace M207Guide

/-! A machine with four 4-bit cells. Cell 3 is read-only: `put` ignores writes to it. -/

inductive Op where
  | copy (dst src : Fin 4)
  | inc (dst : Fin 4)

structure Mach where
  pos : Nat
  cell : Fin 4 → BitVec 4

def put (c : Fin 4 → BitVec 4) (d : Fin 4) (v : BitVec 4) : Fin 4 → BitVec 4 :=
  if d = 3 then c else Function.update c d v

def act (o : Op) (m : Mach) : Mach :=
  match o with
  | .copy d s => ⟨m.pos + 1, put m.cell d (m.cell s)⟩
  | .inc d => ⟨m.pos + 1, put m.cell d (m.cell d + 1)⟩

def tick (code : List Op) (m : Mach) : Mach :=
  match code[m.pos]? with
  | none => m
  | some o => act o m

def go (code : List Op) : Nat → Mach → Mach
  | 0, m => m
  | n + 1, m => go code n (tick code m)

/-! # Part R · Reference entries -/

/-! ## Induction over the number of steps -/

/-! ### R1. `induction n generalizing a with` · goal → two goals; the second gains `ih : ∀ a, …`
Without `generalizing a`, `ih` would speak only about the one `a` you started with.
In the exercise, write the tactics of each case directly after its `=>`, in place of `?_`. -/
example {α : Type} (P : Nat → α → Prop) (f : α → α) (n : Nat) (a : α) (h0 : ∀ a, P 0 a)
    (hs : ∀ k a, P k (f a) → P (k + 1) a) : P n a := by
  induction n generalizing a with | zero => ?_ | succ k ih => ?_
  · exact h0 a
  · exact hs k a (ih (f a))

/-! ### R2. `Nat.zero_add` · `0 + n = n` · goal: drops the `0 +` -/
example (n : Nat) (P : Nat → Prop) (h : P n) : P (0 + n) := by
  rw [Nat.zero_add]
  exact h

/-! ### R3. `rw [go]` · goal: one call of a recursive definition → its matching clause
`rw` needs to see which clause matches: the step count must be written as `0` or as `… + 1`. -/
example (code : List Op) (m : Mach) (P : Mach → Prop) (h : P m) : P (go code 0 m) := by
  rw [go]
  exact h

example (code : List Op) (k : Nat) (m : Mach) (P : Mach → Prop) (h : P (go code k (tick code m))) :
    P (go code (k + 1) m) := by
  rw [go]
  exact h

/-! ### R4. `Nat.add_right_comm` · `a + b + c = a + c + b` · goal: swaps the last two summands -/
example (a b c : Nat) (P : Nat → Prop) (h : P (a + c + b)) : P (a + b + c) := by
  rw [Nat.add_right_comm]
  exact h

/-! ### R5. `rw [ih]` with `ih : ∀ a, f a = g a` · goal: `rw` picks the `a` that occurs in the goal -/
example {α β : Type} (f g : α → β) (b : α) (P : β → Prop) (ih : ∀ a, f a = g a) (h : P (g b)) :
    P (f b) := by
  rw [ih]
  exact h

/-! ## Case splits -/

/-! ### R6. `unfold f` · goal: a call of `f` → its body, with the `if` or `match` visible -/
example (c : Fin 4 → BitVec 4) (d : Fin 4) (v : BitVec 4) (P : (Fin 4 → BitVec 4) → Prop)
    (h : P (if d = 3 then c else Function.update c d v)) : P (put c d v) := by
  unfold put
  exact h

/-! ### R7. `split` on an `if`, then `rename_i hq` · goal → two goals; each gains the condition
The new hypothesis has no usable name (`h✝`). `rename_i hq` names it. -/
example {α : Type} (q : Prop) [Decidable q] (x y : α) (P : α → Prop) (hx : q → P x)
    (hy : ¬q → P y) : P (if q then x else y) := by
  split
  rename_i hq
  exact hx hq
  rename_i hq
  exact hy hq

/-! ### R8. `Function.update_of_ne (Ne.symm h)` · goal: read a function at an index not updated
The lemma wants read ≠ written, `j ≠ i`. `Ne.symm` turns `h : ¬i = j` around. -/
example {α β : Type} [DecidableEq α] (f : α → β) (i j : α) (v : β) (P : β → Prop) (h : ¬i = j)
    (g : P (f j)) : P (Function.update f i v j) := by
  rw [Function.update_of_ne (Ne.symm h)]
  exact g

/-! ### R9. `split` on a `match`, then `rename_i x hx` · goal → one goal per branch
In the `some` branch, `x` is the value found and `hx` says where it was found. -/
example {α β : Type} (l : List α) (i : Nat) (b : β) (f : α → β) (P : β → Prop) (h0 : P b)
    (h1 : ∀ x, l[i]? = some x → P (f x)) : P (match l[i]? with | none => b | some x => f x) := by
  split
  exact h0
  rename_i x hx
  exact h1 x hx

/-! ### R10. `cases o with` · goal → one goal per constructor of `o` -/
example (P : Op → Prop) (o : Op) (hc : ∀ d s, P (.copy d s)) (hi : ∀ d, P (.inc d)) : P o := by
  cases o with | copy d s => ?_ | inc d => ?_
  · exact hc d s
  · exact hi d

/-! ### R11. `simp only [act]` · goal: executing a known instruction → the new state -/
example (d s : Fin 4) (m : Mach) (P : Mach → Prop) (h : P ⟨m.pos + 1, put m.cell d (m.cell s)⟩) :
    P (act (.copy d s) m) := by
  simp only [act]
  exact h

/-! ## Using the hypotheses -/

/-! ### R12. `h₁.trans h₂` · from `a = b` and `b = c`, a proof of `a = c` · here: context gains `h` -/
example {α : Type} (a b c : α) (G : Prop) (h₁ : a = b) (h₂ : b = c) (g : a = c → G) : G := by
  have h : a = c := h₁.trans h₂
  exact g h

/-! ### R13. `exact ih _ h` · closes the goal; Lean reads the state `_` off the goal
`refine ih _ ?_` does the same, but leaves the condition as the next goal. -/
example {α : Type} (Q R : α → Prop) (b : α) (ih : ∀ a, Q a → R a) (h : Q b) : R b := by
  refine ih _ ?_
  exact h

example {α : Type} (Q R : α → Prop) (b : α) (ih : ∀ a, Q a → R a) (h : Q b) : R b := by
  exact ih _ h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-- Double `a`, `n` times. Like `go`, it changes its argument and then recurses. -/
def dbl : Nat → Nat → Nat
  | 0, a => a
  | n + 1, a => dbl n (2 * a)

/-! ### W1. Induction with a changing argument: R1, R3 twice, R5 -/
example (n a : Nat) : dbl n (2 * a) = 2 * dbl n a := by
  induction n generalizing a with | zero => ?_ | succ k ih => ?_
  · rw [dbl, dbl]
  rw [dbl]
  rw [dbl]
  rw [ih]

/-! ### W2. A fact kept by every run: first one step, then induction
One step (R6, R9, R10, R11): the position never moves back. In the exercise this is a `have`. -/
theorem tick_pos (code : List Op) (m : Mach) : m.pos ≤ (tick code m).pos := by
  unfold tick
  split
  · exact Nat.le_refl m.pos
  rename_i o ho
  cases o with | copy d s => ?_ | inc d => ?_
  · simp only [act]
    exact Nat.le_add_right m.pos 1
  simp only [act]
  exact Nat.le_add_right m.pos 1

/-! All steps (R1, R3, R13): so a lower bound `b` on the position holds forever. -/
example (code : List Op) (n b : Nat) (m : Mach) (h : b ≤ m.pos) : b ≤ (go code n m).pos := by
  induction n generalizing m with | zero => ?_ | succ k ih => ?_
  · rw [go]
    exact h
  rw [go]
  exact ih _ (Nat.le_trans h (tick_pos code m))

end M207Guide
