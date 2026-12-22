/- Guide for E133 (Running the tiny ISA: XOR swap and aliasing).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (a machine with four cells and
the instructions `copy` and `inc`).
Assumed: Lean basics (E001–E033).
-/
import Mathlib.Logic.Function.Basic

namespace E133Guide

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

/-! ## Running a program -/

/-! ### R1. `simp only [go]` · goal: a concrete number of steps → that many nested single steps -/
example (code : List Op) (m : Mach) (P : Mach → Prop) (h : P (tick code (tick code m))) :
    P (go code 2 m) := by
  simp only [go]
  exact h

/-! ### R2. `simp [tick]` · goal: one step → the instruction at the current position, executed
`simp` looks up `[o₀, o₁][1]?` by itself, finds `some o₁`, and picks that branch of the `match`. -/
example (o₀ o₁ : Op) (c : Fin 4 → BitVec 4) (P : Mach → Prop) (h : P (act o₁ ⟨1, c⟩)) :
    P (tick [o₀, o₁] ⟨1, c⟩) := by
  simp [tick]
  exact h

/-! ### R3. `simp only [act]` · goal: executing a known instruction → the new state -/
example (d s : Fin 4) (c : Fin 4 → BitVec 4) (P : Mach → Prop) (h : P ⟨0 + 1, put c d (c s)⟩) :
    P (act (.copy d s) ⟨0, c⟩) := by
  simp only [act]
  exact h

/-! ## Reading a register after a write -/

/-! ### R4. `simp [f, h]` with `h : d ≠ 3` · goal: unfolds `f` and decides its `if d = 3` -/
example (c : Fin 4 → BitVec 4) (d : Fin 4) (v : BitVec 4) (hd : d ≠ 3)
    (P : (Fin 4 → BitVec 4) → Prop) (h : P (Function.update c d v)) : P (put c d v) := by
  simp [put, hd]
  exact h

/-! ### R5. `Function.update_self`, `Function.update_of_ne` · goal: read `Function.update f i v`
At the written index the value is `v`; at another index `j` it is the old `f j`. -/
example {α β : Type} [DecidableEq α] (f : α → β) (i j : α) (v : β) (hji : j ≠ i)
    (P : β → β → Prop) (h : P v (f j)) :
    P (Function.update f i v i) (Function.update f i v j) := by
  rw [Function.update_self]
  rw [Function.update_of_ne hji]
  exact h

/-! ### R6. `h.symm` · turns `h : i ≠ j` into `j ≠ i` · here: context gains `h'` -/
example {α : Type} (i j : α) (G : Prop) (h : i ≠ j) (g : j ≠ i → G) : G := by
  have h' : j ≠ i := h.symm
  exact g h'

/-! ## Exclusive or -/

/-! ### R7. `BitVec.xor_assoc` · `x ^^^ y ^^^ z = x ^^^ (y ^^^ z)` · goal: regroup to the right -/
example {w : Nat} (x y z : BitVec w) (P : BitVec w → Prop) (h : P (x ^^^ (y ^^^ z))) :
    P (x ^^^ y ^^^ z) := by
  rw [BitVec.xor_assoc]
  exact h

/-! ### R8. `BitVec.xor_self` · `x ^^^ x = 0#w` · goal: equal operands cancel -/
example {w : Nat} (x : BitVec w) (P : BitVec w → Prop) (h : P 0#w) : P (x ^^^ x) := by
  rw [BitVec.xor_self]
  exact h

/-! ### R9. `BitVec.xor_zero` · `x ^^^ 0#w = x` · goal: a zero operand disappears -/
example {w : Nat} (x : BitVec w) (P : BitVec w → Prop) (h : P x) : P (x ^^^ 0#w) := by
  rw [BitVec.xor_zero]
  exact h

/-! ### R10. `BitVec.xor_comm x y` · `x ^^^ y = y ^^^ x` · goal: swap the operands
With `x` and `y` given, `rw` changes exactly the copies of `x ^^^ y`. -/
example {w : Nat} (x y z : BitVec w) (P : BitVec w → Prop) (h : P (y ^^^ x ^^^ z)) :
    P (x ^^^ y ^^^ z) := by
  rw [BitVec.xor_comm x y]
  exact h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. Run a program, then read a cell: R1–R3, then R4–R6
`simp` needs `hij.symm`: reading cell `j` after the write to cell `i` asks whether `j = i`. -/
example (c : Fin 4 → BitVec 4) (i j : Fin 4) (hi : i ≠ 3) (hj : j ≠ 3) (hij : i ≠ j) :
    (go [.copy i j, .inc j] 2 ⟨0, c⟩).cell j = c j + 1 := by
  simp [go, tick, act]
  simp [put, hi, hj, hij.symm]

/-! ### W2. An xor chain: R7, R8, R9 -/
example {w : Nat} (x y z : BitVec w) : x ^^^ y ^^^ z ^^^ z = x ^^^ y := by
  rw [BitVec.xor_assoc]
  rw [BitVec.xor_self]
  rw [BitVec.xor_zero]

end E133Guide
