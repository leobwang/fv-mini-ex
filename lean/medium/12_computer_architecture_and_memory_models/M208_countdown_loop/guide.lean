/- Guide for M208 (A countdown loop terminates and multiplies).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (a machine with four cells and the
instructions `copy` and `inc`; a game that moves tokens between two piles).
Assumed: Lean basics (E001–E033).
-/
import Mathlib.Data.BitVec
import Mathlib.Tactic.Ring

namespace M208Guide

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

/-! ## Induction for every state at once -/

/-! ### R1. `induction n generalizing x with` · goal → two goals; `ih` holds for EVERY `x`
`=> ?_` leaves both cases for later, so that you see them side by side. In the exercise, write each proof
after its `=>`. -/
example {α : Type} (P : ℕ → α → Prop) (hz : ∀ x, P 0 x) (hs : ∀ n, (∀ x, P n x) → ∀ x, P (n + 1) x)
    (n : ℕ) (x : α) : P n x := by
  induction n generalizing x with | zero => ?_ | succ n ih => ?_
  · exact hz x
  · exact hs n ih x

/-! ## Running a program -/

/-! ### R2. `simp only [go]` · goal: `k + 2` steps → two steps come off the front, `k` are left -/
example (code : List Op) (m : Mach) (k : ℕ) (P : Mach → Prop)
    (h : P (go code k (tick code (tick code m)))) : P (go code (k + 2) m) := by
  simp only [go]
  exact h

/-! ### R3. `simp [tick]` · goal: one step → the instruction at the current position, executed
`simp` looks up `[o₀, o₁][1]?` by itself, finds `some o₁`, and picks that branch of the `match`. -/
example (o₀ o₁ : Op) (c : Fin 4 → BitVec 4) (P : Mach → Prop) (h : P (act o₁ ⟨1, c⟩)) :
    P (tick [o₀, o₁] ⟨1, c⟩) := by
  simp [tick]
  exact h

/-! ### R4. `simp only [act]` · goal: executing a known instruction → the new state -/
example (d s : Fin 4) (c : Fin 4 → BitVec 4) (P : Mach → Prop) (h : P ⟨0 + 1, put c d (c s)⟩) :
    P (act (.copy d s) ⟨0, c⟩) := by
  simp only [act]
  exact h

/-! ### R5. `simp [h]` with a fact about the test · goal: an `if` → one of its branches
The fact must be written as `simp` writes the test: `0#4`, not `0`. -/
example (c : Fin 4 → BitVec 4) (m₁ m₂ : Mach) (P : Mach → Prop) (hc : c 1 ≠ 0#4) (h : P m₂) :
    P (if c 1 = 0#4 then m₁ else m₂) := by
  simp [hc]
  exact h
example (c : Fin 4 → BitVec 4) (m₁ m₂ : Mach) (P : Mach → Prop) (hc : c 1 = 0#4) (h : P m₁) :
    P (if c 1 = 0#4 then m₁ else m₂) := by
  simp [hc]
  exact h

/-! ### R6. `simp [put]` · goal: reads a cell after writes, when all the cell numbers are literals
It unfolds `put` to `Function.update` and compares the numbers: here 0 was written first, 1 last. -/
example (c : Fin 4 → BitVec 4) (u v : BitVec 4) (P : BitVec 4 → BitVec 4 → BitVec 4 → Prop)
    (h : P u v (c 2)) :
    P (put (put c 0 u) 1 v 0) (put (put c 0 u) 1 v 1) (put (put c 0 u) 1 v 2) := by
  simp [put]
  exact h

/-! ## Words as numbers -/

/-! ### R7. `have h' := congrArg BitVec.toNat h` · context gains `h'`: equal words, equal numbers -/
example {w : ℕ} (x y : BitVec w) (G : Prop) (h : x = y) (g : x.toNat = y.toNat → G) : G := by
  have h' := congrArg BitVec.toNat h
  exact g h'

/-! ### R8. `simp` on `toNat` · context or goal: `toNat` of a sum or of `ofNat` → a number `% 2 ^ w` -/
example (a : ℕ) (G : Prop) (h' : (BitVec.ofNat 4 (a + 1)).toNat = (0#4).toNat)
    (g : (a + 1) % 16 = 0 → G) : G := by
  simp at h'
  exact g h'
example (a b : ℕ) (h : (a + 3) % 16 = b % 16) :
    (BitVec.ofNat 4 a + 3#4).toNat = (BitVec.ofNat 4 b).toNat := by
  simp
  exact h

/-! ### R9. `omega` · closes linear goals over `ℕ`, `%` by a literal included; uses the context -/
example (a : ℕ) : (a + 2 + 14) % 16 = a % 16 := by
  omega
example (a : ℕ) (ha : a + 1 < 16) (h : (a + 1) % 16 = 0) : False := by
  omega

/-! ### R10. `apply BitVec.eq_of_toNat_eq` · goal: equality of words → equality of numbers -/
example {w : ℕ} (x y : BitVec w) (h : x.toNat = y.toNat) : x = y := by
  apply BitVec.eq_of_toNat_eq
  exact h

/-! ## Using the induction hypothesis -/

/-! ### R11. `obtain ⟨k, hk⟩ := ih h y hy` · context gains the witness `k` and its fact `hk` -/
example {α : Type} (Q : α → Prop) (R : ℕ → α → Prop) (A G : Prop)
    (ih : A → ∀ x, Q x → ∃ k, R k x) (a : A) (y : α) (hy : Q y) (g : ∀ k, R k y → G) : G := by
  obtain ⟨k, hk⟩ := ih a y hy
  exact g k hk

/-! ### R12. `simp [put] at hk`, then `simp [hk]` · context: `hk` simplified; goal: its parts are used -/
example (c : Fin 4 → BitVec 4) (v x y : BitVec 4) (P : BitVec 4 → Prop) (h : P (c 2))
    (hk : x = put c 1 v 1 ∧ y = put c 1 v 2) : x = v ∧ P y := by
  simp [put] at hk
  simp [hk]
  exact h

/-! ## Algebra on words -/

/-! ### R13. `BitVec.ofNat_add a b` · context gains: `ofNat` of a sum → a sum of words
Stated with a plain `1`. Lean accepts it, because `1` and `1#w` are the same word by definition. -/
example (w a : ℕ) (P : BitVec w → Prop) (h : P (BitVec.ofNat w a + 1)) :
    P (BitVec.ofNat w (a + 1)) := by
  have hs : BitVec.ofNat w (a + 1) = BitVec.ofNat w a + 1 := BitVec.ofNat_add a 1
  rw [hs]
  exact h

/-! ### R14. `ring` · closes an identity of commutative rings; `BitVec w` is one (arithmetic mod `2 ^ w`) -/
example {w : ℕ} (x y z : BitVec w) : x * (y + 1) + z = z + x + y * x := by
  ring

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. Two steps off the front of a run of any length: R2, R3, R4, R6
`k` is a variable, so the run cannot be finished, but its first two steps are known. -/
example (c : Fin 4 → BitVec 4) (k : ℕ) :
    go [.copy 0 1, .inc 2] (k + 2) ⟨0, c⟩ =
      go [.copy 0 1, .inc 2] k ⟨2, put (put c 0 (c 1)) 2 (c 2 + 1)⟩ := by
  simp [go, tick, act]
  simp [put]

/-! ### W2. Adding 14 to a 4-bit word subtracts 2: R10, R8, R9 -/
example (a : ℕ) : BitVec.ofNat 4 (a + 2) + 14#4 = BitVec.ofNat 4 a := by
  apply BitVec.eq_of_toNat_eq
  simp
  omega

/-! ### W3. A process that stops: R1, a witness, R11, one more step in front
One `move` takes a token from the left pile to the right one. The left pile is empty in the end. -/
def move : ℕ × ℕ → ℕ × ℕ
  | (0, b) => (0, b)
  | (a + 1, b) => (a, b + 1)

def moves : ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, p => p
  | k + 1, p => moves k (move p)

example (a b : ℕ) : ∃ k, moves k (a, b) = (0, b + a) := by
  induction a generalizing b with | zero => ?_ | succ a ih => ?_
  · exact ⟨0, rfl⟩
  obtain ⟨k, hk⟩ := ih (b + 1)
  refine ⟨k + 1, ?_⟩
  simp only [moves, move]
  rw [hk]
  rw [Nat.add_right_comm, Nat.add_assoc]

end M208Guide
