/- Guide for M322 (Write a SECDED(8,4) decoder).
Part R: one reference entry per tactic, lemma or term construct the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's: E169's 3-bit repetition code
`rep b = ![b, b, b]` with check matrix `R`, and its single-error decoder `fix`, which answers with
the guide's own verdict type `Out`.
Assumed: Lean basics (E001–E033) and E169 (bits, `*ᵥ`, `Pi.single`, `revert`, `decide`).
-/
import Mathlib

open Matrix

namespace M322Guide

/-! # Part R · Reference entries -/

/-! ## Writing the decoder -/

/-! ### R1. `let s := e` · term: name a value once, use it in the rest of the body
Everything after the `let` line may mention `s`; it stands for `e`. -/
def twice (v : Fin 2 → ZMod 2) : Fin 2 → ZMod 2 :=
  let w := v + v
  w + v

example : twice ![1, 0] = ![1, 0] := by decide

/-! ### R2. `if v = 0 then … else if v k = 0 then … else …` · term: branch on bit vectors
`v = 0` (all entries zero) and `v k = 0` (entry `k` is zero) are `Prop`s; `if` accepts them
because equality of bits and of bit vectors `Fin n → ZMod 2` is decidable. `else if` chains. -/
def kind (v : Fin 2 → ZMod 2) : ℕ :=
  if v = 0 then 0
  else if v 1 = 0 then 1
  else 2

example : kind ![0, 0] = 0 ∧ kind ![1, 0] = 1 ∧ kind ![0, 1] = 2 := by decide

/-! ### R3. `List.finRange n` · term: the list `[0, 1, …, n - 1]` of all positions `Fin n` -/
example : List.finRange 3 = [0, 1, 2] := by decide

/-! ### R4. `l.find? p` · term: the first element of `l` with `p`, as an `Option`
`some x` for the first `x` in `l` satisfying `p`, `none` if there is none. `p` returns a `Bool`;
a `Prop` such as `2 < j.val` or an equation of vectors is turned into one automatically
(through `decide`), because it is decidable. -/
example : (List.finRange 4).find? (fun j => 2 < j.val) = some 3 := by decide
example : (List.finRange 4).find? (fun j => 5 < j.val) = none := by decide

/-! ### R5. `match o with | some x => … | none => …` · term: one arm per case of an `Option`
Both arms are required, even when one cannot happen; each returns the def's result type. -/
def orZero (o : Option (Fin 4)) : ℕ :=
  match o with
  | some x => x.val + 1
  | none => 0

example : orZero (some 2) = 3 ∧ orZero none = 0 := by decide

/-! ### R6. `r + Pi.single j 1` · term: `r` with bit `j` flipped (`Pi.add_apply`, `Pi.single_apply`)
Entry `i` of the sum is `r i + (if i = j then 1 else 0)`: bit `j` gains `1` (XOR), the others
stay. Flipping twice restores `r`, since `1 + 1 = 0` in `ZMod 2`. -/
example (r : Fin 3 → ZMod 2) (i j : Fin 3) (P : ZMod 2 → Prop)
    (h : P (r i + if i = j then 1 else 0)) : P ((r + Pi.single j 1 : Fin 3 → ZMod 2) i) := by
  rw [Pi.add_apply]
  rw [Pi.single_apply]
  exact h

/-! ### R7. `.c x` · term: constructor `c` of the expected type, without its type's name
Where Lean knows the expected type `T` (a def's result type, the other side of `=`), `.c x` means
`T.c x`. The infoview prints the full name `T.c x`. -/
inductive Grade where
  | pass (score : ℕ)
  | fail
  deriving DecidableEq

def grade (n : ℕ) : Grade := if 5 ≤ n then .pass n else .fail

example : grade 7 = .pass 7 ∧ grade 2 = Grade.fail := by decide

/-! ### R8. `example : f w = v := by decide` · test a def on one concrete input
`decide` evaluates the def on the input and compares. A wrong `v` is an error you can read. -/
example : kind ![1, 1] = 2 := by decide

/-! ## Checking every case -/

/-! ### R9. `revert i j` · context loses `i j` AND every hypothesis that mentions them
`hij : i ≠ j` mentions `i` and `j`, so it leaves the context too and becomes a premise `i ≠ j →`.
`revert m i j` moves several variables at once, in that order. -/
example (P : Fin 3 → Fin 3 → Prop) (h : ∀ (i j : Fin 3), i ≠ j → P i j) (i j : Fin 3)
    (hij : i ≠ j) : P i j := by
  revert i j
  exact h

/-! ### R10. `decide` · closes `∀ (v : Fin n → ZMod 2) (i j : Fin k), i ≠ j → …` by checking every case
Every variable ranges over a finite type, and `i ≠ j →` is a decidable premise: cases with `i = j`
pass at once. Variables must not sit in the context (R9 first). -/
example : ∀ (v : Fin 2 → ZMod 2) (i j : Fin 2), i ≠ j → v + Pi.single i 1 + Pi.single j 1 ≠ v := by
  decide

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-- The 3-bit repetition code (E169): one data bit `b` sent three times. Row `i` of `R` checks
that bits `i` and `i + 1` agree. -/
def R : Matrix (Fin 2) (Fin 3) (ZMod 2) := !![1, 1, 0; 0, 1, 1]
def rep (b : ZMod 2) : Fin 3 → ZMod 2 := ![b, b, b]

/-- The guide's verdict type: the bit arrived clean, was fixed, or was lost. -/
inductive Out where
  | clean (b : ZMod 2)
  | fixed (b : ZMod 2)
  | lost
  deriving DecidableEq

/-! ### W1. A single-error decoder from the syndrome: R1, R2, R3 + R4, R5, R6, R7
Its columns `(1, 0)`, `(1, 1)`, `(0, 1)` are distinct and nonzero, so one flip is located. The
data bit is read from position 0 AFTER flipping the located bit back. -/
def fix (r : Fin 3 → ZMod 2) : Out :=
  let s := R *ᵥ r
  if s = 0 then .clean (r 0)
  else
    match (List.finRange 3).find? (fun j => (fun i => R i j) = s) with
    | some j => .fixed ((r + Pi.single j 1 : Fin 3 → ZMod 2) 0)
    | none => .lost

/-! ### W2. Test it on one received word (R8): `![1, 0, 1]` is `rep 1` with bit 1 flipped -/
example : fix ![1, 0, 1] = .fixed 1 := by decide

/-! ### W3. Every codeword, and every codeword with one flip: R9, then R10 -/
theorem fix_clean (b : ZMod 2) : fix (rep b) = .clean b := by
  revert b
  decide

theorem fix_one_flip (b : ZMod 2) (j : Fin 3) : fix (rep b + Pi.single j 1) = .fixed b := by
  revert b j
  decide

/-! ### W4. Why SECDED needs a parity row: two flips fool a single-error decoder
`rep 0` with bits 0 and 1 flipped is `![1, 1, 0]`, one flip away from `rep 1`: `fix` "corrects"
it to the wrong bit. -/
example : fix (rep 0 + Pi.single 0 1 + Pi.single 1 1) = .fixed 1 := by decide

end M322Guide
