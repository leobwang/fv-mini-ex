/- Guide for M205 (Ripple-carry adder equals BitVec +).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (an incrementer, bitwise not, `%`).
Assumed: Lean basics.
-/
import Batteries.Data.BitVec

namespace M205Guide

/-! # Part R · Reference entries -/

/-! ## Induction on the bit index -/

/-! ### R1. `induction i with` · one goal → two goals; the second gains `ih`
In the exercise, write the tactics of each case directly after its `=>`, in place of `?_`. -/
example (P : Nat → Prop) (h0 : P 0) (hs : ∀ i, P i → P (i + 1)) (i : Nat) : P i := by
  induction i with | zero => ?_ | succ i ih => ?_
  · exact h0
  · exact hs i ih

/-! ### R2. Unfold a recursive definition one step: `rw [f]` · goal: the clause that matches
`parity x i` is the xor of the bits of `x` below `i`. -/
def parity {w : Nat} (x : BitVec w) : Nat → Bool
  | 0 => false
  | i + 1 => x.getLsbD i ^^ parity x i
example {w : Nat} (x : BitVec w) (P : Bool → Prop) (h : P false) : P (parity x 0) := by
  rw [parity]
  exact h
example {w : Nat} (x : BitVec w) (i : Nat) (P : Bool → Prop) (h : P (x.getLsbD i ^^ parity x i)) :
    P (parity x (i + 1)) := by
  rw [parity]
  exact h

/-! ### R3. `BitVec.carry_zero` · goal: the carry into bit 0 is the carry in -/
example {w : Nat} (x y : BitVec w) (c : Bool) (P : Bool → Prop) (h : P c) :
    P (BitVec.carry 0 x y c) := by
  rw [BitVec.carry_zero]
  exact h

/-! ### R4. `BitVec.carry_succ` · goal: the carry into bit `i + 1` → majority of two bits and a carry
`Bool.atLeastTwo a b c` is `a && b || a && c || b && c`. -/
example {w : Nat} (x y : BitVec w) (c : Bool) (i : Nat) (P : Bool → Prop)
    (h : P ((x.getLsbD i).atLeastTwo (y.getLsbD i) (BitVec.carry i x y c))) :
    P (BitVec.carry (i + 1) x y c) := by
  rw [BitVec.carry_succ]
  exact h

/-! ## Facts about Bools -/

/-! ### R5. `cases b` for a Bool term `b` · one goal → two goals, `b` replaced by `false` and `true` -/
example {w : Nat} (x : BitVec w) (i : Nat) (P : Bool → Prop) (hf : P false) (ht : P true) :
    P (x.getLsbD i) := by
  cases x.getLsbD i
  · exact hf
  · exact ht

/-! ### R6. `simp` · closes a Bool equation once enough of its inputs are `true`/`false` -/
example (k : Bool) : (true && false || k && (true ^^ false)) = Bool.atLeastTwo true false k := by
  simp

/-! ## Equal words, bit by bit -/

/-! ### R7. `apply BitVec.eq_of_getLsbD_eq; intro i hi` · goal: words → bits; context gains `i`, `hi` -/
example {w : Nat} (x y : BitVec w) (h : ∀ i, i < w → x.getLsbD i = y.getLsbD i) : x = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  exact h i hi

/-! ### R8. `BitVec.getLsbD_add_add_bool hi` · goal: bit `i` of `x + y + carry in` → a xor
`hi : i < w`. The result is grouped to the right: `x_i ^^ (y_i ^^ carry)`. -/
example {w : Nat} (x y : BitVec w) (c : Bool) (i : Nat) (hi : i < w) (P : Bool → Prop)
    (h : P (x.getLsbD i ^^ (y.getLsbD i ^^ BitVec.carry i x y c))) :
    P ((x + y + (BitVec.ofBool c).setWidth w).getLsbD i) := by
  rw [BitVec.getLsbD_add_add_bool hi]
  exact h

/-! ### R9. `BitVec.getLsbD_ofFnLE` · goal: bit `i` of `ofFnLE f` → an `if` on the bound -/
example {w : Nat} (f : Fin w → Bool) (i : Nat) (P : Bool → Prop)
    (h : P (if h : i < w then f ⟨i, h⟩ else false)) : P ((BitVec.ofFnLE f).getLsbD i) := by
  rw [BitVec.getLsbD_ofFnLE]
  exact h

/-! ### R10. `dif_pos hi` · goal: an `if h : p then … else …` whose condition holds → its `then` part -/
example {w : Nat} (f : Fin w → Bool) (i : Nat) (hi : i < w) (P : Bool → Prop) (h : P (f ⟨i, hi⟩)) :
    P (if h : i < w then f ⟨i, h⟩ else false) := by
  rw [dif_pos hi]
  exact h

/-! ### R11. `Bool.xor_assoc` · goal: `a ^^ b ^^ c`, grouped to the left → grouped to the right -/
example (a b c : Bool) (P : Bool → Prop) (h : P (a ^^ (b ^^ c))) : P (a ^^ b ^^ c) := by
  rw [Bool.xor_assoc]
  exact h

/-! ## From words to numbers -/

/-! ### R12. `have hc := c.toNat_le` · context gains the bound `c.toNat ≤ 1`; goal unchanged
`omega` needs it for a Bool. For a word it already knows `x.toNat < 2 ^ w`. -/
example (c : Bool) (G : Prop) (g : c.toNat ≤ 1 → G) : G := by
  have hc := c.toNat_le
  exact g hc

/-! ### R13. `BitVec.carry_width` · goal: the carry out of a `w`-bit sum → a comparison of numbers -/
example {w : Nat} (x y : BitVec w) (c : Bool) (P : Bool → Prop)
    (h : P (decide (x.toNat + y.toNat + c.toNat ≥ 2 ^ w))) : P (BitVec.carry w x y c) := by
  rw [BitVec.carry_width]
  exact h

/-! ### R14. `BitVec.toNat_add` · goal: `toNat` of a word sum → a sum of numbers, mod `2 ^ w` -/
example {w : Nat} (x y : BitVec w) (P : Nat → Prop) (h : P ((x.toNat + y.toNat) % 2 ^ w)) :
    P (x + y).toNat := by
  rw [BitVec.toNat_add]
  exact h

/-! ### R15. `BitVec.toNat_setWidth`, `BitVec.toNat_ofBool` · goal: the carry-in word → a number -/
example {w : Nat} (c : Bool) (P : Nat → Prop) (h : P (c.toNat % 2 ^ w)) :
    P ((BitVec.ofBool c).setWidth w).toNat := by
  rw [BitVec.toNat_setWidth]
  rw [BitVec.toNat_ofBool]
  exact h

/-! ### R16. `Nat.add_mod`, right to left · goal: two inner `%`s disappear under an outer `%` -/
example (a b n : Nat) (P : Nat → Prop) (h : P ((a + b) % n)) : P ((a % n + b % n) % n) := by
  rw [← Nat.add_mod]
  exact h

/-! ### R17. `by_cases h : p` · one goal → two goals: one with `h : p`, one with `h : ¬p` -/
example (a b : Nat) (G : Prop) (hp : a ≥ b → G) (hn : ¬a ≥ b → G) : G := by
  by_cases h : a ≥ b
  · exact hp h
  · exact hn h

/-! ### R18. `decide_eq_true h`, `decide_eq_false h` · goal: a decided comparison → `true` / `false`
Then `Bool.toNat_true` / `Bool.toNat_false` turn it into `1` / `0`. -/
example (a b : Nat) (h : a ≥ b) (P : Nat → Prop) (h1 : P 1) : P (decide (a ≥ b)).toNat := by
  rw [decide_eq_true h]
  rw [Bool.toNat_true]
  exact h1
example (a b : Nat) (h : ¬a ≥ b) (P : Nat → Prop) (h0 : P 0) : P (decide (a ≥ b)).toNat := by
  rw [decide_eq_false h]
  rw [Bool.toNat_false]
  exact h0

/-! ### R19. `Nat.mod_eq_sub_mod h` · goal: `h : a ≥ n` takes one `n` off a `%` -/
example (a n : Nat) (h : a ≥ n) (P : Nat → Prop) (h' : P ((a - n) % n)) : P (a % n) := by
  rw [Nat.mod_eq_sub_mod h]
  exact h'

/-! ### R20. `Nat.mod_eq_of_lt` · goal: `a % n` → `a`, plus side goal `a < n`
Write `rw [Nat.mod_eq_of_lt (by omega)]` to close the side goal on the spot. -/
example (a n : Nat) (hlt : a < n) (P : Nat → Prop) (h : P a) : P (a % n) := by
  rw [Nat.mod_eq_of_lt]
  · exact h
  · exact hlt

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A recursive carry is the library carry: R1, R2, R3, R4, `rw [ih]`, R5, R6
The object is an incrementer: the carry into bit `i` of `x + 1` is the "and" of the bits below `i`. -/
def allOnes {w : Nat} (x : BitVec w) : Nat → Bool
  | 0 => true
  | i + 1 => allOnes x i && x.getLsbD i
example {w : Nat} (x : BitVec w) (i : Nat) : allOnes x i = BitVec.carry i x 0 true := by
  induction i with | zero => ?_ | succ i ih => ?_
  · rw [allOnes, BitVec.carry_zero]
  rw [allOnes, BitVec.carry_succ, ih]
  cases x.getLsbD i
  · simp
  · simp

/-! ### W2. A word given by `ofFnLE`, compared bit by bit: R7, R9, R10
Watch the index: `ofFnLE` hands its function a `Fin w`, so bit `i` is printed `x.getLsbD ↑⟨i, hi⟩`. -/
example {w : Nat} (x : BitVec w) : (BitVec.ofFnLE fun i => !x.getLsbD i) = ~~~x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_ofFnLE]
  rw [dif_pos hi]
  simp [hi]

/-! ### W3. A `%` that wraps at most once: R17, R19, R20 -/
example (a n : Nat) (ha : a < 2 * n) : a % n = if a ≥ n then a - n else a := by
  by_cases h : a ≥ n
  rw [Nat.mod_eq_sub_mod h]
  rw [Nat.mod_eq_of_lt (by omega)]
  rw [if_pos h]
  · rw [Nat.mod_eq_of_lt (by omega), if_neg h]

end M205Guide
