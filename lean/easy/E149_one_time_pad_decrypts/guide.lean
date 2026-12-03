/- Guide for E149 (One-time pad decrypts).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's.
Assumed: Lean basics, and `BitVec` with `^^^` from E083.
-/

namespace E149Guide

/-! # Part R · Reference entries -/

/-! ## Unfolding your own definitions -/

/-! ### R1. `unfold D` · goal: the name `D` applied to arguments → its body with those arguments -/
def twice {w : Nat} (x : BitVec w) : BitVec w := x + x
example {w : Nat} (x : BitVec w) (P : BitVec w → Prop) (h : P (x + x)) : P (twice x) := by
  unfold twice
  exact h

/-! ## Three XOR identities on `BitVec w` -/

/-! ### R2. `BitVec.xor_assoc` · `x ^^^ y ^^^ z = x ^^^ (y ^^^ z)` · goal: brackets move right
`^^^` groups to the left, so `x ^^^ y ^^^ z` means `(x ^^^ y) ^^^ z`. -/
example {w : Nat} (x y z : BitVec w) (P : BitVec w → Prop) (h : P (x ^^^ (y ^^^ z))) :
    P (x ^^^ y ^^^ z) := by
  rw [BitVec.xor_assoc]
  exact h

/-! ### R3. `BitVec.xor_self` · `x ^^^ x = 0#w` · goal: a word XORed with itself → zero -/
example {w : Nat} (x : BitVec w) (P : BitVec w → Prop) (h : P 0#w) : P (x ^^^ x) := by
  rw [BitVec.xor_self]
  exact h

/-! ### R4. `BitVec.xor_zero` · `x ^^^ 0#w = x` · goal: XOR with zero on the right disappears -/
example {w : Nat} (x : BitVec w) (P : BitVec w → Prop) (h : P x) : P (x ^^^ 0#w) := by
  rw [BitVec.xor_zero]
  exact h

/-! ### R5. `BitVec.zero_xor` · `0#w ^^^ x = x` · goal: XOR with zero on the left disappears
R4 matches only `_ ^^^ 0#w`; when the zero comes first you need this one (W2). -/
example {w : Nat} (x : BitVec w) (P : BitVec w → Prop) (h : P x) : P (0#w ^^^ x) := by
  rw [BitVec.zero_xor]
  exact h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. Two pads in a row. `simp` unfolds but never moves brackets; aim R2 by giving
its arguments, so it regroups the inner `b ^^^ b` and not the outermost `^^^` -/
def enc2 {w : Nat} (a b x : BitVec w) : BitVec w := x ^^^ a ^^^ b
def dec2 {w : Nat} (a b c : BitVec w) : BitVec w := c ^^^ b ^^^ a
example {w : Nat} (a b x : BitVec w) : dec2 a b (enc2 a b x) = x := by
  simp [enc2, dec2]
  rw [BitVec.xor_assoc (x ^^^ a) b b]
  rw [BitVec.xor_self, BitVec.xor_zero]
  rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

/-! ### W2. A mask with the key on the LEFT: brackets move the other way (`← R2`), then R3, R5 -/
def mask {w : Nat} (s x : BitVec w) : BitVec w := s ^^^ x
example {w : Nat} (s x : BitVec w) : mask s (mask s x) = x := by
  unfold mask
  rw [← BitVec.xor_assoc]
  rw [BitVec.xor_self]
  rw [BitVec.zero_xor]

end E149Guide
