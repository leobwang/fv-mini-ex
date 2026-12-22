/- H126 | Sequential shift-add multiplier | 45-75 min | computer architecture, BitVec, loop invariant, induction generalizing, toNat, shiftLeft, shiftRight, ring, generalize, milestones, mathlib
GOAL
  A small multiplier circuit multiplies two `w`-bit words `x` and `y` with one adder, over several clock cycles.
  It has three `w`-bit registers: the *accumulator* `acc` (the sum so far), the *multiplicand* `a` and the
  *multiplier* `b`. In one *clock cycle* all three get new values, computed from the old ones: if the lowest bit
  of `b` is 1, add `a` to `acc`; shift `a` left by one bit; shift `b` right by one bit. This is multiplication
  as on paper, in base 2. It starts with `acc = 0`, `a = x`, `b = y`. Prove:
  1. After exactly `w` cycles, `acc` holds `x * y` (the product mod `2 ^ w`, as for every `w`-bit word).
  2. *Early termination*: if `y` fits in `k` bits (`y < 2 ^ k`), then `k` cycles are enough.
  Statement 1 is the case `k = w` of statement 2, because every `w`-bit word is below `2 ^ w`.
BANNED: bv_decide, getLsbD_mul, getMsbD_mul, getElem_mul, mulRec, mul_eq_mulRec, mulRec_zero_eq, mulRec_succ_eq, mulRec_eq_mul_signExtend_setWidth

GUIDE
  Entries R1–R29: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib.Data.BitVec
import Mathlib.Tactic.Ring

namespace H126

-- BEGIN SPEC
/-- The registers of the multiplier. `BitVec w` is a word of `w` bits; `+` and `*` on words are mod `2 ^ w`. -/
structure MulSt (w : Nat) where
  /-- the accumulator: the sum so far -/
  acc : BitVec w
  /-- the multiplicand, shifted left once per cycle -/
  a : BitVec w
  /-- the multiplier: the bits not used yet, lowest first -/
  b : BitVec w

/-- One clock cycle. All registers read the OLD state `s`. `s.b.getLsbD 0` is the lowest bit of `b`, a `Bool`.
`<<< 1` shifts left by one bit (the top bit is lost), `>>> 1` shifts right by one bit (a 0 comes in on top). -/
def mstep {w : Nat} (s : MulSt w) : MulSt w :=
  { acc := if s.b.getLsbD 0 then s.acc + s.a else s.acc
    a := s.a <<< 1
    b := s.b >>> 1 }

/-- `k` clock cycles: do one cycle, then the other `k`. -/
def mrun {w : Nat} : Nat → MulSt w → MulSt w
  | 0, s => s
  | k + 1, s => mrun k (mstep s)
-- END SPEC

/- SKELETON · split_b   (milestone 1: used by milestone 2)
  Take the lowest bit off `b`. As numbers, `b = 2 * (b / 2) + b % 2`, so `a * b = (a * 2) * (b / 2) + a * (b % 2)`.
  Lean prints the right side without parentheses, `a <<< 1 * b >>> 1 + …`; shifts bind tighter than `*`.
  1. Two facts to prove first:
       hb : b.getLsbD 0 = decide (b.toNat % 2 = 1)                                          R2
       hd : 2 * (b.toNat / 2) + b.toNat % 2 = b.toNat                                       R1
  2. From words to numbers:                                                                 R3
     push `toNat` through the outer `*`, the `+` and the second `*`:                        R4 → R5 → R4
     Checkpoint: ⊢ a.toNat * b.toNat % 2 ^ w =
                     ((a <<< 1).toNat * (b >>> 1).toNat % 2 ^ w +
                       (if b.getLsbD 0 = true then a else 0).toNat) % 2 ^ w
     then through the two shifts, and drop the `^ 1`s:                                      R6 → R7 → R8
     Checkpoint: ⊢ a.toNat * b.toNat % 2 ^ w =
                     (a.toNat * 2 % 2 ^ w * (b.toNat / 2) % 2 ^ w +
                       (if b.getLsbD 0 = true then a else 0).toNat) % 2 ^ w
  3. Drop the two inner `% 2 ^ w`, then rw [hb]:                                            R9, R10
     Checkpoint: ⊢ a.toNat * b.toNat % 2 ^ w =
                     (a.toNat * 2 * (b.toNat / 2) +
                       (if decide (b.toNat % 2 = 1) = true then a else 0).toNat) % 2 ^ w
  4. Even or odd? In each case put the remainder into `hd` and the goal, evaluate the `if`: R11, R12, R13
     In the even case the zero word also becomes the number 0:                              R14
  5. In each case: give `b.toNat / 2` the name `q`, then rw [← hd]:                         R15
     Checkpoint (odd): ⊢ a.toNat * (2 * q + 1) % 2 ^ w = (a.toNat * 2 * q + a.toNat) % 2 ^ w
     Both sides are `… % 2 ^ w`. Compare what is under the `%`:                             R16, R17
-/
-- MILESTONE (optional: change or delete)
theorem split_b {w : Nat} (a b : BitVec w) :
    a * b = (a <<< 1) * (b >>> 1) + (if b.getLsbD 0 then a else 0) := by
  have hb : b.getLsbD 0 = decide (b.toNat % 2 = 1) := by
    rw [BitVec.getLsbD, Nat.testBit_zero]
  have hd := Nat.div_add_mod b.toNat 2
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, pow_one]
  rw [Nat.mod_mul_mod, Nat.mod_add_mod, hb]
  cases Nat.mod_two_eq_zero_or_one b.toNat with
  | inl h =>
    rw [h] at hd ⊢
    -- WHY: `toNat_zero` speaks about `0#w`; the `0` in the statement has to be turned into that first.
    rw [if_neg (by decide), BitVec.ofNat_eq_ofNat, BitVec.toNat_zero]
    generalize b.toNat / 2 = q at hd ⊢
    rw [← hd]
    congr 1
    ring
  | inr h =>
    rw [h] at hd ⊢
    rw [if_pos (by decide)]
    -- WHY: without `generalize`, `rw [← hd]` would also rewrite the `b.toNat` inside `b.toNat / 2`.
    generalize b.toNat / 2 = q at hd ⊢
    rw [← hd]
    congr 1
    ring

/- SKELETON · inv_step   (milestone 2: used by milestone 3)
  The *invariant* is a statement that every cycle keeps true: what is already added, `acc`, plus what is still to
  be added, `a * b`, is a fixed word `p`. No numbers here, only words.
  1. Replace `p` by the left side of `h` (rw [← h]). Split the old product with milestone 1, at `s.a` and `s.b`.
     Then unfold one cycle and read its fields:                                             R18, R19
     Checkpoint: ⊢ (if s.b.getLsbD 0 = true then s.acc + s.a else s.acc) + s.a <<< 1 * s.b >>> 1 =
                     s.acc + (s.a <<< 1 * s.b >>> 1 + if s.b.getLsbD 0 = true then s.a else 0)
  2. Both `if`s have the same condition, so one split settles both. Each case is algebra:   R20, R17
-/
-- MILESTONE (optional: change or delete)
theorem inv_step {w : Nat} (p : BitVec w) (s : MulSt w) (h : s.acc + s.a * s.b = p) :
    (mstep s).acc + (mstep s).a * (mstep s).b = p := by
  rw [← h, split_b s.a s.b, mstep]
  dsimp only
  split
  · ring
  · ring

/- SKELETON · mrun_inv   (milestone 3: used by both theorems)
  1. Induction on the number of cycles. `mrun` does a cycle first, so the other `k` cycles start from `mstep s`,
     not from `s`: `ih` must hold for every state:                                          R21
  2. Case zero: `mrun 0 s` is `s`, so `h` is the goal up to unfolding: exact h
  3. Case succ: unfold one turn of `mrun`:                                                  R22
     Checkpoint: ⊢ (mrun k (mstep s)).acc + (mrun k (mstep s)).a * (mrun k (mstep s)).b = p
     This is `ih` at the state `mstep s`. Milestone 2 proves what `ih` asks for.
-/
-- MILESTONE (optional: change or delete)
theorem mrun_inv {w : Nat} (p : BitVec w) (k : Nat) (s : MulSt w) (h : s.acc + s.a * s.b = p) :
    (mrun k s).acc + (mrun k s).a * (mrun k s).b = p := by
  induction k generalizing s with
  | zero => exact h
  | succ k ih =>
    rw [mrun]
    exact ih (mstep s) (inv_step p s h)

/- SKELETON · mrun_b   (milestone 4: used by both theorems)
  What is left in the register `b` after `k` cycles.
  1. The same induction as in milestone 3:                                                  R21
  2. Case zero: unfold `mrun`, a shift by 0:                                                R22, R23
  3. Case succ: unfold one turn of `mrun`, then rw [ih]:                                    R22
     Checkpoint: ⊢ (mstep s).b >>> k = s.b >>> (k + 1)
     Unfold the cycle and read its field, join the two shifts, reorder the sum (`Nat.add_comm`): R19, R24
-/
-- MILESTONE (optional: change or delete)
theorem mrun_b {w : Nat} (k : Nat) (s : MulSt w) : (mrun k s).b = s.b >>> k := by
  induction k generalizing s with
  | zero => rw [mrun, BitVec.ushiftRight_zero]
  | succ k ih =>
    rw [mrun, ih]
    rw [mstep]
    dsimp only
    rw [← BitVec.shiftRight_add, Nat.add_comm]

/- SKELETON · mul_correct
  No induction here: the milestones have done it.
  This is `mul_early` with `k = w` (`y.isLt` is the proof of `y.toNat < 2 ^ w`). So there is a second route: prove
  `mul_early` first, as a helper above this theorem, and use it for both. The steps below are the direct route.
  1. Take milestone 3 with `p := x * y`, `w` cycles and the start state `⟨0#w, x, y⟩`:       R25
     Its hypothesis is the invariant at the start, `0#w + x * y = x * y`:                   R28 (as a term)
  2. In that fact, replace the final `b` with milestone 4 (rw [mrun_b] at h). All `w` bits have been shifted out: R26
     R26 asks for a proof of `w ≤ w`; that is `Nat.le_refl w`.
     Checkpoint, with F = mrun w { acc := 0#w, a := x, b := y }:
       h : F.acc + F.a * 0#w = x * y
     Between the two rewrites the word `y` prints as `{ acc := 0#w, a := x, b := y }.b`. `rw` sees through it.
  3. Nothing is left to add:                                                                R27
-/
-- BEGIN SPEC
theorem mul_correct {w : Nat} (x y : BitVec w) : (mrun w ⟨0#w, x, y⟩).acc = x * y :=
-- END SPEC
  by
    have h := mrun_inv (x * y) w ⟨0#w, x, y⟩ (BitVec.zero_add (x * y))
    rw [mrun_b, BitVec.ushiftRight_eq_zero (Nat.le_refl w)] at h
    rw [BitVec.mul_zero, BitVec.add_zero] at h
    exact h

/- SKELETON · mul_early
  The same proof with `k` cycles. Only the reason why the final `b` is zero changes.
  1. Prove that reason first:
       hy : y >>> k = 0#w
     As numbers: `y / 2 ^ k` is 0 because `y < 2 ^ k`:                                      R3, R7, R29, R14
  2. Milestones 3 and 4 as in `mul_correct`, now with `k`:                                  R25, R28
     then rw [hy] at h, and nothing is left to add:                                         R27
-/
-- BEGIN SPEC
theorem mul_early {w : Nat} (x y : BitVec w) (k : Nat) (hk : y.toNat < 2 ^ k) :
    (mrun k ⟨0#w, x, y⟩).acc = x * y :=
-- END SPEC
  by
    have hy : y >>> k = 0#w := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hk, BitVec.toNat_zero]
    have h := mrun_inv (x * y) k ⟨0#w, x, y⟩ (BitVec.zero_add (x * y))
    rw [mrun_b, hy, BitVec.mul_zero, BitVec.add_zero] at h
    exact h

end H126

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Do not look for a formula for `acc` after `k` cycles. Look for a quantity that no cycle changes: what is in
    `acc` already plus what the registers `a` and `b` still have to deliver. At the start it is `x * y`; when `b`
    has become 0, it is `acc`.
H2. Milestone 1 is the only one about numbers: go to `toNat` (R3–R8), remove the inner `%` (R9, R10), then
    even/odd (R11–R17). Milestone 2 is milestone 1 plus `split` and `ring` (R18–R20). Milestones 3 and 4 are
    inductions on `k` that need `generalizing s` (R21, R22). The two theorems take milestone 3 at the start state
    (R25, R28) and show that the final `b` is zero (R26, or R29 on numbers).
H3. Milestone 1, after `rw [Nat.mod_mul_mod, Nat.mod_add_mod, hb]`: `cases Nat.mod_two_eq_zero_or_one b.toNat with`;
    in the case `inr h`: `rw [h] at hd ⊢`, `rw [if_pos (by decide)]`, `generalize b.toNat / 2 = q at hd ⊢`,
    `rw [← hd]`, `congr 1`, `ring`. Milestone 2 starts with `rw [← h, split_b s.a s.b, mstep]`, `dsimp only`.
    Milestone 3, succ: `rw [mrun]`, then `exact ih (mstep s) (inv_step p s h)`.
    `mul_correct`: `have h := mrun_inv (x * y) w ⟨0#w, x, y⟩ (BitVec.zero_add (x * y))`, then
    `rw [mrun_b, BitVec.ushiftRight_eq_zero (Nat.le_refl w)] at h`.
    `mul_early`: `hy` by `rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hk, …]`.
-/
