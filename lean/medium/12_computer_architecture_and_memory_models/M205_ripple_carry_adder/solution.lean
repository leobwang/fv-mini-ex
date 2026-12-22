/- M205 | Ripple-carry adder equals BitVec + | 15-20 min | computer architecture, BitVec, getLsbD, BitVec.carry, carry_succ, induction on the bit index, bit extensionality, ofFnLE, toNat, by_cases, omega, batteries [R33]
GOAL
  A ripple-carry adder chains one full adder per bit: two bits and a carry in → a sum bit and a carry out.
  For all `w`-bit words `x`, `y` and carry in `c`, prove: its carry `rcCarry` is the library's `BitVec.carry`; its
  sum word `rcSum` is `x + y + c`; and as numbers (`toNat`), sum + carry out * 2^w = x + y + c: no carry is lost.
BANNED: bv_decide, adc, adc_spec, add_eq_adc

GUIDE
  Entries R1–R20: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Batteries.Data.BitVec

namespace M205

-- BEGIN SPEC
/-- The carry into bit `i`; `c` is the carry in, and `rcCarry x y c w` is the carry out. `x.getLsbD i` is
bit `i` of `x` (bit 0 is the least significant) and `^^` is xor. The carry into bit `i + 1` is true when bit `i`
generates a carry (both bits are true) or passes on the one it got (exactly one is true). -/
def rcCarry {w : Nat} (x y : BitVec w) (c : Bool) : Nat → Bool
  | 0 => c
  | i + 1 => (x.getLsbD i && y.getLsbD i) || (rcCarry x y c i && (x.getLsbD i ^^ y.getLsbD i))

/-- The sum word: `BitVec.ofFnLE f` is the word whose bit `i` is `f i`. -/
def rcSum {w : Nat} (x y : BitVec w) (c : Bool) : BitVec w :=
  BitVec.ofFnLE fun i => x.getLsbD i ^^ y.getLsbD i ^^ rcCarry x y c i
-- END SPEC

/- SKELETON · rcCarry_eq
  1. Induct on the bit index `i`; `x`, `y`, `c` stay fixed:                       R1
  2. Bit 0: unfold `rcCarry`, then the library carry at 0. Both sides are `c`:    R2, R3
  3. Bit i + 1: unfold `rcCarry`, then the library carry at i + 1:                R2, R4
     Substitute the induction hypothesis: rw [ih]
     Checkpoint: the only carry left, on both sides, is `BitVec.carry i x y c`.
  4. A fact about Bools remains: split on the two input bits, close each case:    R5, R6
-/
-- BEGIN SPEC
theorem rcCarry_eq {w : Nat} (x y : BitVec w) (c : Bool) (i : Nat) :
    rcCarry x y c i = BitVec.carry i x y c :=
-- END SPEC
  by
    induction i with
    | zero => rw [rcCarry, BitVec.carry_zero]
    | succ i ih =>
      rw [rcCarry, BitVec.carry_succ, ih]
      cases x.getLsbD i <;> cases y.getLsbD i <;> simp

/- SKELETON · rcSum_eq_add
  `(BitVec.ofBool c).setWidth w` is the carry in as a word: 1-bit word `c`, resized to `w` bits.
  1. Equal words → equal bits below `w`; name the index and its bound:            R7
  2. Right side: bit `i` of a sum with a carry in:                                R8
  3. Left side: unfold rcSum, read bit `i` of `ofFnLE`, drop the `if`:            R9, R10
  4. Replace `rcCarry` by the library carry: rw [rcCarry_eq]
     Checkpoint: both sides are the same three-way xor, grouped differently.
  5. Regroup:                                                                     R11
-/
-- BEGIN SPEC
theorem rcSum_eq_add {w : Nat} (x y : BitVec w) (c : Bool) :
    rcSum x y c = x + y + (BitVec.ofBool c).setWidth w :=
-- END SPEC
  by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_add_add_bool hi, rcSum, BitVec.getLsbD_ofFnLE, dif_pos hi, rcCarry_eq,
      Bool.xor_assoc]

/- SKELETON · rcSum_value
  1. A bound that `omega` needs later, `c.toNat ≤ 1`:                             R12
  2. Use the two theorems above: rw [rcSum_eq_add, rcCarry_eq]
  3. Turn the carry out into a comparison of numbers:                             R13
  4. Push `toNat` through the word sum, then merge the inner `%`s into one:       R14 → R15 → R16
     Checkpoint: with S = x.toNat + y.toNat + c.toNat, the goal is
       S % 2 ^ w + (decide (S ≥ 2 ^ w)).toNat * 2 ^ w = S
  5. Split on S ≥ 2 ^ w:                                                          R17
       overflow:     one `2 ^ w` comes off the `%`; the carry out is 1            R18, R19, R20
       no overflow:  the `%` does nothing; the carry out is 0                     R18, R20
     Checkpoint: no `%`, no `decide` and no `true.toNat` or `false.toNat` is left.
     Finish each case with `omega`.
-/
-- BEGIN SPEC
theorem rcSum_value {w : Nat} (x y : BitVec w) (c : Bool) :
    (rcSum x y c).toNat + (rcCarry x y c w).toNat * 2 ^ w = x.toNat + y.toNat + c.toNat :=
-- END SPEC
  by
    have hc := c.toNat_le
    rw [rcSum_eq_add, rcCarry_eq, BitVec.carry_width, BitVec.toNat_add, BitVec.toNat_add,
      BitVec.toNat_setWidth, BitVec.toNat_ofBool, ← Nat.add_mod]
    by_cases h : x.toNat + y.toNat + c.toNat ≥ 2 ^ w
    · rw [decide_eq_true h, Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega), Bool.toNat_true]
      omega
    · rw [decide_eq_false h, Nat.mod_eq_of_lt (by omega), Bool.toNat_false]
      omega

end M205

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The three theorems build on each other. For the first, both carries obey a recurrence in `i`:
    `rcCarry` by definition, `BitVec.carry` by R3 and R4. So induct on `i` (R1). For the second,
    compare the words bit by bit (R7). For the third, work in Nat (R14) and ask: did it overflow?
H2. rcCarry_eq, bit i + 1: `rw [rcCarry, BitVec.carry_succ, ih]`, then R5 on `x.getLsbD i` and on
    `y.getLsbD i`. rcSum_eq_add: R7, then R8 with the bound `hi : i < w`, R9, R10 with the same `hi`,
    then `rcCarry_eq` and R11. rcSum_value: R12, reach the checkpoint
    of step 4, then R17.
H3. rcSum_eq_add, after R7: `rw [BitVec.getLsbD_add_add_bool hi, rcSum, BitVec.getLsbD_ofFnLE,
    dif_pos hi, rcCarry_eq, Bool.xor_assoc]`. rcSum_value, to the checkpoint: `rw [rcSum_eq_add,
    rcCarry_eq, BitVec.carry_width, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_setWidth,
    BitVec.toNat_ofBool, ← Nat.add_mod]`; overflow case: `rw [decide_eq_true h,
    Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega), Bool.toNat_true]`. The other case uses
    `decide_eq_false h` and `Bool.toNat_false`, and no `Nat.mod_eq_sub_mod`.
-/
