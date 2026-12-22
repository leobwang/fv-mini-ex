/- M206 | Carry-lookahead closed form | 15-20 min | computer architecture, BitVec, getLsbD, BitVec.carry, carry_succ, induction on the bit index, bounded exists and forall, rintro, rcases, Nat.lt_succ_iff_lt_or_eq, omega
GOAL
  Bit `j` of two `w`-bit words *generates* a carry (`g`) if both input bits are 1, *propagates* one (`p`) if exactly
  one is. For all `x`, `y` and every `i`, prove: some bit `j < i` generates and all bits strictly between `j` and `i`
  propagate (`claCarry`) ↔ the library's carry into bit `i` of `x + y` (the bits below `i` overflow) is 1.
BANNED: bv_decide, grind, try?

GUIDE
  Entries R1–R20: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/

namespace M206

-- BEGIN SPEC
/-- Bit `i` generates a carry: both input bits are 1. `x.getLsbD i` is bit `i` of `x`; bit 0 is the least
significant, and bits at `i ≥ w` are `false`. -/
def g {w : Nat} (x y : BitVec w) (i : Nat) : Bool := x.getLsbD i && y.getLsbD i

/-- Bit `i` propagates the carry it receives: exactly one input bit is 1 (`^^` is xor). -/
def p {w : Nat} (x y : BitVec w) (i : Nat) : Bool := x.getLsbD i ^^ y.getLsbD i

/-- The lookahead carry into bit `i`: some lower bit `j` generates a carry, and every bit strictly between `j`
and `i` propagates it. -/
def claCarry {w : Nat} (x y : BitVec w) (i : Nat) : Prop :=
  ∃ j, j < i ∧ g x y j = true ∧ ∀ k, j < k → k < i → p x y k = true
-- END SPEC

/- SKELETON · cla_iff
  `BitVec.carry i x y false` is the library's carry into bit `i` of `x + y`; `false` is the carry in. It is
  defined by arithmetic, not by gates: the formula is in the cheatsheet, *Reading the goals*.
  1. Induct on the bit index `i`; `x`, `y` stay fixed:                             R1
  2. Bit 0. The library carry at 0:                                                R2
     Checkpoint: ⊢ claCarry x y 0 ↔ false = true
     Both sides are impossible. Split the ↔ and refute each one:                   R10, R11 with R19, R20
  3. Bit i + 1. Prove the one-step equation of the library carry, in terms of `g` and `p`:
       hc : BitVec.carry (i + 1) x y false = (g x y i || p x y i && BitVec.carry i x y false)
     Library carry at i + 1, then unfold `g` and `p`:                              R3, R4 twice
     A fact about Bools remains: split on the two input bits, close each case:     R5 twice, R6
  4. rw [hc], turn `||` and `&&` into `∨` and `∧`, use the induction hypothesis:   R7, R8, R9
     Checkpoint: ⊢ claCarry x y (i + 1) ↔ g x y i = true ∨ p x y i = true ∧ claCarry x y i
     No library carry is left: the rest is about witnesses and ranges.
     Split the ↔:                                                                  R10
  5. Left to right. Take the witness `j` apart; is `j` below `i`, or `i` itself?   R11, R13
       below:  choose the side `p x y i = true ∧ claCarry x y i`                   R16
               split the `∧`: `constructor`, or one `⟨…⟩` for everything           R17
               bit `i` is in the range of `j`, so it propagates                    R14
               and the same `j` is a witness for `i`; its range shrinks            R17, R18, R14 again
       equal:  bit `i` generates                                                   R16, R15
  6. Right to left. Two cases; in each, name the witness:                          R12
       bit `i` generates:  no bit lies strictly between `i` and `i + 1`            R17, R18, R19
       bit `i` propagates, and `claCarry x y i`:  keep the old witness             R17
               its range grows by bit `i`                                          R18, R13, R14
-/
-- BEGIN SPEC
theorem cla_iff {w : Nat} (x y : BitVec w) (i : Nat) :
    claCarry x y i ↔ BitVec.carry i x y false = true :=
-- END SPEC
  by
    induction i with
    | zero =>
      rw [BitVec.carry_zero]
      constructor
      · rintro ⟨j, hj, hg, hp⟩
        omega
      · intro h
        cases h
    | succ i ih =>
      have hc : BitVec.carry (i + 1) x y false =
          (g x y i || p x y i && BitVec.carry i x y false) := by
        rw [BitVec.carry_succ, g, p]
        cases x.getLsbD i <;> cases y.getLsbD i <;> simp
      rw [hc, Bool.or_eq_true, Bool.and_eq_true, ← ih]
      constructor
      · rintro ⟨j, hj, hg, hp⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
        · right
          exact ⟨hp i h (by omega), j, h, hg, fun k h1 h2 => hp k h1 (by omega)⟩
        · left
          rw [h] at hg
          exact hg
      · rintro (hg | ⟨hpi, j, hj, hg, hp⟩)
        · -- WHY: nothing lies strictly between `i` and `i + 1`, so the range condition is empty.
          exact ⟨i, by omega, hg, fun k h1 h2 => by omega⟩
        · refine ⟨j, by omega, hg, ?_⟩
          intro k h1 h2
          rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h | h
          · exact hp k h1 h
          · rw [h]
            exact hpi

end M206

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The library carry obeys a recurrence in `i` (R2, R3), so induct on `i` (R1). In the step, first get rid
    of every Bool operation and every library carry. What is left says how `claCarry` at `i + 1` relates to
    `claCarry` at `i`, and there the only question is where the generating bit `j` sits.
H2. For `hc`: `rw [BitVec.carry_succ, g, p]`, then R5 on `x.getLsbD i` and on `y.getLsbD i`. After
    `rw [hc, …, ← ih]` split the ↔. Left to right, R13 on `hj : j < i + 1` gives the two sides of the `∨`.
    Right to left, the witness is `i` when bit `i` generates, and the old `j` when it propagates. Each time,
    the bounds on `k` are work for `omega` (R19), except in the last case, which needs R13 on `k < i + 1` (W2).
H3. Step 4: `rw [hc, Bool.or_eq_true, Bool.and_eq_true, ← ih]`. With `rintro ⟨j, hj, hg, hp⟩` and `h : j < i`:
    `exact ⟨hp i h (by omega), j, h, hg, fun k h1 h2 => hp k h1 (by omega)⟩` after `right`. When bit `i`
    generates (`hg`): `exact ⟨i, by omega, hg, fun k h1 h2 => by omega⟩`.
-/
