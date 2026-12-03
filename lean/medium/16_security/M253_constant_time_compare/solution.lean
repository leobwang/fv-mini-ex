/- M253 | Constant-time byte comparison | 20 min | BitVec, xor, or, accumulator, induction generalizing, cases, omega, decide, Bool to Prop, constant time, information flow [R54]
GOAL
  Byte strings `a b : List (BitVec 8)` (8-bit words); the attacker sees only the cycle count `.2`. `earlyEq` exits at
  the first mismatch; `ctEq` ORs (`|||`) each byte XOR (`^^^`) into `acc` and tests `acc = 0#8` once. Prove `early_leaks`
  (same answer, other time); for equal lengths, `ct_cycles` (`3 * a.length + 2`) and `ct_correct` (`decide (a = b)`).

BANNED: grind, try?, simp_all, aesop

GUIDE
  Entries R1–R15: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/

namespace M253

-- BEGIN SPEC
/-- Early-exit comparison, as in `memcmp`. Cost table: 3 cycles per compared byte (two loads and a
compare-and-branch), 2 cycles to return. The first mismatch returns at once. -/
def earlyEq : List (BitVec 8) → List (BitVec 8) → Bool × Nat
  | x :: xs, y :: ys =>
      if x = y then ((earlyEq xs ys).1, (earlyEq xs ys).2 + 3) else (false, 3 + 2)
  | [], [] => (true, 2)
  | _, _ => (false, 2)

/-- The constant-time loop: no branch on the data. Each byte pair costs 3 cycles (two loads and one
or-xor) and is folded into the accumulator `acc`; `cyc` counts the cycles so far. -/
def ctLoop : List (BitVec 8) → List (BitVec 8) → BitVec 8 → Nat → BitVec 8 × Nat
  | x :: xs, y :: ys, acc, cyc => ctLoop xs ys (acc ||| (x ^^^ y)) (cyc + 3)
  | [], _, acc, cyc => (acc, cyc)
  | _ :: _, [], acc, cyc => (acc, cyc)

/-- Constant-time comparison: run the loop from `acc = 0#8`, `cyc = 0`, then one test of the
accumulator against zero and the return (2 cycles). -/
def ctEq (a b : List (BitVec 8)) : Bool × Nat :=
  ((ctLoop a b 0#8 0).1 == 0#8, (ctLoop a b 0#8 0).2 + 2)
-- END SPEC

/- SKELETON · early_leaks
  1. `a` is the secret, `b` and `b'` are two guesses of its length. Make both guesses wrong, one in
     the FIRST byte of a two-byte `a` and one in the LAST. Give all three lists at once:
                                                                                refine ⟨…, …, …, ?_⟩
  2. What is left is about concrete lists only: let Lean evaluate it:                             R1
-/
-- BEGIN SPEC
theorem early_leaks : ∃ a b b' : List (BitVec 8), b.length = a.length ∧ b'.length = a.length ∧
    (earlyEq a b).1 = (earlyEq a b').1 ∧ (earlyEq a b).2 ≠ (earlyEq a b').2 :=
-- END SPEC
  by
    refine ⟨[0, 0], [1, 0], [0, 1], ?_⟩
    decide

-- WHY: `ctEq` starts the loop at `0#8` and `0`; the recursive call changes both, so the induction
-- must be over a statement with `acc` and `cyc` free.
theorem ctLoop_cycles (a b : List (BitVec 8)) (acc : BitVec 8) (cyc : Nat)
    (h : a.length = b.length) : (ctLoop a b acc cyc).2 = cyc + 3 * a.length := by
  induction a generalizing b acc cyc with
  | nil => simp [ctLoop]
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      simp at h
      simp only [ctLoop]
      rw [ih ys _ _ h]
      rw [List.length_cons]
      omega

theorem ctLoop_eq_zero (a b : List (BitVec 8)) (acc : BitVec 8) (cyc : Nat)
    (h : a.length = b.length) : (ctLoop a b acc cyc).1 = 0#8 ↔ acc = 0#8 ∧ a = b := by
  induction a generalizing b acc cyc with
  | nil =>
    cases b with
    | nil => simp [ctLoop]
    | cons y ys => simp at h
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      simp at h
      simp only [ctLoop]
      rw [ih ys _ _ h]
      rw [BitVec.or_eq_zero_iff, BitVec.xor_eq_zero_iff]
      rw [List.cons_eq_cons, and_assoc]

/- SKELETON · ct_cycles
  1. `ctEq` starts the loop at `0#8` and `0`, but an induction needs `acc` and `cyc` free. Prove a
     helper first, for EVERY `b`, `acc`, `cyc` with `h : a.length = b.length`:
       (ctLoop a b acc cyc).2 = cyc + 3 * a.length
     a. Induct on `a`, generalizing `b acc cyc`:                                                  R2
     b. nil: unfold the loop and finish:                                               simp [ctLoop]
     c. cons: split `b`:                                                                          R3
          `b = []`: `h` is impossible:                                                            R4
          `b = y :: ys`: shorten `h` to `xs.length = ys.length`:                                  R5
            unfold ONE loop step in the goal:                                                     R6
            rewrite with the IH at `ys`; `acc` and `cyc` have CHANGED, so write `_`
            for them and let `rw` read them off the goal:                                         R7
            `(x :: xs).length` is an unknown to `omega`: unfold it first, then finish:       R8 → R9
  2. The theorem: unfold `ctEq`, rewrite with the helper at `0#8` and `0`, finish:        R6, R7, R9
-/
-- BEGIN SPEC
theorem ct_cycles (a b : List (BitVec 8)) (h : a.length = b.length) :
    (ctEq a b).2 = 3 * a.length + 2 :=
-- END SPEC
  by
    simp only [ctEq]
    rw [ctLoop_cycles a b 0#8 0 h]
    omega

/- SKELETON · ct_correct
  1. Helper first, again for EVERY `b`, `acc`, `cyc` with `h : a.length = b.length`:
       (ctLoop a b acc cyc).1 = 0#8 ↔ acc = 0#8 ∧ a = b
     Same induction and splits as in ct_cycles, but split `b` in the nil case too:            R2, R3
       `[]`, `[]`: unfold the loop and close:                                          simp [ctLoop]
       one list empty, the other not: `h` is impossible:                                          R4
       cons, cons: R5, R6, then the IH as in ct_cycles:                                           R7
         the new accumulator is zero iff both of its parts are:                                  R10
         an XOR is zero iff the two bytes are equal:                                             R11
         the two sides now differ only in how they group: split the list equation
         on the right and regroup the `∧`s on the left (either order):                      R12, R13
  2. The theorem: unfold `ctEq`:                                                                  R6
     a `Bool` equation → an `↔` of two `= true` statements:                                      R14
     turn `(… == 0#8) = true` and `decide (a = b) = true` into Props:                            R15
     rewrite with the helper at `0#8` and `0`, then close:                                  R7, simp
-/
-- BEGIN SPEC
theorem ct_correct (a b : List (BitVec 8)) (h : a.length = b.length) :
    (ctEq a b).1 = decide (a = b) :=
-- END SPEC
  by
    simp only [ctEq]
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
    rw [ctLoop_eq_zero a b 0#8 0 h]
    simp

end M253

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. `early_leaks` needs no proof technique, only good witnesses: a mismatch in the first byte stops
    `earlyEq` after one byte, a mismatch in the last byte after all of them, and both answer `false`.
    The two `ct` theorems are about `ctLoop` started at `0#8` and `0`: prove a helper about `ctLoop`
    with ANY `acc` and `cyc` (R2), since the recursive call changes both.
H2. `early_leaks`: take `a := [0, 0]`, one guess wrong in byte 0 and one wrong in byte 1, then R1. Helpers:
    `induction a generalizing b acc cyc with`, then `cases b with` in each case (R3); impossible
    length equations die by `simp at h` (R4). In the cons/cons case: `simp at h` (R5),
    `simp only [ctLoop]` (R6), `rw [ih ys _ _ h]` (R7).
H3. The helper statements:
      `(ctLoop a b acc cyc).2 = cyc + 3 * a.length`, finished by `rw [List.length_cons]; omega`;
      `(ctLoop a b acc cyc).1 = 0#8 ↔ acc = 0#8 ∧ a = b`, finished by
      `rw [BitVec.or_eq_zero_iff, BitVec.xor_eq_zero_iff, List.cons_eq_cons, and_assoc]`.
    `ct_correct`: unfold `ctEq` (R6), move from `Bool` to `Prop` (R14, then R15), then rewrite with the
    helper at `0#8 0 h`.
-/
