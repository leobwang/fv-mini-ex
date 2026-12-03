/- E149 | One-time pad decrypts | 1-2 min | BitVec, xor, unfold, rw chain, one-time pad
GOAL
  A one-time pad hides an n-bit message `m : BitVec n` under an n-bit key `k` by bitwise XOR (`^^^`):
  `enc k m = m ^^^ k` encrypts and `dec k c = c ^^^ k` decrypts a ciphertext `c`. Prove that
  decryption with the same key recovers the message: `dec k (enc k m) = m` for every `k` and `m`.

BANNED: grind, try?

GUIDE
  Entries R1–R5: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/

namespace E149

-- BEGIN SPEC
def enc {n : Nat} (k m : BitVec n) : BitVec n := m ^^^ k
def dec {n : Nat} (k c : BitVec n) : BitVec n := c ^^^ k
-- END SPEC

/- SKELETON · otp_correct
  1. Replace the cipher names by their bodies:                              R1
  2. `^^^` groups to the left: move the brackets so the two keys meet:      R2
  3. A key XORed with itself is zero:                                       R3
  4. XOR with zero changes nothing:                                         R4
-/
-- BEGIN SPEC
theorem otp_correct {n : Nat} (k m : BitVec n) : dec k (enc k m) = m :=
-- END SPEC
  by
    unfold enc dec
    rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

end E149

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Unfold `enc` and `dec` first (R1). The goal becomes `m ^^^ k ^^^ k = m`, which Lean reads as
    `(m ^^^ k) ^^^ k`: the two copies of `k` are not yet next to each other.
H2. Three rewrites, in this order: regroup (R2), cancel `k ^^^ k` (R3), drop `^^^ 0#n` (R4).
H3. `unfold enc dec`, then `rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]`.
-/
