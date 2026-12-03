/- E150 | Diffie-Hellman key agreement | 1-2 min | ZMod, pow_mul, mul_comm, unfold, rw with an earlier theorem, mathlib
GOAL
  Diffie-Hellman over `ZMod p` (the integers mod a prime `p`) with a public base `g`. Alice keeps a
  secret exponent `a : ℕ` and sends `pub g a = g ^ a`; Bob keeps `b` and sends `pub g b`. Each raises
  what they receive to their own secret: `shared mine theirs = theirs ^ mine`. Prove that Alice's key is
  `g ^ (a * b)`, and that Alice and Bob end up with the same key.

GUIDE
  Entries R1–R4: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace E150

-- BEGIN SPEC
def pub {p : ℕ} (g : ZMod p) (x : ℕ) : ZMod p := g ^ x
def shared {p : ℕ} (mine : ℕ) (theirs : ZMod p) : ZMod p := theirs ^ mine
-- END SPEC

/- SKELETON · shared_key
  1. Unfold `shared` and `pub`: the left side becomes a power of a power    R1
  2. Merge the two exponents into one product                               R2
  3. Swap the two factors of that product (`rw` then closes the goal)       R3
-/
-- BEGIN SPEC
theorem shared_key {p : ℕ} [Fact p.Prime] (g : ZMod p) (a b : ℕ) :
    shared a (pub g b) = g ^ (a * b) :=
-- END SPEC
  by
    unfold shared pub
    rw [← pow_mul, mul_comm]

/- SKELETON · dh_agree
  1. Rewrite each side with `shared_key`, one `rw` per side                 R4
  2. Swap the two factors of one exponent                                   R3
-/
-- BEGIN SPEC
theorem dh_agree {p : ℕ} [Fact p.Prime] (g : ZMod p) (a b : ℕ) :
    shared a (pub g b) = shared b (pub g a) :=
-- END SPEC
  by
    -- WHY: one `rw [shared_key]` fixes `a b` at its first match, so it rewrites the left side only.
    rw [shared_key, shared_key, mul_comm]

end E150

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Unfold the two definitions first (R1): `shared_key` is then about `(g ^ b) ^ a`. For `dh_agree` you
    need no unfolding at all: `shared_key`, proved just above, describes both sides.
H2. `pow_mul : a ^ (m * n) = (a ^ m) ^ n`, used right to left (R2), merges a power of a power; the
    exponent then reads `b * a` and must become `a * b` (R3). In `dh_agree`, each `rw [shared_key]`
    rewrites one side only (R4).
H3. `unfold shared pub` then `rw [← pow_mul, mul_comm]`; and `rw [shared_key, shared_key, mul_comm]`.
-/
