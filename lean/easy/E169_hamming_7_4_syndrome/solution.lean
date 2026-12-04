/- E169 | Hamming(7,4) codewords have zero syndrome | 2-3 min | ZMod 2, Matrix, *ᵥ, Pi.single, revert, decide, Matrix.mulVec_add, ECC, mathlib
GOAL
  Bits are `ZMod 2` = {0, 1} (`+` is XOR) and a 7-bit word is `c : Fin 7 → ZMod 2`. The parity-check
  matrix `H : Matrix (Fin 3) (Fin 7) (ZMod 2)` has as column `j` the binary expansion of `j + 1`; the
  syndrome of `c` is `H *ᵥ c` (matrix times column vector). `enc m` puts the 4 data bits `m` at
  positions 3, 5, 6, 7 (counted from 1) and parity bits at 1, 2, 4. `Pi.single j 1` is the word with a
  single `1` at position `j`: a flip of bit `j`. Prove: every codeword has syndrome `0`; a flip at `j`
  has syndrome column `j` of `H` (`fun i => H i j`); so a codeword with bit `j` flipped has syndrome
  column `j`, whatever the message: the syndrome locates the error.

GUIDE
  Entries R1–R5: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

open Matrix

namespace E169

-- BEGIN SPEC
-- Hamming(7,4) parity-check matrix: column `j` is `j + 1` in binary, least significant bit in row 0.
def H : Matrix (Fin 3) (Fin 7) (ZMod 2) :=
  !![1, 0, 1, 0, 1, 0, 1;
     0, 1, 1, 0, 0, 1, 1;
     0, 0, 0, 1, 1, 1, 1]

-- Encoder: data bits `m 0, m 1, m 2, m 3` at positions 3, 5, 6, 7 (1-indexed); the parity bits at
-- positions 1, 2, 4 make each row of `H` sum to zero.
def enc (m : Fin 4 → ZMod 2) : Fin 7 → ZMod 2 :=
  ![m 0 + m 1 + m 3, m 0 + m 2 + m 3, m 0, m 1 + m 2 + m 3, m 1, m 2, m 3]
-- END SPEC

/- SKELETON · codeword_syndrome
  1. Move the message out of the context into the goal:                    R1
  2. Check all 16 messages:                                                 R2
-/
-- BEGIN SPEC
theorem codeword_syndrome (m : Fin 4 → ZMod 2) : H *ᵥ enc m = 0 :=
-- END SPEC
  by
    revert m
    decide

/- SKELETON · single_error_syndrome
  1. Move the position out of the context into the goal:                   R1
  2. Check all 7 positions (R3 says what `Pi.single` means):                R2
-/
-- BEGIN SPEC
theorem single_error_syndrome (j : Fin 7) : H *ᵥ Pi.single j 1 = fun i => H i j :=
-- END SPEC
  by
    revert j
    decide

/- SKELETON · received_syndrome
  1. Split the syndrome of the sum into two syndromes:                     R4
  2. Evaluate each part with the two theorems above:                       rw [codeword_syndrome], rw [single_error_syndrome]
  3. Drop the zero vector:                                                  R5
-/
-- BEGIN SPEC
theorem received_syndrome (m : Fin 4 → ZMod 2) (j : Fin 7) :
    H *ᵥ (enc m + Pi.single j 1) = fun i => H i j :=
-- END SPEC
  by
    rw [Matrix.mulVec_add, codeword_syndrome, single_error_syndrome, zero_add]

end E169

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Both `ZMod 2` and the positions are finite, so the first two theorems are finite checks; but
    `decide` refuses a goal with a variable (`m`, `j`) in the context (R1, R2).
H2. `revert m` (or `revert j`), then `decide`. For the third theorem, do not decide again: the
    syndrome is linear, so split it (R4) and reuse the first two theorems.
H3. `rw [Matrix.mulVec_add, codeword_syndrome, single_error_syndrome, zero_add]`.
-/
