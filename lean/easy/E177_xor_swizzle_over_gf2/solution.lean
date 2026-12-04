/- E177 | An XOR swizzle is an involution over GF(2) | 2-3 min | ZMod 2, GF(2), Matrix, !![..], *ᵥ, decide, ext, fin_cases, CharTwo, mathlib
GOAL
  GF(2) is `ZMod 2` = {0, 1}, where `+` is XOR (`1 + 1 = 0`). A 3-bit shared-memory offset `o` is the
  bit vector `v : Fin 3 → ZMod 2`, `v i` = bit `i` of `o`; a swizzle is a matrix `S` acting by `S *ᵥ v`
  (matrix times column vector). For CuTe's `Swizzle<1,0,2>` (bit 0 ^= bit 2) prove `S * S = 1` (`1` is
  the identity matrix), `S *ᵥ v = ![v 0 + v 2, v 1, v 2]` (`![a, b, c]` is the vector with entries
  a, b, c), and `S *ᵥ (S *ᵥ v) = v`: swizzling twice restores every offset.

GUIDE
  Entries R1–R10: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

open Matrix

namespace E177

-- BEGIN SPEC
-- CuTe `Swizzle<1,0,2>` on a 3-bit offset: `o ^ ((o & 0b100) >> 2)`, i.e. bit 0 ^= bit 2.
-- Row `i` of `S` marks the input bits that are XORed into output bit `i`.
def S : Matrix (Fin 3) (Fin 3) (ZMod 2) := !![1, 0, 1; 0, 1, 0; 0, 0, 1]
-- END SPEC

/- SKELETON · swizzle_sq
  1. Every entry is a concrete element of `ZMod 2`: let Lean compute both sides:   R1
-/
-- BEGIN SPEC
theorem swizzle_sq : S * S = 1 :=
-- END SPEC
  by decide

/- SKELETON · swizzle_mulVec
  One `simp` call does every step; name what it cannot find by itself.
  1. Unfold `S` into its literal:                                           simp [S]
  2. Literal matrix times `v` → one dot product per row (automatic):        R4
  3. Each dot product → a sum → three terms (name both):                    R5 → R6
  4. Evaluate the literal entries and the arithmetic, then compare the two
     vector literals entry by entry (automatic):                            R7, R8, R9
-/
-- BEGIN SPEC
theorem swizzle_mulVec (v : Fin 3 → ZMod 2) : S *ᵥ v = ![v 0 + v 2, v 1, v 2] :=
-- END SPEC
  by simp [S, dotProduct, Fin.sum_univ_three]

/- SKELETON · swizzle_twice
  1. Rewrite with `swizzle_mulVec` twice (first the outer `S *ᵥ`, then the
     inner one):                                                            rw [swizzle_mulVec]
  2. Vector equation → one goal per entry (the right side `v` is not a
     literal, so R9 cannot do it):                                          R2, R3
  3. Evaluate the literal entries; entry 0 becomes `v 0 + v 2 + v 2 = v 0`,
     XOR with bit 2 twice: give that lemma to `simp`:                       R7, R10
-/
-- BEGIN SPEC
theorem swizzle_twice (v : Fin 3 → ZMod 2) : S *ᵥ (S *ᵥ v) = v :=
-- END SPEC
  by
    rw [swizzle_mulVec, swizzle_mulVec]
    ext i
    -- WHY: entry 0 is `v 0 + v 2 + v 2 = v 0`; plain `simp` does not know `1 + 1 = 0`.
    fin_cases i <;> simp [CharTwo.add_cancel_right]

end E177

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. `S * S = 1` mentions no variable, so Lean can just compute it (R1). The other two mention `v`,
    so `decide` cannot help: compute `S *ᵥ v` as dot products and sums with `simp` (R4–R9).
H2. Plain `simp [S]` stops at `vecHead`/`vecTail`, and `simp [S, dotProduct]` stops at `∑`: name
    `dotProduct` and `Fin.sum_univ_three` (R5, R6). For `swizzle_twice`, use `swizzle_mulVec` instead
    of unfolding `S` again, then go entry by entry (R2, R3); the one fact left is `v 0 + v 2 + v 2 = v 0`.
H3. `decide`; `simp [S, dotProduct, Fin.sum_univ_three]`;
    `rw [swizzle_mulVec, swizzle_mulVec]; ext i; fin_cases i <;> simp [CharTwo.add_cancel_right]`.
-/
