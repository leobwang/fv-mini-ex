/- M340 | XOR-swizzled shared memory: conflict-free rows and columns | 15-20 min | CUDA shared memory banks, XOR swizzle, Nat xor ^^^, Function.Injective, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt, Nat.xor_lt_two_pow, Nat.xor_right_injective, Nat.xor_left_injective, Fin.ext, congrArg, Nat.add_mul_div_left, Prod.ext, mathlib
GOAL
  Word `a` is in bank `a % 2^k`. A 2^k × 2^k tile stores (row r, col c) at `(c ^^^ r) + 2^k * r` (`swz`;
  `^^^` is bitwise XOR) or `c + 2^k * r` (`plain`). Prove (r, c) is in bank `c ^^^ r`; swizzled column and
  row reads are conflict-free (lane ↦ bank injective); plain column reads all hit bank `c`; `swz` is injective.

GUIDE
  Entries R1–R16: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M340

-- BEGIN SPEC
-- `bank = (byte_addr / 4) % 32`: on word addresses `a` with 2^k banks, word `a` is in bank `a % 2^k`.
def bank (k a : ℕ) : ℕ := a % 2 ^ k

-- CUTLASS/Triton XOR swizzle, `smem[r*W + (c ^ r)] = tile[r][c]` with W = 2^k: element (r, c) is
-- stored at word `(c ^^^ r) + 2^k * r` (offset + width * row).
def swz (k r c : ℕ) : ℕ := (c ^^^ r) + 2 ^ k * r

-- The unswizzled row-major tile, `smem[r*W + c] = tile[r][c]`.
def plain (k r c : ℕ) : ℕ := c + 2 ^ k * r
-- END SPEC

/- SKELETON · bank_swz (Part 1)
  1. Unfold `bank` and `swz`:                                               R1
  2. Drop the row term `2^k * r` from the remainder:                        R2
  3. `c ^^^ r < 2^k`, so the remainder is `c ^^^ r` itself; the
     rewrite closes the goal:                                               R3 with R4, R5
-/
-- BEGIN SPEC
-- One thread touching element (r, c) of the swizzled tile hits bank `c ^ r`.
theorem bank_swz (k : ℕ) (r c : Fin (2 ^ k)) : bank k (swz k r c) = c ^^^ r :=
-- END SPEC
  sorry

/- SKELETON · col_conflict_free (Part 2)
  1. Two lanes `a b` and `h`: they hit the same bank:                      R6
  2. Rewrite both sides of `h` with `bank_swz`; `simp only` also reduces
     the `(fun l => …) a` that `rw` cannot see into:                       R7 with bank_swz
  3. Cancel the common `c ^^^` on the left:                                R8
  4. Equal values → equal lanes:                                           R10
-/
-- BEGIN SPEC
-- Column read `v = smem[l*W + (c ^ l)]`: lane `l` reads element (l, c); distinct lanes, distinct banks.
theorem col_conflict_free (k : ℕ) (c : Fin (2 ^ k)) :
    Function.Injective (fun l : Fin (2 ^ k) => bank k (swz k l c)) :=
-- END SPEC
  sorry

/- SKELETON · row_conflict_free (Part 3)
  As `col_conflict_free`; now the lane is the left operand of `^^^`:       R6, R7, R9, R10
-/
-- BEGIN SPEC
-- Row read `v = smem[r*W + (l ^ r)]`: lane `l` reads element (r, l).
theorem row_conflict_free (k : ℕ) (r : Fin (2 ^ k)) :
    Function.Injective (fun l : Fin (2 ^ k) => bank k (swz k r l)) :=
-- END SPEC
  sorry

/- SKELETON · plain_col_conflict (Part 4)
  1. Unfold `bank` and `plain`:                                             R1
  2. Drop the row term, then `c < 2^k`; the rewrite closes the goal:        R2, R3 with R5
-/
-- BEGIN SPEC
-- Without the swizzle, lane `l` of a column read `smem[l*W + c]` hits bank `c`, whatever `l` is:
-- all 2^k lanes are serialised on one bank (a 2^k-way conflict).
theorem plain_col_conflict (k : ℕ) (c l : Fin (2 ^ k)) : bank k (plain k l c) = c :=
-- END SPEC
  sorry

/- SKELETON · swz_injective (Part 5)
  1. Two elements (r, c), (r', c') and `h`: same word address:             R11
  2. Decode the row: `have hr : (r : ℕ) = r'`. Divide `h` by 2^k (R12),
     then one `simp only … at hd` that unfolds `swz`, splits off the row
     and drops the offset on BOTH sides (it also reduces the
     `(fun p => …) (r, c)` in `hd`), and `Nat.zero_add`:                   R12, R7 with R13, R15, R14, R4, R5
  3. Decode the bank: apply `bank k` to `h` (R12); `bank_swz` on both
     sides, then `hr`, gives `c ^^^ r' = c' ^^^ r'`:                       R12, R7 with bank_swz
  4. Cancel `^^^ r'` and rebuild the pair:                                 R9, R16, R10
-/
-- BEGIN SPEC
-- No two elements of the tile share a word: the swizzled store map is injective.
theorem swz_injective (k : ℕ) :
    Function.Injective (fun p : Fin (2 ^ k) × Fin (2 ^ k) => swz k p.1 p.2) :=
-- END SPEC
  sorry

end M340

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. A word address `a` decodes two ways: its bank `a % 2^k` and its row `a / 2^k`. For `swz` the offset
    `c ^^^ r` is below 2^k, so the bank is `c ^^^ r` and the row is `r`. Conflict-freedom is then "XOR
    with a fixed number is injective". On hardware (k = 5) Part 2 reads `col_conflict_free 5 c`.
H2. Part 1 (`bank_swz`): unfold, drop the row term (R2), then R3 needs a bound on `↑c ^^^ ↑r`.
    Parts 2 and 3 (`col_conflict_free`, `row_conflict_free`): rewrite `h` with Part 1, cancel the fixed
    operand of `^^^` (R8 or R9), finish with `Fin.ext`. Part 5 (`swz_injective`): read the row off
    `congrArg (· / 2 ^ k) h` and the bank off `congrArg (bank k) h`.
H3. The bound: `Nat.xor_lt_two_pow c.isLt r.isLt : ↑c ^^^ ↑r < 2 ^ k`. In Part 2, after the rewrite,
    `h : ↑c ^^^ ↑a = ↑c ^^^ ↑b`. In Part 5 the two facts to reach are `hr : (r : ℕ) = r'` (the row
    decode needs `Nat.add_mul_div_left _ _ (Nat.two_pow_pos k)` and one `Nat.div_eq_of_lt` per side)
    and `hb : ↑c ^^^ ↑r' = ↑c' ^^^ ↑r'`; then rebuild the pair with `Prod.ext`.
-/
