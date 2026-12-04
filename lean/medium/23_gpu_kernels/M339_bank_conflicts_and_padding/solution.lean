/- M339 | Bank conflicts: odd strides and the +1 padding trick | 15-20 min | GPU kernels, shared-memory banks, Function.Injective, Nat.ModEq, Nat.Coprime, by_contra, omega, Fin.ext, mathlib
GOAL
  Shared memory has 32 banks of 4-byte words: the word at word address `a` sits in bank
  `bank a = a % 32`. A warp is 32 lanes `l : Fin 32`; in one shared-memory instruction lane `l`
  touches the word `addr l`. The access is `ConflictFree` (served in one transaction) when the 32
  lanes hit 32 different banks, i.e. `l ↦ bank (addr l)` is injective. Named subset: no 64-bit bank
  mode and no broadcast rule (two lanes on the same word count as a conflict).
  Part 1: the strided read `smem[base + s * lane]` is conflict-free iff the stride `s` is odd.
  Part 2: the shared-memory matrix transpose kernel stages a `32 × P` row-major tile (row pitch
  `P`: `tile[r][c]` is word `c + P * r`) and reads it by column (lane `l` reads `tile[l][c]`). With
  the padded pitch `P = 33` that read is conflict-free, while with `P = 32` every lane hits bank
  `bank c` (a 32-way conflict).

GUIDE
  Entries R1–R18: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M339

-- BEGIN SPEC
-- `bank = (byte_addr / 4) % 32`: 32 banks of 4-byte words. `a` is a WORD address, so the bank is
-- `a % 32`.
def bank (a : ℕ) : ℕ := a % 32

-- One warp-wide shared-memory instruction, lane `l` touching word `addr l`, is one transaction
-- (no bank conflict) when the 32 lanes hit 32 different banks.
def ConflictFree (addr : Fin 32 → ℕ) : Prop :=
  Function.Injective fun l => bank (addr l)

-- `x = smem[base + s * lane];` with `lane = threadIdx.x % 32`: a strided warp read. The column
-- read of the transpose kernel below is this read with stride `s` = the tile's row pitch.
def strided (base s : ℕ) (l : Fin 32) : ℕ := base + s * l.val

-- Shared-memory matrix transpose (NVIDIA's `transpose.cu`, "An Efficient Matrix Transpose in
-- CUDA C/C++", `TILE_DIM = 32`): `__shared__ float tile[TILE_DIM][P];`. Element `tile[r][c]` is
-- word `c + P * r` (row-major, row pitch P). `transposeCoalesced` has the plain pitch
-- `P = TILE_DIM = 32`; `transposeNoBankConflicts` pads it to `P = TILE_DIM + 1 = 33`.
def tileAddr (P r c : ℕ) : ℕ := c + P * r
-- END SPEC

/- SKELETON · strided_conflictFree_iff
  Split the `↔`:                                                                            R1
  (→) conflict-free ⇒ odd, by contradiction with lanes 0 and 16:
    1. Take `h : ConflictFree …` (intro h), then assume `¬ s % 2 = 1`; goal `False`:        R2
    2. Prove that the two lanes collide,
         `hcol : bank (strided base s 0) = bank (strided base s 16)`:
       unfold `bank`, `strided`, then `omega` (16·s is a multiple of 32 when s is even)    R3, R4
    3. Injectivity turns `hcol` into `(0 : Fin 32) = 16`, which `decide` refutes:           R5, R6
  (←) odd ⇒ conflict-free:
    4. Take the odd stride `hs`, two lanes `a b`, and their equal banks `hab`:              R7
    5. Unfolded, `hab` reads `(base + s * ↑a) % 32 = (base + s * ↑b) % 32` (to see it:
       `simp only [bank, strided] at hab`, R8; not needed). That already IS the
       congruence `base + s * ↑a ≡ base + s * ↑b [MOD 32]`, so cancel `base` in it:
         `have h1 : s * ↑a ≡ s * ↑b [MOD 32] := …`                                         R9, R10
    6. `hc : Nat.Coprime 32 s`, from `hs` (odd → coprime to 2 → coprime to 2 ^ 5 = 32):     R11 → R12 → R13
    7. Cancel `s` with `hc`:  `↑a ≡ ↑b [MOD 32]`                                            R14
    8. `a = b` in `Fin 32` → `↑a = ↑b` in `ℕ`; both are < 32, so the congruence is
       an equality:                                                                         R16, R15
-/
-- BEGIN SPEC
theorem strided_conflictFree_iff (base s : ℕ) : ConflictFree (strided base s) ↔ s % 2 = 1 :=
-- END SPEC
  by
    constructor
    · intro h
      by_contra hs
      have hcol : bank (strided base s 0) = bank (strided base s 16) := by
        simp only [bank, strided]
        -- WHY: `s * 16` is linear (a numeral factor), and `¬ s % 2 = 1` makes it a multiple of 32.
        omega
      -- WHY: `h hcol : (0 : Fin 32) = 16`, a closed false statement that `decide` refutes.
      exact absurd (h hcol) (by decide)
    · intro hs a b hab
      -- WHY: unfolded, `hab` is `(base + s * ↑a) % 32 = (base + s * ↑b) % 32`, and `x ≡ y [MOD 32]`
      -- is by definition `x % 32 = y % 32`: `hab` already is a congruence.
      have h1 : s * a.val ≡ s * b.val [MOD 32] := Nat.ModEq.add_left_cancel' base hab
      -- WHY: `Nat.Coprime (2 ^ 5) s` is accepted as `Nat.Coprime 32 s`: `2 ^ 5` computes to `32`.
      have hc : Nat.Coprime 32 s :=
        Nat.Coprime.pow_left 5 (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hs))
      apply Fin.ext
      exact Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.cancel_left_of_coprime hc h1) a.isLt b.isLt

/- SKELETON · column_read_padding
  1. Split the `∧`:                                                                         refine ⟨?_, ?_⟩
  2. Padded pitch 33: Part 1 at `base := c`, `s := 33`, used right to left, with
     `33 % 2 = 1` by `rfl`. `exact` unfolds `tileAddr` and `strided` to see that
     `fun l => tileAddr 33 ↑l c` is `strided c 33`:                                         R17
  3. Pitch 32: take a lane `l` (intro l), then unfold `bank` and `tileAddr`:                R3
  4. Drop the multiple `32 * ↑l`; the rewrite closes the goal:                              R18
  (Step 2 can also be done by unfolding everything and `omega`, because the stride is the numeral
  33; that route is not open for Part 1, where the stride `s` is a variable.)
-/
-- BEGIN SPEC
-- `odata[…] = tile[threadIdx.x][threadIdx.y + j];` in the transpose kernels: lane `l` reads
-- column `c` (= `threadIdx.y + j`) of row `l`, word `tileAddr P l c`.
theorem column_read_padding (c : ℕ) :
    ConflictFree (fun l => tileAddr 33 l c) ∧ ∀ l : Fin 32, bank (tileAddr 32 l c) = bank c :=
-- END SPEC
  by
    refine ⟨?_, ?_⟩
    · -- WHY: `exact` unfolds `tileAddr` and `strided`: both functions are `fun l => c + 33 * ↑l`.
      exact (strided_conflictFree_iff c 33).2 rfl
    · intro l
      simp only [bank, tileAddr]
      rw [Nat.add_mul_mod_self_left]

end M339

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. (→): if `s` is even, find two lanes with the same bank. (←): equal banks give a congruence
    mod 32; cancel `base`, then cancel `s`, which needs `s` coprime to 32. Part 2 (pitch 33) is
    Part 1 with stride 33.
H2. (→): lanes 0 and 16 (`16 * s` is a multiple of 32 when `s` is even): `simp only [bank, strided]`
    and `omega` prove they collide, then `exact absurd (h hcol) (by decide)`. (←):
    `intro hs a b hab`, then `Nat.ModEq.add_left_cancel' base hab` (R9: `hab` is already a congruence)
    and `Nat.ModEq.cancel_left_of_coprime`. Pitch 32: `rw [Nat.add_mul_mod_self_left]`.
H3. `have hc : Nat.Coprime 32 s := Nat.Coprime.pow_left 5 (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hs))`,
    then `apply Fin.ext; exact Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.cancel_left_of_coprime hc h1) a.isLt b.isLt`.
    Part 2: `refine ⟨(strided_conflictFree_iff c 33).2 rfl, ?_⟩`, then
    `intro l; simp only [bank, tileAddr]; rw [Nat.add_mul_mod_self_left]`.
-/
