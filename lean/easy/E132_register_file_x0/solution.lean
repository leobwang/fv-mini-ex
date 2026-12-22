/- E132 | Register file with hardwired x0 | 2-3 min | computer architecture, RISC-V, register file, if-then-else, if_pos, if_neg, by_cases, Function.update, mathlib
GOAL
  A register file holds the current value of every CPU register. Here there are 8 registers, named by
  `Reg = Fin 8`, each holding an 8-bit word, `Word = BitVec 8`, so a register file is a function
  `rf : Reg → Word`. As in RISC-V, register `x0` (index `0`) is hardwired to zero, so a write to it is
  ignored. `wr rf rd v` is the register file after writing the value `v` to the destination register `rd`.
  Prove the three laws that say what a read returns after a write: a write to `x0` changes nothing;
  reading the register just written returns `v`; reading any other register `r` returns its old value.
BANNED: bv_decide

GUIDE
  Entries R1–R6: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib.Logic.Function.Basic

namespace E132

-- BEGIN SPEC
abbrev Reg := Fin 8
abbrev Word := BitVec 8

-- The register file after writing `v` to `rd`. A write to register 0 is dropped.
def wr (rf : Reg → Word) (rd : Reg) (v : Word) : Reg → Word :=
  if rd = 0 then rf else Function.update rf rd v
-- END SPEC

/- SKELETON · wr_x0
  1. Unfold `wr`:                                                           R1
       ⊢ (if 0 = 0 then rf else Function.update rf 0 v) = rf
  2. The condition `0 = 0` holds, so keep the `then` branch:                R2
-/
-- BEGIN SPEC
theorem wr_x0 (rf : Reg → Word) (v : Word) : wr rf 0 v = rf :=
-- END SPEC
  by
    rw [wr, if_pos rfl]

/- SKELETON · wr_same
  1. Unfold `wr`:                                                           R1
       ⊢ (if rd = 0 then rf else Function.update rf rd v) rd = v
  2. `h` says the condition is false, so keep the `else` branch:            R3
       ⊢ Function.update rf rd v rd = v
  3. Read the updated function at the updated register:                     R4
-/
-- BEGIN SPEC
theorem wr_same (rf : Reg → Word) (rd : Reg) (v : Word) (h : rd ≠ 0) : wr rf rd v rd = v :=
-- END SPEC
  by
    rw [wr, if_neg h, Function.update_self]

/- SKELETON · wr_other
  1. Unfold `wr`:                                                           R1
       ⊢ (if rd = 0 then rf else Function.update rf rd v) r = rf r
  2. Nothing says whether `rd = 0`, so split into two cases:                R5
  3. Case `h0 : rd = 0`, the write is dropped:                              R2
  4. Case `h0 : ¬rd = 0`, the write happens:                                R3
       ⊢ Function.update rf rd v r = rf r
     Read the updated function at a register that was not updated:          R6
-/
-- BEGIN SPEC
theorem wr_other (rf : Reg → Word) (rd r : Reg) (v : Word) (h : r ≠ rd) : wr rf rd v r = rf r :=
-- END SPEC
  by
    rw [wr]
    by_cases h0 : rd = 0
    · rw [if_pos h0]
    · rw [if_neg h0, Function.update_of_ne h]

end E132

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Unfold `wr` first (R1). Each goal then contains one `if rd = 0`. Ask what you know about `rd = 0`:
    true in `wr_x0`, false in `wr_same`, unknown in `wr_other`.
H2. A true condition is `if_pos` (R2), a false one is `if_neg` (R3), an unknown one needs `by_cases`
    first (R5). What is left is one read of `Function.update`: at the updated register (R4) or at
    another one (R6).
H3. `wr_x0`: the proof of `0 = 0` that `if_pos` wants is `rfl`.
    `wr_same`: `h : rd ≠ 0` is exactly the proof that `if_neg` wants.
    `wr_other`: after `rw [wr]`, write `by_cases h0 : rd = 0`; the second case ends with
    `rw [Function.update_of_ne h]`.
-/
