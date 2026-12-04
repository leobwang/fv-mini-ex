/- M322 | Write a SECDED(8,4) decoder | 10-15 min | ZMod 2, Matrix, *ᵥ, Pi.single, inductive result type, let, if-then-else, List.finRange, List.find?, match on Option, revert, decide, ECC, mathlib [R38]
GOAL
  Bits are `ZMod 2` = {0, 1} (`+` is XOR) and an 8-bit word is `r : Fin 8 → ZMod 2`. Positions are
  counted from 0 in Lean and from 1 in the Hamming layout: Lean position `j < 7` is Hamming position
  `j + 1`, and Lean position 7 is the extra overall-parity bit. The extended Hamming check matrix `H8`
  has the Hamming(7,4) checks of E169 as rows 0-2 and an all-ones row 3; the syndrome of `r` is
  `H8 *ᵥ r`. `enc8 m` encodes the 4 data bits `m : Fin 4 → ZMod 2`, `data r` reads them back from
  positions 2, 4, 5, 6, and `r + Pi.single j 1` is `r` with bit `j` flipped. Write
  `decode r : Res` (SECDED: single error correction, double error detection) and prove it: a
  codeword decodes to `.ok m`; a codeword with one flipped bit decodes to `.corrected m`; with two
  different flipped bits, to `.detected` (never a wrong message).

GUIDE
  Entries R1–R10: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

open Matrix

namespace M322

-- BEGIN SPEC
-- Extended Hamming(8,4) check matrix. Rows 0-2: the Hamming(7,4) checks on positions 0-6 (column `j`
-- is `j + 1` in binary, least significant bit in row 0), `0` at position 7. Row 3: overall parity.
def H8 : Matrix (Fin 4) (Fin 8) (ZMod 2) :=
  !![1, 0, 1, 0, 1, 0, 1, 0;
     0, 1, 1, 0, 0, 1, 1, 0;
     0, 0, 0, 1, 1, 1, 1, 0;
     1, 1, 1, 1, 1, 1, 1, 1]

-- Encoder: the Hamming(7,4) codeword (data `m 0, m 1, m 2, m 3` at positions 2, 4, 5, 6), then at
-- position 7 the overall parity bit `m 0 + m 1 + m 2`, the XOR of the first seven bits.
def enc8 (m : Fin 4 → ZMod 2) : Fin 8 → ZMod 2 :=
  ![m 0 + m 1 + m 3, m 0 + m 2 + m 3, m 0, m 1 + m 2 + m 3, m 1, m 2, m 3, m 0 + m 1 + m 2]

-- Data extractor: the four data bits of a word, read from positions 2, 4, 5, 6.
def data (r : Fin 8 → ZMod 2) : Fin 4 → ZMod 2 := ![r 2, r 4, r 5, r 6]

-- The decoder's verdict: no error seen, one error corrected (each with the data it delivers), or an
-- error detected that it cannot correct.
inductive Res where
  | ok (m : Fin 4 → ZMod 2)
  | corrected (m : Fin 4 → ZMod 2)
  | detected

-- Equality of verdicts, comparing the data bit by bit. Written out by hand: the instance that
-- `deriving DecidableEq` builds gets stuck inside `decide` on a function-valued field.
instance instDecidableEqRes : DecidableEq Res
  | .ok a, .ok b => decidable_of_iff (a = b) (by simp)
  | .corrected a, .corrected b => decidable_of_iff (a = b) (by simp)
  | .detected, .detected => isTrue rfl
  | .ok _, .corrected _ | .ok _, .detected | .corrected _, .ok _ | .corrected _, .detected
  | .detected, .ok _ | .detected, .corrected _ => isFalse (by simp)
-- END SPEC

/- SKELETON · decode
  On paper: design the decoder from the syndrome `s = H8 *ᵥ r` alone. A
  codeword has syndrome `0`, and a flip at `j` adds column `j` of `H8`,
  `fun i => H8 i j`, to the syndrome (E169). Work out `s` for no flip,
  for one flip at `j` and for two flips at `i ≠ j`. Which entry of `s`
  tells one flip from two? (Look at row 3 of `H8`.) Then fill in:
       received word        syndrome test        verdict
       codeword             …                    …
       one flip at j        …                    …  (flip which bit back?)
       two flips, i ≠ j     …                    …
  1. Name the syndrome:                                                     R1
  2. Branch on the tests of your table, one `if` per test:                  R2
  3. One flip: search the positions for the one whose column is `s`:        R3, R4
     match on the search result. Each arm returns a verdict; in the
     one-flip case, flip bit `j` back before reading the data:              R5, R6, R7
  4. Test on a few words before proving (each `example` is one word):      R8
-/
-- BEGIN SPEC
def decode (r : Fin 8 → ZMod 2) : Res :=
-- END SPEC
  -- WHY: one syndrome drives every branch; `s 3` is the parity of the number of flipped bits.
  let s := H8 *ᵥ r
  if s = 0 then .ok (data r)
  else if s 3 = 0 then .detected
  else
    -- WHY: flip bit `j` back BEFORE reading the data: the flipped bit may be a data bit.
    match (List.finRange 8).find? (fun j => (fun i => H8 i j) = s) with
    | some j => .corrected (data (r + Pi.single j 1))
    | none => .detected

/- SKELETON · decode_codeword
  On paper: 16 messages; for each, `decode` must reach its first branch.
  1. Move the message out of the context into the goal:                    R9
     checkpoint   ⊢ ∀ (m : Fin 4 → ZMod 2), decode (enc8 m) = Res.ok m
  2. Check all 16 messages:                                                 R10
-/
-- BEGIN SPEC
theorem decode_codeword (m : Fin 4 → ZMod 2) : decode (enc8 m) = .ok m :=
-- END SPEC
  by
    revert m
    decide

/- SKELETON · decode_single
  On paper: 16 messages × 8 positions = 128 received words.
  1. Move both variables into the goal:                                     R9
     checkpoint   ⊢ ∀ (m : Fin 4 → ZMod 2) (j : Fin 8), decode (enc8 m + Pi.single j 1) = Res.corrected m
  2. Check all 128 cases:                                                   R10
-/
-- BEGIN SPEC
theorem decode_single (m : Fin 4 → ZMod 2) (j : Fin 8) :
    decode (enc8 m + Pi.single j 1) = .corrected m :=
-- END SPEC
  by
    revert m j
    decide

/- SKELETON · decode_double
  On paper: 16 messages × 8 × 8 pairs (i, j); the 128 with `i = j` are
  excluded by `hij`, which `revert` carries into the goal as a premise.
  1. Move `m`, `i`, `j` into the goal (`hij` comes along):                 R9
     checkpoint   ⊢ ∀ (m : Fin 4 → ZMod 2) (i j : Fin 8), i ≠ j → decode (enc8 m + Pi.single i 1 + Pi.single j 1) = Res.detected
  2. Check all 1024 cases (5-10 s for a syndrome decoder; Traps):           R10
-/
-- BEGIN SPEC
theorem decode_double (m : Fin 4 → ZMod 2) (i j : Fin 8) (hij : i ≠ j) :
    decode (enc8 m + Pi.single i 1 + Pi.single j 1) = .detected :=
-- END SPEC
  by
    -- WHY: `decide` refuses free variables; reverting `i j` also reverts `hij`, which mentions them.
    revert m i j
    decide

end M322

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Decide from the syndrome `H8 *ᵥ r` alone: zero means no error; otherwise its row-3 bit is the
    parity of the number of flips, `1` for one flip and `0` for two (R1, R2). The three theorems are
    finite checks once `decode` is written: `revert` the variables, then `decide` (R9, R10).
H2. One flip at `j` gives the syndrome `fun i => H8 i j`, column `j`. Find `j` with
    `(List.finRange 8).find? (fun j => (fun i => H8 i j) = s)` (R3, R4), match on the `Option` (R5),
    and flip bit `j` back with `r + Pi.single j 1` before calling `data` (R6).
H3. `let s := H8 *ᵥ r` then
    `if s = 0 then .ok (data r) else if s 3 = 0 then .detected else match … with`
    `| some j => .corrected (data (r + Pi.single j 1)) | none => .detected`.
    Proofs: `revert m; decide`, `revert m j; decide`, `revert m i j; decide`.
-/
