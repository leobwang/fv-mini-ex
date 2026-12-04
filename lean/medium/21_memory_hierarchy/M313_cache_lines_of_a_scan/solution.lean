/- M313 | Cache lines touched by a scan | 15-20 min | cache lines, Finset.image, Finset.Icc, Finset.ext, rintro, Nat division, Nat.div_eq_iff, omega, mathlib
GOAL
  Memory is a sequence of words with ℕ addresses. A cache line holds `B > 0` words, and address `x`
  lies in line `x / B` (ℕ division rounds down). A scan reads the `L` words `a, a+1, …, a+L-1`, and
  `scanLines B a L` is the set of lines it touches. Prove: (1) for `L > 0` they are exactly the lines
  `a / B, …, (a+L-1) / B` (`Finset.Icc`); (2) their number `.card` satisfies
  `card * B ≤ L + 2 * B - 1`, that is at most ⌈L/B⌉ + 1 lines, stated without dividing by `B`;
  (3) an aligned scan (`B ∣ a`, `B ∣ L`) touches exactly `L / B` lines, the scan bound of the
  ideal-cache model.

GUIDE
  Entries R1–R24: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M313

-- BEGIN SPEC
-- The lines touched when the words a, a+1, …, a+L-1 are read, with B words per line.
def scanLines (B a L : ℕ) : Finset ℕ := (Finset.Ico a (a + L)).image (· / B)
-- END SPEC

/- SKELETON · scanLines_eq_Icc
  1. Set equation → membership of one line `ℓ`; unfold `scanLines` and
     turn the three memberships into inequalities:                         R1, simp only [scanLines, R2, R3, R4]
  2. Split the `↔` into two directions:                                    R5
  3. (→) Take the address `x` apart; `x / B` replaces `ℓ`:                   R6
       both bounds are division monotone in the numerator                  R8, R13 for `x ≤ a + L - 1`
  4. (←) Take the two bounds apart into `h1 : a / B ≤ ℓ`, `h2 : ℓ ≤ …`:     R6
       floor facts first: R9 on `a`, R10 on `a + L - 1`,
       R11 on `h1` and on `h2` (factor `B`)                                R9, R10, R11
       give the witness address `w`: the first word of line `ℓ`, but
       not below `a` (clamp with `max`, which omega understands);
       one goal per condition on `w`:                                      R7
       the two range goals                                                 R13
       the line goal `w / B = ℓ`                                           R12, R13
-/
-- BEGIN SPEC
theorem scanLines_eq_Icc (B a L : ℕ) (hB : 0 < B) (hL : 0 < L) :
    scanLines B a L = Finset.Icc (a / B) ((a + L - 1) / B) :=
-- END SPEC
  by
    ext ℓ
    simp only [scanLines, Finset.mem_image, Finset.mem_Ico, Finset.mem_Icc]
    constructor
    · rintro ⟨x, ⟨hax, hxL⟩, rfl⟩
      exact ⟨Nat.div_le_div_right hax, Nat.div_le_div_right (by omega)⟩
    · rintro ⟨h1, h2⟩
      have lo := Nat.lt_div_mul_add (a := a) hB
      have lo' := Nat.mul_le_mul_right B h1
      have hi := Nat.div_mul_le_self (a + L - 1) B
      have hi' := Nat.mul_le_mul_right B h2
      -- WHY: `ℓ * B` alone can lie below `a` (first line), so clamp the witness at `a`.
      refine ⟨max a (ℓ * B), ⟨?_, ?_⟩, ?_⟩
      · omega
      · omega
      · rw [Nat.div_eq_iff hB]
        omega

/- SKELETON · scanLines_card_le
  1. Use Part 1, then count the interval:                                   rw [scanLines_eq_Icc …], R14
  2. Multiply the count out, so that only line starts `ℓ * B` remain:       R15, R16
  3. Floor facts for the first address `a` and the last `a + L - 1`:        R9, R10
  4. Finish:                                                                R13
-/
-- BEGIN SPEC
theorem scanLines_card_le (B a L : ℕ) (hB : 0 < B) (hL : 0 < L) :
    (scanLines B a L).card * B ≤ L + 2 * B - 1 :=
-- END SPEC
  by
    rw [scanLines_eq_Icc B a L hB hL, Nat.card_Icc]
    -- WHY: omega reads `(… - a / B) * B` as one unknown, so distribute the product first.
    rw [Nat.sub_mul, Nat.add_mul]
    have lo := Nat.lt_div_mul_add (a := a) hB
    have hi := Nat.div_mul_le_self (a + L - 1) B
    omega

/- SKELETON · scanLines_card_aligned
  1. Replace `a` and `L` by multiples of `B`:                               R18 (twice)
  2. Split on the number of lines `m` in `L = B * m`:                       R19
  3. m = 0: the scan is empty:                                              simp [scanLines]
  4. m = n + 1: Part 1 (its `0 < L` by R21), count:                        rw [scanLines_eq_Icc …], R14
       cancel both `B * p / B` and `B * (n + 1) / B`:                      R20 (twice)
       e : B * p + B * (n + 1) - 1 = (B - 1) + B * (p + n)                 proof: R22, R23, R13
       rw [e], pull out the whole lines, drop the last partial line:       R17, R24
       finish (no division is left)                                        R13
-/
-- BEGIN SPEC
theorem scanLines_card_aligned (B a L : ℕ) (hB : 0 < B) (ha : B ∣ a) (hL : B ∣ L) :
    (scanLines B a L).card = L / B :=
-- END SPEC
  by
    obtain ⟨p, rfl⟩ := ha
    obtain ⟨m, rfl⟩ := hL
    rcases m with _ | n
    · simp [scanLines]
    · rw [scanLines_eq_Icc B _ _ hB (Nat.mul_pos hB (by omega)), Nat.card_Icc,
        Nat.mul_div_cancel_left p hB, Nat.mul_div_cancel_left (n + 1) hB]
      have e : B * p + B * (n + 1) - 1 = (B - 1) + B * (p + n) := by
        rw [Nat.mul_add_one, Nat.mul_add]
        omega
      rw [e, Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt (by omega)]
      omega

end M313

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Part 1 is a set equation: prove it one line `ℓ` at a time (R1). The hard direction is (←): for a
    line between `a / B` and `(a + L - 1) / B`, name an address of the scan that lies in it.
H2. The witness is `max a (ℓ * B)`. Prove `w / B = ℓ` with `rw [Nat.div_eq_iff hB]` (R12), which turns
    it into `ℓ * B ≤ w ∧ w ≤ ℓ * B + B - 1`; omega closes that once you have `a < a / B * B + B`,
    `a / B * B ≤ ℓ * B` and `ℓ * B ≤ (a + L - 1) / B * B ≤ a + L - 1` (R9–R11). Parts 2 and 3 start
    with `rw [scanLines_eq_Icc …, Nat.card_Icc]`.
H3. Part 2: `rw [Nat.sub_mul, Nat.add_mul]` turns the goal into
    `(a + L - 1) / B * B + 1 * B - a / B * B ≤ L + 2 * B - 1`; add R9 for `a` and R10 for
    `a + L - 1`, then `omega`. Part 3: `obtain ⟨p, rfl⟩ := ha`, `obtain ⟨m, rfl⟩ := hL`,
    `rcases m with _ | n`; in the `n + 1` case rewrite with `e` (from
    `rw [Nat.mul_add_one, Nat.mul_add]; omega`), then `Nat.add_mul_div_left _ _ hB` and
    `Nat.div_eq_of_lt (by omega)`.
-/
