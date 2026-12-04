/- H191 | Extended Hamming codes are SECDED (and (72,64) is one) | 75-105 min | ZMod 2, Pi.single, Finset.sum, Nat.testBit, List.finRange, List.find?, Fin.castLE, linearity, by_cases, rcases h :, cases, obtain, by_contra, push Not, ECC, SECDED, mathlib
GOAL
  Bits are `ZMod 2` = {0, 1} (`+` is XOR). The extended Hamming code with `r` check rows has words
  `c : Fin (2 ^ r) → ZMod 2` of `2 ^ r` bits. Positions are counted from 0 in Lean: Lean position
  `j ≥ 1` is Hamming position `j` (counted from 1), and Lean position 0 holds the extra
  overall-parity bit. Check row `i : Fin r` XORs the bits at the positions `j` whose binary digit `i`
  is 1 (`Nat.testBit j i`): that is `syn r c i`, the syndrome. `par r c` XORs all bits. `c` is a
  codeword (`IsCode r c`) when the syndrome and the parity are 0. `Pi.single j 1` is a flip of bit
  `j`. `decode` returns `.ok`, `.corrected j` (one error, at position `j`) or `.detected`. Prove
  SECDED (single error correction, double error detection) for every `r`: a codeword decodes to
  `.ok`, a codeword with one flip at `j` to `.corrected j`, and one with flips at two different
  positions to `.detected`. Then the shortened extended Hamming (72,64) code: one SECDED code that
  fits the 72-bit word (64 data + 8 check bits) of a JEDEC DDR4 ECC DIMM. The JEDEC subset used is
  only that 72-bit layout; JEDEC does not fix the check code, which is the memory controller's
  choice (often a Hsiao code, not modeled here). A word is `c : Fin 72 → ZMod 2`, zero-padded to the
  128 positions of `r = 7` (`pad c`); its check bits sit at positions 0, 1, 2, 4, 8, 16, 32, 64, all
  below 72, which leaves 64 data bits (not proved here). Prove the same three facts for it; a flip
  at `j : Fin 72` is corrected at `Fin.castLE _ j`, the same `j` as a position of `Fin (2 ^ 7)`.

GUIDE
  Entries R1–R36: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace H191

-- BEGIN SPEC
-- The syndrome: check row `i` XORs the bits at the positions whose binary digit `i` is 1.
def syn (r : ℕ) (c : Fin (2 ^ r) → ZMod 2) (i : Fin r) : ZMod 2 :=
  ∑ j : Fin (2 ^ r), if (j : ℕ).testBit i then c j else 0

-- The overall parity: the XOR of all bits.
def par (r : ℕ) (c : Fin (2 ^ r) → ZMod 2) : ZMod 2 :=
  ∑ j : Fin (2 ^ r), c j

-- Codewords: every check row and the overall parity are 0.
def IsCode (r : ℕ) (c : Fin (2 ^ r) → ZMod 2) : Prop :=
  syn r c = 0 ∧ par r c = 0

-- The decoder's verdict: no error seen, one error corrected at position `j`, or an error detected.
inductive Res (n : ℕ) where
  | ok
  | corrected (j : Fin n)
  | detected
  deriving DecidableEq

-- The decoder. Parity 1 (an odd number of flips): search positions 0, 1, … for the first `j`
-- whose binary digits equal the syndrome, and correct there. Parity 0: `.ok` if the syndrome is 0,
-- else `.detected` (an even, nonzero number of flips).
def decode (r : ℕ) (y : Fin (2 ^ r) → ZMod 2) : Res (2 ^ r) :=
  if par r y = 1 then
    match (List.finRange (2 ^ r)).find?
        (fun j : Fin (2 ^ r) => decide (∀ i : Fin r, ((j : ℕ).testBit i ↔ syn r y i = 1))) with
    | some j => .corrected j
    | none => .detected
  else if syn r y = 0 then .ok else .detected

-- The (72,64) word: 72 bits, zero-padded to the 128 positions of the `r = 7` code.
def pad (y : Fin 72 → ZMod 2) : Fin (2 ^ 7) → ZMod 2 :=
  fun k => if h : (k : ℕ) < 72 then y ⟨k, h⟩ else 0
-- END SPEC

/- SKELETON · syn_par_add   (milestone 1: used by secded)
  On paper: a check row and the parity are sums (XORs) over the positions. The sum of
  `c j + e j` is the sum of `c j` plus the sum of `e j`, and inside an `if` the `+` splits too:
  `if p then a + b else 0 = (if p then a else 0) + (if p then b else 0)`.
  1. Split the `∧`:                                                                   constructor
  2. Syndrome. Both sides are functions of the row: `funext i`. Evaluate the sum of the two
     functions at `i` (R2 on the right side), then unfold `syn` three times, once per word
     (`c + e`, `c`, `e`):                                                                   R2, R1
       checkpoint   ⊢ (∑ j, if (↑j).testBit ↑i = true then (c + e) j else 0) =
                        (∑ j, if (↑j).testBit ↑i = true then c j else 0) +
                          ∑ j, if (↑j).testBit ↑i = true then e j else 0
     `(c + e) j` sits under the binder `j` of the sum, where `rw` cannot reach: `simp only` with
     R2 can (R3); then split the `if` (R4, also by `simp only`):                           R3, R4
       checkpoint   ⊢ ∑ x, ((if (↑x).testBit ↑i = true then c x else 0) +
                          if (↑x).testBit ↑i = true then e x else 0) = …   (right side unchanged)
     One sum of sums is two sums:                                                              R5
  3. Parity: unfold `par` three times (R1), `simp only` with R2 (R3):                     R1, R3
       checkpoint   ⊢ ∑ x, (c x + e x) = ∑ j, c j + ∑ j, e j
     then R5.
-/
-- MILESTONE (optional: change or delete)
theorem syn_par_add (r : ℕ) (c e : Fin (2 ^ r) → ZMod 2) :
    syn r (c + e) = syn r c + syn r e ∧ par r (c + e) = par r c + par r e := by
  constructor
  · funext i
    rw [Pi.add_apply, syn, syn, syn]
    -- WHY: `(c + e) j` sits under the binder of the sum, where `rw` cannot rewrite.
    simp only [Pi.add_apply]
    simp only [ite_add_zero]
    rw [Finset.sum_add_distrib]
  · rw [par, par, par]
    simp only [Pi.add_apply]
    rw [Finset.sum_add_distrib]

/- SKELETON · syn_par_single   (milestone 2: used by secded)
  On paper: `Pi.single j 1` has one 1, at position `j`. Row `i` of the syndrome adds the bits at
  the positions with binary digit `i` set: only position `j` can contribute a 1, and it does
  exactly when digit `i` of `j` is 1. The parity adds all bits: 1.
  1. constructor; then `funext i` for the syndrome.
  2. Syndrome: unfold `syn` (R1), then keep only the term `k = j` of the sum, at the member
     `Finset.mem_univ j` (R6). Two goals:                                                  R1, R6
       checkpoint   ⊢ (if (↑j).testBit ↑i = true then Pi.single j 1 j else 0) =
                        if (↑j).testBit ↑i = true then 1 else 0
       checkpoint   ⊢ ∀ b ∈ Finset.univ, b ≠ j →
                        (if (↑b).testBit ↑i = true then Pi.single j 1 b else 0) = 0
     first goal: the bit at `j` is 1:                                                          R7
     second goal: `intro b _ hb`; the bit at `b ≠ j` is 0 (R8 on hb), and then both branches
     of the `if` are 0:                                                                    R8, R9
  3. Parity: unfold `par` (R1); the sum of a single is `if j ∈ univ then 1 else 0` (R10); take
     the `then` branch with R11 on `Finset.mem_univ j`.                               R1, R10, R11
-/
-- MILESTONE (optional: change or delete)
theorem syn_par_single (r : ℕ) (j : Fin (2 ^ r)) :
    syn r (Pi.single j 1) = (fun i : Fin r => if (j : ℕ).testBit i then (1 : ZMod 2) else 0) ∧
    par r (Pi.single j 1) = 1 := by
  constructor
  · funext i
    rw [syn, Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
    · rw [Pi.single_eq_same]
    · intro b _ hb
      rw [Pi.single_eq_of_ne hb, ite_self]
  · rw [par, Finset.sum_pi_single', if_pos (Finset.mem_univ j)]

/- SKELETON · eq_of_testBit   (milestone 3: used by find_eq_some and secded)
  On paper: `a, b < 2 ^ r`, so every binary digit `t ≥ r` of both is 0, and the digits `t < r`
  agree by `h`. Two numbers whose digits all agree are equal. With r = 3: a = 5 = 101₂ and
  b = 5 agree at t = 0, 1, 2 by h, and at t = 3, 4, … both digits are 0.
  1. Equality in `Fin` is equality of the values in ℕ:                                       R13
  2. Equal digits everywhere give equal numbers; `intro t`:                                  R14
       checkpoint   t : ℕ ⊢ (↑a).testBit t = (↑b).testBit t
  3. Split on `t < r`:                                                                       R15
     t < r: `h` at the element `⟨t, ht⟩ : Fin r`:                                           R16
     ¬t < r: first `have hr : 2 ^ r ≤ 2 ^ t` (R17); then R18 twice, once on `a` and once on
     `b`, each with the side goal `↑a < 2 ^ t` (resp. `↑b`) closed by `omega`, which combines
     `hr` with the `Fin` bound `↑a < 2 ^ r`:                                           R17, R18
-/
-- MILESTONE (optional: change or delete)
theorem eq_of_testBit (r : ℕ) (a b : Fin (2 ^ r))
    (h : ∀ t : Fin r, (a : ℕ).testBit t = (b : ℕ).testBit t) : a = b := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro t
  by_cases ht : t < r
  · exact h ⟨t, ht⟩
  · -- WHY: digits at or above `r` vanish for both numbers, since they are below `2 ^ r ≤ 2 ^ t`.
    have hr : 2 ^ r ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]

/- SKELETON · find_eq_some   (milestone 4: used by secded)
  On paper: the search tests positions 0, 1, 2, … and returns the first `k` whose digits match
  `s`. Position `j` matches, so the search finds something; what it finds has the same `r` low
  digits as `j`, so it is `j` (milestone 3). With r = 2 and s = (1, 0) (row 0 first): positions
  0 = 00₂, 1 = 01₂ — match at 1, so `some 1`.
  1. Name the search result `h` and split on it: `rcases h : (List.finRange (2 ^ r)).find? (…)
     with _ | k`, with the predicate written out as in the goal:                             R19
  2. none: no position passes the test (R20 at h):                                           R20
       checkpoint   h : ∀ x ∈ List.finRange (2 ^ r),
                        ¬decide (∀ (i : Fin r), (↑x).testBit ↑i = true ↔ s i = 1) = true
     apply it at x := j (R21 gives `j ∈ List.finRange (2 ^ r)`), drop the `decide` (R22 at the
     result), and it contradicts hj:                                                 R21, R22, R23
  3. some k: `k` passes the test (R24), drop the `decide` (R22 at hk):                  R24, R22
       checkpoint   hk : ∀ (i : Fin r), (↑k).testBit ↑i = true ↔ s i = 1 ⊢ some k = some j
     milestone 3 gives `k = j`; its hypothesis at each digit `t`, a `Bool` equation, becomes
     an `↔` (R25), and `rw [hk t, hj t]` closes it. `rw [eq_of_testBit r k j …]` then closes
     the goal.                                                                                 R25
-/
-- MILESTONE (optional: change or delete)
theorem find_eq_some (r : ℕ) (s : Fin r → ZMod 2) (j : Fin (2 ^ r))
    (hj : ∀ i : Fin r, ((j : ℕ).testBit i ↔ s i = 1)) :
    (List.finRange (2 ^ r)).find?
      (fun k : Fin (2 ^ r) => decide (∀ i : Fin r, ((k : ℕ).testBit i ↔ s i = 1))) = some j := by
  rcases h : (List.finRange (2 ^ r)).find?
      (fun k : Fin (2 ^ r) => decide (∀ i : Fin r, ((k : ℕ).testBit i ↔ s i = 1))) with _ | k
  · rw [List.find?_eq_none] at h
    have hn := h j (List.mem_finRange j)
    rw [decide_eq_true_eq] at hn
    exact absurd hj hn
  · have hk := List.find?_some h
    rw [decide_eq_true_eq] at hk
    -- WHY: `k` and `j` agree on the `r` digits the search tests; milestone 3 makes them equal.
    rw [eq_of_testBit r k j (fun t => by rw [Bool.eq_iff_iff, hk t, hj t])]

/- SKELETON · pad_add_single   (milestone 5: used by secded_72_64)
  On paper: at a position `k < 72`, `pad` reads bit `k` of the 72-bit word, and the flip at `j`
  shows there exactly when `k` and `j` are the same number. At `k ≥ 72`, `pad` gives 0, and the
  flip at `Fin.castLE _ j` (the number `j < 72`) is not at `k` either.
  1. `funext k`, then split on `(k : ℕ) < 72`:                                              R15
  2. Both goals: `simp` with `pad`, the split hypothesis, `Pi.single_apply` (R26) and
     `Fin.ext_iff` (R27). The `k < 72` goal closes; the other leaves                    R26, R27
       checkpoint   ⊢ ¬↑k = ↑j
     which `omega` closes from `hk : ¬↑k < 72` and the bound `↑j < 72` of `j : Fin 72`:      R28
-/
-- MILESTONE (optional: change or delete)
theorem pad_add_single (c : Fin 72 → ZMod 2) (j : Fin 72) :
    pad (c + Pi.single j 1) = pad c + Pi.single (Fin.castLE (by norm_num) j) 1 := by
  funext k
  by_cases hk : (k : ℕ) < 72
  · simp [pad, hk, Pi.single_apply, Fin.ext_iff]
  · simp [pad, hk, Pi.single_apply, Fin.ext_iff]
    omega

/- SKELETON · secded
  On paper, r = 3 (8 positions, rows 0, 1, 2 read the binary digits from the lowest), c = 0:
       received        parity   syndrome (rows 0, 1, 2)       verdict
       c               0        0, 0, 0                       .ok
       c + e₅          1        1, 0, 1   = digits of 5       .corrected 5
       c + e₅ + e₆     0        1, 1, 0   = 5 XOR 6 ≠ 0       .detected
  (eⱼ is `Pi.single j 1`.) For any codeword the same: by milestones 1 and 2 the codeword adds 0,
  a flip at j adds the digits of j to the syndrome and 1 to the parity, and 1 + 1 = 0.
  Prove milestones 1-4 first.
  1. Take hc apart (R29: `IsCode` is an `∧`), then split the three claims:     R29, refine ⟨…⟩
  2. Codeword: `rw [decode]` (R1), `rw [hp]`, the `else` branch by R12 with `(by decide)` for
     `¬(0 : ZMod 2) = 1`, `rw [hs]`, the `then` branch by R11 with `rfl`.               R1, R12, R11
  3. One flip, `intro j`. First two facts, each by milestone 1 (`.1` or `.2`) at `c`, `hs` or
     `hp`, milestone 2 at `j`, and `zero_add` (R30):                                       R30
       hs1 : syn r (c + Pi.single j 1) = fun i : Fin r => if (j : ℕ).testBit i then (1 : ZMod 2) else 0
       hp1 : par r (c + Pi.single j 1) = 1
     Then `rw [decode]`, the `then` branch (R11 with hp1), `rw [hs1]`:                 R1, R11
       checkpoint   ⊢ (match List.find? (fun j_1 => decide (∀ (i : Fin r), (↑j_1).testBit ↑i = true ↔
                        (fun i => if (↑j).testBit ↑i = true then 1 else 0) i = 1))
                        (List.finRange (2 ^ r)) with
                      | some j => Res.corrected j | none => Res.detected) = Res.corrected j
     Rewrite the search with milestone 4 at `j`; the `match` on `some j` then reduces and the
     goal closes. Milestone 4's hypothesis at row `i`: split the digit `(↑j).testBit ↑i`
     (R33), then `decide` on both goals.                                                       R33
  4. Two flips, `intro i j hij`. First a row `t` where `i` and `j` differ (R29's `obtain … : T`
     form), proved by contradiction (R31), R32 on the negated `∃`, and milestone 3:  R29, R31, R32
       ht : (↑i).testBit ↑t ≠ (↑j).testBit ↑t
     hp2 : par r (c + Pi.single i 1 + Pi.single j 1) = 0. Milestone 1 twice: `.2` at the
     outer `+` first, then at `c`; `hp`; milestone 2 at `i` and at `j`:
       checkpoint   ⊢ 0 + 1 + 1 = 0
     then `decide`.
     hs2 : syn r (c + Pi.single i 1 + Pi.single j 1) t = 1. The same rewrites with `.1`, then
     evaluate the sums of functions at `t` (`simp only` with R2 and R35):                 R2, R35
       checkpoint   ⊢ ((0 + if (↑i).testBit ↑t = true then 1 else 0) +
                        if (↑j).testBit ↑t = true then 1 else 0) = 1
     move ht into the goal (R34), split both digits (R33, twice), and `decide` the four goals.
                                                                                        R34, R33
     Then `rw [decode, hp2]`, the `else` branch by R12 with `(by decide)`, R12 again with its
     hypothesis left open:                                                                R1, R12
       checkpoint   ⊢ ¬syn r (c + Pi.single i 1 + Pi.single j 1) = 0
     `intro h`; `rw [h, Pi.zero_apply] at hs2` makes hs2 `0 = 1`, which R23 refutes with
     `(by decide)`.                                                                       R35, R23
-/
-- BEGIN SPEC
theorem secded (r : ℕ) (c : Fin (2 ^ r) → ZMod 2) (hc : IsCode r c) :
    decode r c = .ok ∧
    (∀ j, decode r (c + Pi.single j 1) = .corrected j) ∧
    (∀ i j, i ≠ j → decode r (c + Pi.single i 1 + Pi.single j 1) = .detected) :=
-- END SPEC
  by
    obtain ⟨hs, hp⟩ := hc
    refine ⟨?_, ?_, ?_⟩
    · rw [decode, hp, if_neg (by decide), hs, if_pos rfl]
    · intro j
      have hs1 : syn r (c + Pi.single j 1) =
          fun i : Fin r => if (j : ℕ).testBit i then (1 : ZMod 2) else 0 := by
        rw [(syn_par_add r c _).1, hs, (syn_par_single r j).1, zero_add]
      have hp1 : par r (c + Pi.single j 1) = 1 := by
        rw [(syn_par_add r c _).2, hp, (syn_par_single r j).2, zero_add]
      rw [decode, if_pos hp1, hs1]
      rw [find_eq_some r _ j (fun i => by cases (j : ℕ).testBit i <;> decide)]
    · intro i j hij
      -- WHY: two different positions below `2 ^ r` differ in some row `t < r` (milestone 3).
      obtain ⟨t, ht⟩ : ∃ t : Fin r, (i : ℕ).testBit t ≠ (j : ℕ).testBit t := by
        by_contra h
        push Not at h
        exact hij (eq_of_testBit r i j h)
      have hp2 : par r (c + Pi.single i 1 + Pi.single j 1) = 0 := by
        rw [(syn_par_add r _ _).2, (syn_par_add r c _).2, hp, (syn_par_single r i).2,
          (syn_par_single r j).2]
        -- WHY: two flips cancel in the parity: `1 + 1 = 0` in `ZMod 2`.
        decide
      have hs2 : syn r (c + Pi.single i 1 + Pi.single j 1) t = 1 := by
        rw [(syn_par_add r _ _).1, (syn_par_add r c _).1, hs, (syn_par_single r i).1,
          (syn_par_single r j).1]
        simp only [Pi.add_apply, Pi.zero_apply]
        revert ht
        cases (i : ℕ).testBit t <;> cases (j : ℕ).testBit t <;> decide
      rw [decode, hp2, if_neg (by decide), if_neg]
      intro h
      rw [h, Pi.zero_apply] at hs2
      exact absurd hs2 (by decide)

/- SKELETON · secded_72_64
  On paper: the 72-bit word is positions 0-71 of the r = 7 code (128 positions), with positions
  72-127 fixed at 0. A flip at `j` of the 72-bit word is a flip at `Fin.castLE _ j` (the number
  `j`, as a position of `Fin (2 ^ 7)`) of the padded word: milestone 5. So `secded` at r = 7
  does all the work. Prove milestone 5 and `secded` first.
  1. Add `secded` at `r = 7` and `pad c` and take it apart into h0, h1, h2:                 R29
  2. `refine ⟨h0, ?_, ?_⟩`.
  3. One flip, `intro j`: milestone 5 (`rw [pad_add_single]`), then `rw [h1]`.
  4. Two flips, `intro i j hij`: milestone 5 twice; the first rewrite takes the outer flip `j`,
     the second the flip `i`:
       checkpoint   ⊢ decode 7 (pad c + Pi.single (Fin.castLE ⋯ i) 1 + Pi.single (Fin.castLE ⋯ j) 1) =
                        Res.detected
     `apply h2`; the remaining goal `Fin.castLE ⋯ i ≠ Fin.castLE ⋯ j`: `intro h`, R36 at h,
     then `exact hij h`.                                                                       R36
-/
-- BEGIN SPEC
theorem secded_72_64 (c : Fin 72 → ZMod 2) (hc : IsCode 7 (pad c)) :
    decode 7 (pad c) = .ok ∧
    (∀ j, decode 7 (pad (c + Pi.single j 1)) = .corrected (Fin.castLE (by norm_num) j)) ∧
    (∀ i j, i ≠ j → decode 7 (pad (c + Pi.single i 1 + Pi.single j 1)) = .detected) :=
-- END SPEC
  by
    obtain ⟨h0, h1, h2⟩ := secded 7 (pad c) hc
    refine ⟨h0, ?_, ?_⟩
    · intro j
      rw [pad_add_single, h1]
    · intro i j hij
      rw [pad_add_single, pad_add_single]
      apply h2
      intro h
      rw [Fin.castLE_inj] at h
      exact hij h

end H191

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Never reason about `decode`'s search directly. Compute the syndrome and parity of the
    received word first: by linearity (milestone 1) and the single-flip formula (milestone 2)
    the codeword adds 0, a flip at `j` adds the binary digits of `j` to the syndrome and 1 to the
    parity, and in `ZMod 2`, `1 + 1 = 0`. Then `rw [decode]` and pick branches with `if_pos` /
    `if_neg` (R1, R11, R12).
H2. Milestone 3 (R13-R18) is the uniqueness behind two steps: the search finds exactly `j`
    (milestone 4: `rcases h : … .find? … with _ | k`, R19-R25), and two different positions differ in a
    row `t < r` (`by_contra h; push Not at h`, R31, R32). The (72,64) theorem is
    `secded 7 (pad c) hc` plus milestone 5 (R26-R29, R36).
H3. One flip: `rw [decode, if_pos hp1, hs1, find_eq_some r _ j (fun i => by cases (j : ℕ).testBit i <;> decide)]`.
    Two flips: `rw [decode, hp2, if_neg (by decide), if_neg]`, then
    `intro h; rw [h, Pi.zero_apply] at hs2; exact absurd hs2 (by decide)`.
    Milestone 4, `some k`: `rw [eq_of_testBit r k j (fun t => by rw [Bool.eq_iff_iff, hk t, hj t])]`.
-/
