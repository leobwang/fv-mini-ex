/- H172 | Freivalds' algorithm checks matrix products | 1-1.5 h | Matrix.mulVec, Function.update, Pi.single, Finset.card, injection, PMF, PMF.uniformOfFintype, PMF.toOuterMeasure, ENNReal, randomized algorithm, mathlib
GOAL
  Someone claims that `A * B = C` for n×n matrices over a field `K`. Freivalds' test flips n fair coins
  `r : Fin n → Bool`, turns them into a 0/1 vector `bits r` (true ↦ 1, false ↦ 0), and accepts if
  `A *ᵥ (B *ᵥ bits r) = C *ᵥ bits r`, where `M *ᵥ v` is the matrix `M` times the column vector `v`.
  That is three matrix-vector products, O(n²) operations, and it never computes `A * B`. Prove:
  · `complete`: if the claim is true, the test accepts for every `r`;
  · `sound`: if the claim is false, the test accepts with probability at most 1/2.
  `PMF.uniformOfFintype α` is the uniform distribution on the finite type `α`; for a set `S` of outcomes,
  `(PMF.uniformOfFintype α).toOuterMeasure S` is the probability of `S`, in `ℝ≥0∞` (the reals ≥ 0, with ∞).

GUIDE
  Entries R1–R42: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

open Matrix

namespace H172

-- BEGIN SPEC
/-- The 0/1 vector of the coin flips `r`: entry `k` is 1 if `r k = true`, else 0. -/
def bits {K : Type} [Field K] {n : ℕ} (r : Fin n → Bool) : Fin n → K :=
  fun k => if r k then 1 else 0

/-- The test: three matrix-vector products, never the matrix product `A * B`. -/
def Accepts {K : Type} [Field K] {n : ℕ} (A B C : Matrix (Fin n) (Fin n) K)
    (r : Fin n → Bool) : Prop :=
  A *ᵥ (B *ᵥ bits r) = C *ᵥ bits r

/-- The test can be run: it compares two vectors over a field with decidable equality. -/
instance instDecidableAccepts {K : Type} [Field K] [DecidableEq K] {n : ℕ}
    (A B C : Matrix (Fin n) (Fin n) K) : DecidablePred (Accepts A B C) :=
  fun r => decEq (A *ᵥ (B *ᵥ bits r)) (C *ᵥ bits r)
-- END SPEC

/- SKELETON · accepts_iff   (milestone 1; `card_half` and `complete` rewrite with it)
  1. Open the definition of the test:                                                 R1
  2. Two matrices applied in a row → one product; a difference applied to a vector
     → a difference of vectors:                                                       R2 → R3
       ⊢ (A * B) *ᵥ bits r = C *ᵥ bits r ↔ (A * B) *ᵥ bits r - C *ᵥ bits r = 0
  3. "The difference is 0" is "they are equal":                                       R4
-/
-- MILESTONE (optional: change or delete)
-- the test accepts exactly when the error matrix `A * B - C` sends `bits r` to the zero vector
theorem accepts_iff {K : Type} [Field K] {n : ℕ} (A B C : Matrix (Fin n) (Fin n) K)
    (r : Fin n → Bool) : Accepts A B C r ↔ (A * B - C) *ᵥ bits r = 0 := by
  unfold Accepts
  rw [Matrix.mulVec_mulVec, Matrix.sub_mulVec]
  rw [sub_eq_zero]

/- SKELETON · bits_flip   (milestone 2; independent of 1; `flip_changes` rewrites with it)
  1. Equal vectors ↔ equal at every position k; evaluate the `+` at k; open `bits`:   R5 → R6 → R1
       ⊢ (if Function.update r j (!r j) k = true then 1 else 0) =
           (if r k = true then 1 else 0) + Pi.single j (if r j = true then -1 else 1) k
  2. Split on whether k is the flipped position:                                      R7
       k = j:  use one name for both; evaluate `update` and `single` there            R8 → R9 → R11
               ⊢ (if (!r k) = true then 1 else 0) =
                   (if r k = true then 1 else 0) + if r k = true then -1 else 1
               try both values of the bit; each is arithmetic with numerals           R13 → R14
       k ≠ j:  `update` changes nothing there, `single` is 0                          R10 → R12 → R15
-/
-- MILESTONE (optional: change or delete)
-- flipping coin j adds 1 or -1 to entry j of the vector and leaves the other entries alone
theorem bits_flip {K : Type} [Field K] {n : ℕ} (r : Fin n → Bool) (j : Fin n) :
    (bits (Function.update r j (!r j)) : Fin n → K)
      = bits r + Pi.single j (if r j then -1 else 1) := by
  funext k
  rw [Pi.add_apply]
  unfold bits
  by_cases hk : k = j
  · subst hk
    rw [Function.update_self, Pi.single_eq_same]
    cases r k <;> simp
  · rw [Function.update_of_ne hk, Pi.single_eq_of_ne hk, add_zero]

/- SKELETON · flip_changes   (milestone 3; uses milestone 2; `card_half` uses it)
  1. Rewrite the flipped vector with milestone 2; a matrix times a sum is a sum:      rw [bits_flip], R16
       ⊢ (D *ᵥ bits r + D *ᵥ Pi.single j (if r j = true then -1 else 1)) i ≠ 0
  2. Evaluate the `+` at i. The first summand is 0 by `h0`:                           R6, rw [h0], R17
  3. A matrix times a vector with one nonzero entry is a column times that entry:     R18
       ⊢ (D i j * if r j = true then -1 else 1) ≠ 0
  4. In a field, a product of nonzero factors is nonzero:                             R19
  5. The second factor is 1 or -1:                                                    R20 → R14
-/
-- MILESTONE (optional: change or delete)
-- if row i of `D` gives 0 on `r` and `D i j ≠ 0`, then row i does not give 0 once coin j is flipped
theorem flip_changes {K : Type} [Field K] {n : ℕ} (D : Matrix (Fin n) (Fin n) K) (i j : Fin n)
    (r : Fin n → Bool) (hD : D i j ≠ 0) (h0 : (D *ᵥ bits r) i = 0) :
    (D *ᵥ bits (Function.update r j (!r j))) i ≠ 0 := by
  rw [bits_flip, Matrix.mulVec_add]
  rw [Pi.add_apply, h0, zero_add]
  rw [Matrix.mulVec_single, Pi.smul_apply, op_smul_eq_mul, Matrix.col_apply]
  apply mul_ne_zero hD
  split_ifs <;> simp

/- SKELETON · card_half   (milestone 4; uses milestones 1 and 3; `sound` uses it)
  1. The error matrix has a nonzero entry. Prove with `have`
       hD : ∃ i j, (A * B - C) i j ≠ 0
     Assume there is none; then every entry is 0, so the matrix is 0, so `A * B = C`: R21 → R22 → R23 → R24
     Name the row, the column and the fact:                                           R25
  2. There are at least as many rejected vectors as accepted ones. Prove with `have`
       hle : (Finset.univ.filter fun r => Accepts A B C r).card
               ≤ (Finset.univ.filter fun r => ¬ Accepts A B C r).card
     from the map "flip coin j", with the j of step 1. It leaves two goals:           R26
     a. An accepted r is sent to a rejected one. `intro r hr`, clean up the
        membership, then milestone 1 on both sides:                                   R27, rw [accepts_iff] at hr ⊢
          hr : (A * B - C) *ᵥ bits r = 0
          ⊢ ¬(A * B - C) *ᵥ bits (Function.update r j !r j) = 0
        `intro h2`: both vectors are 0, so both are 0 in row i. Milestone 3 forbids it: R28, milestone 3
     b. Two vectors with the same flip are equal. Compare them at each position k:    R29 → R5 → R28
        Split on k = j as in milestone 2, evaluating `update` in the hypothesis:      R7 → R8, R30
          k = j:  hk : (!r k) = !s k                                                  R31
          k ≠ j:  hk : r k = s k
  3. Accepted and rejected vectors together are all 2 ^ n vectors:                    R32 → R33
          hs : {r | Accepts A B C r}.card + {a | ¬Accepts A B C a}.card = 2 ^ n
  4. Combine `hle` and `hs`:                                                          R34
-/
-- MILESTONE (optional: change or delete)
-- if the claim is false, at most half of the 2 ^ n vectors are accepted
theorem card_half {K : Type} [Field K] [DecidableEq K] {n : ℕ} (A B C : Matrix (Fin n) (Fin n) K)
    (h : A * B ≠ C) : 2 * (Finset.univ.filter fun r => Accepts A B C r).card ≤ 2 ^ n := by
  have hD : ∃ i j, (A * B - C) i j ≠ 0 := by
    by_contra hc
    push Not at hc
    exact h (sub_eq_zero.mp (Matrix.ext hc))
  obtain ⟨i, j, hij⟩ := hD
  -- WHY: flipping coin j pairs up the 2 ^ n vectors, and at most one vector of each pair is accepted.
  have hle : (Finset.univ.filter fun r => Accepts A B C r).card
      ≤ (Finset.univ.filter fun r => ¬ Accepts A B C r).card := by
    apply Finset.card_le_card_of_injOn (fun r => Function.update r j (!r j))
    · intro r hr
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hr ⊢
      rw [accepts_iff] at hr ⊢
      intro h2
      exact flip_changes (A * B - C) i j r hij (congrFun hr i) (congrFun h2 i)
    · intro r _ s _ hrs
      funext k
      have hk := congrFun hrs k
      by_cases hkj : k = j
      · subst hkj
        simp only [Function.update_self] at hk
        exact Bool.not_inj hk
      · simp only [Function.update_of_ne hkj] at hk
        exact hk
  have hs := Finset.card_filter_add_card_filter_not (s := Finset.univ) fun r => Accepts A B C r
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hs
  omega

/- SKELETON · prob_of_card   (milestone 5; independent of the others; `sound` uses it)
  1. Uniform probability → size of the event / number of outcomes:                    R35
       ⊢ ↑(Fintype.card ↑{r | p r}) / ↑(Fintype.card (Fin n → Bool)) ≤ 1 / 2
  2. Write the first size as in `h` (the second tactic of R36 is optional: it only
     tidies the set), and compute the second:                                         R36 → R33
       ⊢ ↑{x | p x}.card / ↑(2 ^ n) ≤ 1 / 2
  3. Clear both denominators, with the lemmas for ℝ≥0∞:                               R37 → R38 → R39
  4. Match the order of the factors in `h`, then remove the casts:                    R40 → R41
-/
-- MILESTONE (optional: change or delete)
-- from counting to probability: an event with at most half of the outcomes has probability ≤ 1/2
theorem prob_of_card {n : ℕ} (p : (Fin n → Bool) → Prop) [DecidablePred p]
    (h : 2 * (Finset.univ.filter fun r => p r).card ≤ 2 ^ n) :
    (PMF.uniformOfFintype (Fin n → Bool)).toOuterMeasure {r | p r} ≤ 1 / 2 := by
  rw [PMF.toOuterMeasure_uniformOfFintype_apply]
  rw [Fintype.card_subtype]
  simp only [Set.mem_setOf_eq]
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  -- WHY: in ℝ≥0∞ both lemmas ask that the denominator is neither 0 nor ∞; `simp` proves it.
  rw [ENNReal.div_le_iff (by simp) (by simp)]
  rw [one_div, ← ENNReal.div_eq_inv_mul]
  rw [ENNReal.le_div_iff_mul_le (by simp) (by simp)]
  rw [mul_comm]
  exact_mod_cast h

/- SKELETON · complete
  1. The test → a statement about the error matrix `A * B - C`:                       rw [accepts_iff]
  2. By `h` the error matrix is `C - C`, which is 0:                                  rw [h], R42
       ⊢ 0 *ᵥ bits r = 0
  3. The zero matrix sends every vector to 0:                                         R42
-/
-- BEGIN SPEC
theorem complete {K : Type} [Field K] {n : ℕ} (A B C : Matrix (Fin n) (Fin n) K)
    (h : A * B = C) (r : Fin n → Bool) : Accepts A B C r :=
-- END SPEC
  by
    rw [accepts_iff, h, sub_self]
    rw [Matrix.zero_mulVec]

/- SKELETON · sound
  Milestones 4 and 5 are used here (4 needs 1 and 3, and 3 needs 2).
  1. Milestone 5 turns the probability into a count:                                  apply milestone 5
       ⊢ 2 * {r | Accepts A B C r}.card ≤ 2 ^ n
  2. This count is milestone 4.
-/
-- BEGIN SPEC
theorem sound {K : Type} [Field K] [DecidableEq K] {n : ℕ} (A B C : Matrix (Fin n) (Fin n) K)
    (h : A * B ≠ C) :
    (PMF.uniformOfFintype (Fin n → Bool)).toOuterMeasure {r | Accepts A B C r} ≤ 1 / 2 :=
-- END SPEC
  by
    apply prob_of_card
    exact card_half A B C h

-- WHY: 1/2 cannot be improved. This wrong product over ℚ is accepted for 2 of the 4 vectors.
example : (Finset.univ.filter fun r => Accepts (K := ℚ) (n := 2)
    !![1, 0; 0, 1] !![1, 0; 0, 1] !![1, 1; 0, 1] r).card = 2 := by decide +kernel

end H172

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Look at the error matrix `D = A * B - C`. The test accepts `r` exactly when `D` sends `bits r` to 0. If
    `D i j ≠ 0`, compare `r` with the vector that differs from it only in coin j: can both be accepted?
H2. Row i of `D *ᵥ bits r` changes by `D i j` or `-D i j` when coin j is flipped, so at most one vector of
    each pair is accepted. Milestone 1 (R1–R4) introduces `D`. Milestone 2 (R5–R15) says what a flip does to
    the vector, milestone 3 (R16–R20) what it does to row i. Milestone 4 (R21–R34): the flip is an injection
    from accepted to rejected vectors, so accepted ≤ rejected, and together they are 2 ^ n. Milestone 5
    (R35–R41) is only the division. `complete` is milestone 1 with `D = 0` (R42).
H3. Milestone 2: `by_cases hk : k = j`; for `k = j`, after R11, `cases r k <;> simp`.
    Milestone 3: `rw [bits_flip, Matrix.mulVec_add, Pi.add_apply, h0, zero_add]`, then R18 and
    `apply mul_ne_zero hD`.
    Milestone 4: `apply Finset.card_le_card_of_injOn (fun r => Function.update r j (!r j))`; its first goal
    ends with `exact flip_changes (A * B - C) i j r hij (congrFun hr i) (congrFun h2 i)`; the end is
    `have hs := Finset.card_filter_add_card_filter_not (s := Finset.univ) fun r => Accepts A B C r`,
    R33 `at hs`, `omega`.
    Milestone 5: `rw [ENNReal.div_le_iff (by simp) (by simp), one_div, ← ENNReal.div_eq_inv_mul,
    ENNReal.le_div_iff_mul_le (by simp) (by simp), mul_comm]`, then `exact_mod_cast h`.
    `sound`: `apply prob_of_card`, then `exact card_half A B C h`.
-/
