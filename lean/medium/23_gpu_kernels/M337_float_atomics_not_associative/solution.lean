/- M337 | Trap: float addition is not associative, so atomics are order-dependent | 10-15 min | floating-point rounding model, float atomicAdd, arrival order, counterexample for ¬∀, witnesses for ∃, a hypothesis as a conditional rewrite, round, zpow, List.Perm, List.finRange, mathlib
GOAL
  A toy binary float over ℚ with p significand bits, not IEEE: a nonzero x lies in its binade
  2^e ≤ |x| < 2^(e+1) (e ∈ ℤ, the exponent), whose floats are the multiples of the spacing
  2^(e-p+1). `RoundsNearest p fl` says that `fl : ℚ → ℚ` sends each such x to the nearest float,
  ties UP (Mathlib's `round`, not IEEE's ties-to-even); no overflow, subnormals or infinities.
  The theorems hold for EVERY such `fl` (`flLog` is one, so the hypothesis is not vacuous), so the
  hypothesis `hfl : RoundsNearest 3 fl` is the only way to evaluate `fl`. A CTA (cooperative thread
  array, a CUDA thread block) adds its partial result `part s` with a float `atomicAdd`, which rounds
  after every add: `facc fl part order` is the accumulator after the CTAs arrive in `order`.
  Prove (1) float addition with p = 3 is not associative, and (2) with 3 CTAs, an arrival order that
  is a permutation (`List.Perm`) of `List.finRange 3 = [0, 1, 2]` changes the result (over ℤ the
  order never matters: M336). Both are claims that some values exist: you choose them.

GUIDE
  Entries R1–R12: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M337

-- BEGIN SPEC
-- `float __fadd_rn(float s, float x)`, correctly rounded, in a toy format with `p` significand bits:
-- the exact result `x` lies in its binade 2^e ≤ |x| < 2^(e+1) and becomes the nearest multiple of
-- the spacing 2^(e - p + 1); ties go up (`round`), not to even as in IEEE.
def RoundsNearest (p : ℕ) (fl : ℚ → ℚ) : Prop :=
  ∀ (e : ℤ) (x : ℚ), 2 ^ e ≤ |x| → |x| < 2 ^ (e + 1) →
    fl x = round (x / 2 ^ (e - p + 1)) * 2 ^ (e - p + 1)

-- One such rounding, with the exponent e = `Int.log 2 |x|`: the hypothesis below can be met.
def flLog (p : ℕ) (x : ℚ) : ℚ :=
  if x = 0 then 0 else
    round (x / 2 ^ (Int.log 2 |x| - p + 1)) * 2 ^ (Int.log 2 |x| - p + 1)

-- Given, already proved.
theorem flLog_rounds (p : ℕ) : RoundsNearest p (flLog p) := by
  intro e x h1 h2
  have hx : 0 < |x| := lt_of_lt_of_le (zpow_pos (by norm_num) e) h1
  have hlog : Int.log 2 |x| = e := by
    apply le_antisymm
    · have := (Int.lt_zpow_iff_log_lt (b := 2) (by norm_num) hx).1 (by exact_mod_cast h2)
      omega
    · exact (Int.zpow_le_iff_le_log (b := 2) (by norm_num) hx).1 (by exact_mod_cast h1)
  rw [flLog, if_neg (abs_pos.1 hx), hlog]

-- `if (threadIdx.x == 0) atomicAdd(&acc, part[blockIdx.x]);` on `float acc = 0.0f`: as CTA `s`
-- arrives (in the order `order`) it does `acc = __fadd_rn(acc, part[s])`, so every add rounds.
def facc (fl : ℚ → ℚ) {S : ℕ} (part : Fin S → ℚ) (order : List (Fin S)) : ℚ :=
  order.foldl (fun acc s => fl (acc + part s)) 0
-- END SPEC

/- SKELETON · fadd_not_assoc
  1. ¬∀ means "∀ … → False": move the ∀ into the context as `h`               R1
  2. Add each value you will need as a fact `have v : fl q = r := by …`,
     with q a plain numeral (`9/8`, not `1 + 1/8`). One value:
       rewrite with `hfl e`, e the binade of q, side goals inline             R3, R4
       evaluate `round` and the numbers (one `norm_num`)                      R5, R6
  3. Instantiate `h` at your a, b, c. Pick them so that a + b lands on a tie,
     exactly halfway between two neighbouring floats of its binade            R2
  4. Evaluate both sides of that instance with your values; it becomes a
     false numeral equation and the goal closes                               R7
-/
-- BEGIN SPEC
theorem fadd_not_assoc (fl : ℚ → ℚ) (hfl : RoundsNearest 3 fl) :
    ¬ ∀ a b c : ℚ, fl (fl (a + b) + c) = fl (a + fl (b + c)) :=
-- END SPEC
  by
    intro h
    have v1 : fl (9/8) = 5/4 := by rw [hfl 0 _ (by norm_num) (by norm_num)]; norm_num
    have v2 : fl (11/8) = 3/2 := by rw [hfl 0 _ (by norm_num) (by norm_num)]; norm_num
    have v3 : fl (1/4) = 1/4 := by rw [hfl (-2) _ (by norm_num) (by norm_num)]; norm_num
    have v4 : fl (5/4) = 5/4 := by rw [hfl 0 _ (by norm_num) (by norm_num)]; norm_num
    -- WHY: 1 + 1/8 = 9/8 is a tie between the floats 1 and 5/4, and `round` takes the upper one.
    have h1 := h 1 (1/8) (1/8)
    -- WHY: norm_num turns `1 + 1/8` into `9/8` first, so the values must be stated at `9/8`.
    norm_num [v1, v2, v3, v4] at h1

/- SKELETON · facc_order_dependent
  1. Add the values you will need as facts, as in Part 1: Part 1's, plus the
     ones the first add `fl (0 + x)` needs                                     R3–R6
  2. Give the three CTA partial sums `part` as a vector `![x, y, z]` and an
     arrival order (a list of `Fin 3`); two goals remain                       R8
  3. The order is a permutation of `List.finRange 3`                          R10
  4. Unfold `facc`, `List.finRange 3` and both folds; each side becomes three
     nested `fl (… + …)` with the vector entries read off (one `simp`)        R11, R12, R9
  5. Evaluate with your values; the goal closes                               R7
-/
-- BEGIN SPEC
theorem facc_order_dependent (fl : ℚ → ℚ) (hfl : RoundsNearest 3 fl) :
    ∃ (part : Fin 3 → ℚ) (order : List (Fin 3)),
      order.Perm (List.finRange 3) ∧ facc fl part order ≠ facc fl part (List.finRange 3) :=
-- END SPEC
  by
    have v0 : fl 1 = 1 := by rw [hfl 0 _ (by norm_num) (by norm_num)]; norm_num
    have v5 : fl (1/8) = 1/8 := by rw [hfl (-3) _ (by norm_num) (by norm_num)]; norm_num
    have v1 : fl (9/8) = 5/4 := by rw [hfl 0 _ (by norm_num) (by norm_num)]; norm_num
    have v2 : fl (11/8) = 3/2 := by rw [hfl 0 _ (by norm_num) (by norm_num)]; norm_num
    have v3 : fl (1/4) = 1/4 := by rw [hfl (-2) _ (by norm_num) (by norm_num)]; norm_num
    have v4 : fl (5/4) = 5/4 := by rw [hfl 0 _ (by norm_num) (by norm_num)]; norm_num
    refine ⟨![1, 1/8, 1/8], [1, 2, 0], ?_, ?_⟩
    · decide
    · simp [facc, List.finRange_succ]
      -- WHY: simp wrote `1/8` as `8⁻¹`; norm_num turns it back into `1 / 8`, so v5 still fires.
      norm_num [v0, v1, v2, v3, v4, v5]

end M337

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. With p = 3, the floats in the binade [1, 2) are 1, 5/4, 3/2, 7/4: adding a small value to 1 rounds.
    Make a + b a tie that rounds up, while b + c is exact and a + (b + c) is a float already.
H2. a = 1, b = c = 1/8: on the left, the tie 9/8 rounds up to 5/4, then the tie 5/4 + 1/8 = 11/8 up to
    3/2; on the right, 1/8 + 1/8 = 1/4 and 1 + 1/4 = 5/4 are exact. Part 2: part = ![1, 1/8, 1/8] in
    order [0, 1, 2] versus [1, 2, 0]. Values needed: fl at 9/8, 11/8, 1/4, 5/4 (Part 1), and at 1, 1/8.
H3. A value: `have v1 : fl (9/8) = 5/4 := by rw [hfl 0 _ (by norm_num) (by norm_num)]; norm_num`
    (e = 0 for q in [1, 2), e = -2 for 1/4, e = -3 for 1/8). Part 1: `intro h`, the four `have`s,
    `have h1 := h 1 (1/8) (1/8)`, then `norm_num [v1, v2, v3, v4] at h1`. Part 2: the six `have`s,
    `refine ⟨![1, 1/8, 1/8], [1, 2, 0], ?_, ?_⟩`, `decide`, then `simp [facc, List.finRange_succ]` and
    `norm_num [v0, v1, v2, v3, v4, v5]`.
-/
