/- H030 | √2 is irrational | 1-1.5 h | infinite descent, parity, casts, Irrational, mathlib
GOAL
  Prove `p² ≠ 2q²` for natural `q > 0` by infinite descent. Then prove the step from the reals to the natural
  numbers: if `x² = n` for a natural `n` and `x = a / b` for integers `a` and `b ≠ 0`, then `|a|² = n · |b|²`
  (`a.natAbs` is `|a|` as a natural number). Put the two together: `√2` is irrational.
  The check does not see how you prove the last theorem: `norm_num` closes it alone. Use the first two.

BANNED: irrational_sqrt_two, Nat.Prime.irrational_sqrt, irrational_sqrt_natCast_iff, irrational_nrt_of_notint_nrt, irrational_sqrt_of_multiplicity_odd, irrational_sqrt_ratCast_iff, Irrational.of_pow, irrational_sqrt_intCast_iff

GUIDE
  Entries R1–R20: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace H030

/- SKELETON · sq_ne_two_mul_sq   (sqrt_two_irrational uses it in its last step)
  1. Strong induction on `q`, keeping `p` general (`hq` moves into `ih` as `0 < m →`):   R1
  2. Assume the equation; the goal becomes `False`:                                      R2
       h : p ^ 2 = 2 * q ^ 2
  3. `p` is even: `2 ∣ p ^ 2` from `h`, then `2 ∣ p`, then substitute `p = 2 * k`:      R3 → R4 → R5
  4. Halve the equation:  hq2 : q ^ 2 = 2 * k ^ 2                                         have, R6
  5. `q` is even: the same three moves on `hq2`, substituting `q = 2 * m`:               R3 → R4 → R5
  6. Descend: apply `ih` at `m` with `p := k`; its side goals are
       `m < 2 * m` and `0 < m` (from `hq : 0 < 2 * m`), and `k ^ 2 = 2 * m ^ 2`:         R7, R8, R8, R6
-/
-- BEGIN SPEC
theorem sq_ne_two_mul_sq (p q : ℕ) (hq : 0 < q) : p ^ 2 ≠ 2 * q ^ 2 :=
-- END SPEC
  by
    induction q using Nat.strong_induction_on generalizing p with
    | _ q ih =>
      intro h
      obtain ⟨k, rfl⟩ : 2 ∣ p := Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ p ^ 2 from ⟨q ^ 2, h⟩)
      have hq2 : q ^ 2 = 2 * k ^ 2 := by linarith
      obtain ⟨m, rfl⟩ : 2 ∣ q := Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ q ^ 2 from ⟨k ^ 2, hq2⟩)
      exact ih m (by omega) k (by omega) (by linarith)

/- SKELETON · clear_square
  From a fraction in ℝ to an equation in ℕ, for any natural `n`.
  1. The real version of `hb0` (`field_simp` needs it):  hb : (b : ℝ) ≠ 0                have, R12
  2. Clear the denominator:
       h2 : (a : ℝ) ^ 2 = (n : ℝ) * (b : ℝ) ^ 2
     proof: rewrite `hs` with `h` and `div_pow` (R9, R10), clear `↑b ^ 2` (R11), reorder (R6)
  3. Down to ℤ, then to ℕ:
       h3 : a ^ 2 = (n : ℤ) * b ^ 2                                                       R12
       the goal                                                                           R13 → R16 (with R14, R15)
-/
-- BEGIN SPEC
theorem clear_square (n : ℕ) (x : ℝ) (a b : ℤ) (hb0 : b ≠ 0)
    (hs : x ^ 2 = (n : ℝ)) (h : x = (a : ℝ) / (b : ℝ)) :
    a.natAbs ^ 2 = n * b.natAbs ^ 2 :=
-- END SPEC
  by
    have hb : (b : ℝ) ≠ 0 := by exact_mod_cast hb0
    have h2 : (a : ℝ) ^ 2 = (n : ℝ) * (b : ℝ) ^ 2 := by
      rw [h, div_pow] at hs
      field_simp at hs
      linarith
    have h3 : a ^ 2 = (n : ℤ) * b ^ 2 := by exact_mod_cast h2
    have := congrArg Int.natAbs h3
    simpa [Int.natAbs_mul, Int.natAbs_pow] using this

/- SKELETON · sqrt_two_irrational
  Uses both theorems above.
  1. Irrational → "no fraction of integers equals √2":                                   R17
  2. Introduce `a b : ℤ`, `hb0 : b ≠ 0`, `h : √2 = ↑a / ↑b`; the goal is `False`:        R18
  3. The square of `√2`, with the cast that `clear_square` asks for:
       h2 : √2 ^ 2 = ((2 : ℕ) : ℝ)                                                        R19, R12
  4. `clear_square` at `n := 2`:
       h4 : a.natAbs ^ 2 = 2 * b.natAbs ^ 2
  5. Close with `sq_ne_two_mul_sq` at `a.natAbs`, `b.natAbs`; its `0 < q` from `hb0`:    R7, R20
-/
-- BEGIN SPEC
theorem sqrt_two_irrational : Irrational (Real.sqrt 2) :=
-- END SPEC
  by
    rw [irrational_iff_ne_rational]
    intro a b hb0 h
    have h2 : Real.sqrt 2 ^ 2 = ((2 : ℕ) : ℝ) := by
      have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
      exact_mod_cast this
    have h4 := clear_square 2 (Real.sqrt 2) a b hb0 h2 h
    exact sq_ne_two_mul_sq _ _ (Int.natAbs_pos.mpr hb0) h4

end H030

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Part 1: if `p² = 2q²` then `p` is even, `p = 2k`, so `q² = 2k²`, so `q = 2m` is even and
    `k² = 2m²` with `0 < m < q`: a smaller solution, which strong induction on `q` rules out.
    Part 2: `x = a / b` and `x² = n` give `a² = n b²` in ℝ, then in ℤ, then (absolute values) in ℕ.
    Part 3: `√2 = a / b` and Part 2 at `n = 2` give the equation that Part 1 excludes.
H2. Part 1: `induction q using Nat.strong_induction_on generalizing p with | _ q ih => ?_`, `intro h`,
    then evenness twice with `Nat.prime_two.dvd_of_dvd_pow` and `obtain ⟨k, rfl⟩`; `linarith` halves
    the equations, `omega` gives the bounds. Part 2: `rw [h, div_pow] at hs` and `field_simp at hs`;
    `exact_mod_cast` to ℤ; `congrArg Int.natAbs` + `simpa [Int.natAbs_mul, Int.natAbs_pow]` to ℕ.
    Part 3: `rw [irrational_iff_ne_rational]`, `intro a b hb0 h`, `Real.sq_sqrt`, `clear_square 2`.
H3. Descent step: `obtain ⟨k, rfl⟩ : 2 ∣ p := Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ p ^ 2 from ⟨q ^ 2, h⟩)`,
    the same for `q` from `hq2 : q ^ 2 = 2 * k ^ 2`, then `exact ih m (by omega) k (by omega) (by linarith)`.
    Last line of Part 3: `exact sq_ne_two_mul_sq _ _ (Int.natAbs_pos.mpr hb0) h4`.
-/
