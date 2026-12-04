/- M272 | RoPE scores depend only on relative position | 10-15 min | RoPE, Complex.exp, starRingEnd, Finset.sum_congr, map_mul, Complex.exp_add, push_cast, ring_nf, norm_mul, mathlib
GOAL
  RoPE over ℂ (never floats): 2p reals are `q : Fin p → ℂ`, one complex number per pair; frequencies `θ : Fin p → ℝ`,
  position `m : ℤ`. `rope θ m q i = q i * exp ((m * θ i) * I)` (complex exp, `I² = -1`) turns pair `i` by angle `m * θ i`;
  `rscore q k = Re (∑ i, q i * conj (k i))` (Re = real part, `conj` = `starRingEnd ℂ`) is the real dot product of the 2p reals.
  Prove: query at m, key at n score as query at m - n, key unturned; a common shift changes no score; rope keeps ∑ ‖q i‖²
  (`‖·‖` = complex modulus).

GUIDE
  Entries R1–R16: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

open Finset Complex

namespace M272

-- BEGIN SPEC
noncomputable def rope {p : ℕ} (θ : Fin p → ℝ) (m : ℤ) (q : Fin p → ℂ) : Fin p → ℂ :=
  fun i => q i * exp ((((m : ℝ) * θ i : ℝ) : ℂ) * I)

noncomputable def rscore {p : ℕ} (q k : Fin p → ℂ) : ℝ :=
  (∑ i, q i * starRingEnd ℂ (k i)).re
-- END SPEC

/- SKELETON · rscore_rope_relative
  1. Expose both scores and all three rotations:                           R1
  2. Equal real parts ← equal complex sums:                                R2
  3. Equal sums ← equal terms; then `intro i _` for one index `i`:         R3
  4. On the left, conjugate the key's product factor by factor:
       conj (k i * cexp z) → conj (k i) * conj (cexp z)                    R4
       conj (cexp z) → cexp (conj z)                                       R5
       conj (↑x * I) → ↑x * -I                                             R4, R6, R7
  5. Bring the two exponentials side by side, then merge them (skip it and
     the last step fails: `cexp a * cexp b` and `cexp c` stay unrelated): R8 → R9
  6. Push the ℤ → ℝ → ℂ casts onto single variables (skip it and the last
     step fails: `↑(↑(m - n) * θ i)` stays one unknown):                   R10
  7. `ring_nf` closes `q i * conj (k i) * cexp (↑m * ↑(θ i) * I + ↑n * ↑(θ i) * -I)
     = q i * cexp ((↑m - ↑n) * ↑(θ i) * I) * conj (k i)`: it reorders the
     factors and also normalizes the exponent inside `cexp`. (`ring` treats
     each `cexp (…)` as a fixed unknown, fails, falls back to `ring_nf` and
     prints `Try this: ring_nf`.)                                          R11
-/
-- BEGIN SPEC
theorem rscore_rope_relative {p : ℕ} (θ : Fin p → ℝ) (m n : ℤ) (q k : Fin p → ℂ) :
    rscore (rope θ m q) (rope θ n k) = rscore (rope θ (m - n) q) k :=
-- END SPEC
  by
    unfold rscore rope
    congr 1
    apply sum_congr rfl
    intro i _
    rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    rw [mul_mul_mul_comm, ← Complex.exp_add]
    push_cast
    -- WHY: `ring_nf`, not `ring`: the two exponents inside `cexp` differ until they are normalized too.
    ring_nf

/- SKELETON · rscore_rope_shift
  Use the theorem above.
  1. Rewrite the left score, then the right one, with `rscore_rope_relative`:  R12
  2. `m + s - (n + s)` → `m - n`; `rw` then closes the goal by `rfl`:          R13
-/
-- BEGIN SPEC
theorem rscore_rope_shift {p : ℕ} (θ : Fin p → ℝ) (m n s : ℤ) (q k : Fin p → ℂ) :
    rscore (rope θ (m + s) q) (rope θ (n + s) k) = rscore (rope θ m q) (rope θ n k) :=
-- END SPEC
  by
    rw [rscore_rope_relative, rscore_rope_relative]
    rw [add_sub_add_right_eq_sub]

/- SKELETON · rope_sum_norm_sq
  1. Equal sums ← equal terms; then `intro i _`:                           R3
  2. Expose the rotation:                                                  R1
  3. The modulus of a product → product of moduli:                         R14
  4. The rotation has modulus 1:                                           R15
  5. `‖q i‖ * 1` → `‖q i‖`; `rw` then closes the goal by `rfl`:            R16
-/
-- BEGIN SPEC
theorem rope_sum_norm_sq {p : ℕ} (θ : Fin p → ℝ) (m : ℤ) (q : Fin p → ℂ) :
    ∑ i, ‖rope θ m q i‖ ^ 2 = ∑ i, ‖q i‖ ^ 2 :=
-- END SPEC
  by
    apply sum_congr rfl
    intro i _
    unfold rope
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

end M272

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Work one coordinate at a time (`Finset.sum_congr`). There, the key's rotation `cexp (↑(n θ) * I)` gets
    conjugated: `conj (cexp z) = cexp (conj z)` and `conj (↑x * I) = ↑x * -I`, so it turns backwards; two
    turns multiply as `cexp a * cexp b = cexp (a + b)`. Part (c): `‖cexp (↑x * I)‖ = 1`.
H2. (a): `unfold rscore rope`, `congr 1`, `apply Finset.sum_congr rfl`, `intro i _`; then rewrite with
    `map_mul`, `← Complex.exp_conj`, `map_mul`, `Complex.conj_ofReal`, `Complex.conj_I`; then
    `mul_mul_mul_comm`, `← Complex.exp_add`; push the casts inward; finish with `ring_nf`, which also
    normalizes the exponents inside `cexp`.
    (b): two rewrites with (a), then `add_sub_add_right_eq_sub`. (c): `norm_mul`, `Complex.norm_exp_ofReal_mul_I`.
H3. (a), after the conjugation rewrites:
      `rw [mul_mul_mul_comm, ← Complex.exp_add]`, `push_cast`, `ring_nf`.
    (b): `rw [rscore_rope_relative, rscore_rope_relative, add_sub_add_right_eq_sub]`.
    (c): `apply Finset.sum_congr rfl`, `intro i _`, `unfold rope`,
      `rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]`.
-/
