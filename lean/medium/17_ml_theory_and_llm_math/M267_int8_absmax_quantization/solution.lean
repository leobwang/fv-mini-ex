/- M267 | Symmetric int8 quantization error is at most s/2 | 15-20 min | quantization, int8, round, abs_le, exact_mod_cast, min_eq_right, Finset.sup', mathlib
GOAL
  Symmetric int8 over ℝ (codes -127…127, no -128, no zero-point): scale `s`, `round y` the nearest integer,
  `quantize s x = max (-127) (min 127 (round (x / s)))`, `dequantize s q = s * q`. For `0 < s` and `|x| ≤ 127 * s`
  the clamp is a no-op and `|dequantize s (quantize s x) - x| ≤ s / 2`. For `v : Fin (n + 1) → ℝ` with
  `M = max_i |v i| > 0` and the absmax scale `absmaxScale v = M / 127`, every entry meets that bound (reals, never
  floats; `M = 0` is the degenerate all-zero vector and is excluded).

GUIDE
  Entries R1–R22: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

open Finset Real

namespace M267

-- BEGIN SPEC
noncomputable def quantize (s x : ℝ) : ℤ :=
  max (-127) (min 127 (round (x / s)))

def dequantize (s : ℝ) (q : ℤ) : ℝ :=
  s * q

noncomputable def absmaxScale {n : ℕ} (v : Fin (n + 1) → ℝ) : ℝ :=
  univ.sup' univ_nonempty (fun i => |v i|) / 127
-- END SPEC

/- SKELETON · quantize_eq_round
  Below, r is `round (x / s)`, an integer, and `↑r` is r cast into ℝ.
  1. The scaled input is in range. Prove it first:
       hxs : |x / s| ≤ 127
       proof: `rw` the three lemmas in this order; the goal becomes hx, so `exact hx`.    R2, R3, R4
  2. Open the absolute value in hxs:                                                        R5
  3. The two rounding facts for x / s:                                                      R6, R7
  4. Bound ↑r over ℝ, each by `linarith` (it reads the conjunction hxs directly; no need
     to split it):                                                                          R8
       hup : (↑r : ℝ) < 128          hdn : (-128 : ℝ) < ↑r
  5. The same two bounds over ℤ, each by `exact_mod_cast`:                                  R9
       hup' : r < 128                hdn' : -128 < r
  6. Expose the clamp, then remove `min`, then `max`; each side condition is
     `(by omega)` from hup', hdn'. The last `rw` closes `r = r`:                             R1, R11, R12, R10
-/
-- BEGIN SPEC
theorem quantize_eq_round (s x : ℝ) (hs : 0 < s) (hx : |x| ≤ 127 * s) :
    quantize s x = round (x / s) :=
-- END SPEC
  by
    have hxs : |x / s| ≤ 127 := by
      rw [abs_div, abs_of_pos hs, div_le_iff₀ hs]
      exact hx
    rw [abs_le] at hxs
    have h1 := round_le_add_half (x / s)
    have h2 := sub_half_lt_round (x / s)
    have hup : (round (x / s) : ℝ) < 128 := by linarith
    have hdn : (-128 : ℝ) < round (x / s) := by linarith
    -- WHY: `omega` works only over ℤ and ℕ, so move the bounds out of ℝ first.
    have hup' : round (x / s) < 128 := by exact_mod_cast hup
    have hdn' : -128 < round (x / s) := by exact_mod_cast hdn
    unfold quantize
    rw [min_eq_right (by omega), max_eq_right (by omega)]

/- SKELETON · quantize_error
  Use the theorem above. Below, r is `round (x / s)`.
  1. Replace the code by r (the clamp is a no-op here):                                     R13
  2. Expose `dequantize`:                                                                   R1
  3. The rounding error of x / s:                                                           R14
       h : |x / s - ↑r| ≤ 1 / 2
  4. Factor s out of the error. Prove it first:
       e : s * ↑r - x = s * (↑r - x / s)
       proof: `rw` the two lemmas (R16 with `hs.ne'`); the second `rw` closes it.           R15, R16
  5. `rw [e]`, split `|s * …|`, drop `|s|` with hs, and turn `|↑r - x / s|`
     around so it matches h:                                                                R17, R3, R18
  6. Multiply h by s (`hs.le : 0 ≤ s`), then finish with `linarith`
     (`s * (1 / 2)` and `s / 2` differ as text, so `exact` fails):                          R19, R8
-/
-- BEGIN SPEC
theorem quantize_error (s x : ℝ) (hs : 0 < s) (hx : |x| ≤ 127 * s) :
    |dequantize s (quantize s x) - x| ≤ s / 2 :=
-- END SPEC
  by
    rw [quantize_eq_round s x hs hx]
    unfold dequantize
    have h := abs_sub_round (x / s)
    have e : s * (round (x / s) : ℝ) - x = s * ((round (x / s) : ℝ) - x / s) := by
      rw [mul_sub, mul_div_cancel₀ x hs.ne']
    rw [e, abs_mul, abs_of_pos hs, abs_sub_comm]
    have h' := mul_le_mul_of_nonneg_left h hs.le
    linarith

/- SKELETON · absmax_quantize_error
  Use the theorem above. Below, M is `univ.sup' univ_nonempty (fun i => |v i|)` (printed
  `univ.sup' ⋯ fun i => |v i|`), so `absmaxScale v` is `M / 127`.
  1. The scale is positive:
       hs : 0 < absmaxScale v
       proof: expose `absmaxScale`, then `positivity` (it finds hM):                        R1, R20
  2. The entry is in range:
       hx : |v i| ≤ 127 * absmaxScale v
       proof: expose `absmaxScale`, cancel `127 * (M / 127)` to M, then close it
       with "an entry is at most the max":                                                  R1, R16, R21
  3. Apply quantize_error to hs and hx, then `exact` it:                                    R22
-/
-- BEGIN SPEC
theorem absmax_quantize_error {n : ℕ} (v : Fin (n + 1) → ℝ)
    (hM : 0 < univ.sup' univ_nonempty (fun i => |v i|)) (i : Fin (n + 1)) :
    |dequantize (absmaxScale v) (quantize (absmaxScale v) (v i)) - v i| ≤ absmaxScale v / 2 :=
-- END SPEC
  by
    have hs : 0 < absmaxScale v := by
      unfold absmaxScale
      positivity
    have hx : |v i| ≤ 127 * absmaxScale v := by
      unfold absmaxScale
      rw [mul_div_cancel₀ _ (by norm_num : (127 : ℝ) ≠ 0)]
      exact le_sup' (fun i => |v i|) (mem_univ i)
    exact quantize_error _ _ hs hx

end M267

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. In range, `|x / s| ≤ 127`, and `round (x / s)` is within 1/2 of `x / s`, so as a real it lies strictly
    between -128 and 128. As an integer it is then in [-127, 127], and the clamp changes nothing. The
    error is `s * ↑r - x = s * (↑r - x / s)` with `|x / s - ↑r| ≤ 1 / 2`. The absmax scale gives
    `127 * absmaxScale v = M`, and every `|v i| ≤ M`.
H2. Clamp: `abs_div`, `abs_of_pos hs`, `div_le_iff₀ hs`, then `abs_le`; `round_le_add_half` and
    `sub_half_lt_round` with `linarith` bound `↑r` over ℝ; `exact_mod_cast` moves the bounds to ℤ;
    `min_eq_right`, `max_eq_right` with `omega` remove the clamp. Error: `rw [quantize_eq_round s x hs hx]`,
    `abs_sub_round`, factor s with `mul_sub` and `mul_div_cancel₀`, then `abs_mul`, `abs_of_pos`,
    `abs_sub_comm`, `mul_le_mul_of_nonneg_left`. Absmax: `positivity`, `mul_div_cancel₀`,
    `Finset.le_sup'`, then `quantize_error`.
H3. Clamp: the key facts are the integer bounds `hup' : round (x / s) < 128` and
    `hdn' : -128 < round (x / s)`, each `by exact_mod_cast` from the same bound over ℝ; then the clamp goes
    with `unfold quantize; rw [min_eq_right (by omega), max_eq_right (by omega)]`.
    Error: the key fact is `e : s * (round (x / s) : ℝ) - x = s * ((round (x / s) : ℝ) - x / s)`, by
    `rw [mul_sub, mul_div_cancel₀ x hs.ne']`; after `rw [e]`, rewrite until the goal is
    `s * |x / s - ↑(round (x / s))| ≤ s / 2`.
    Absmax: `hx : |v i| ≤ 127 * absmaxScale v` turns into `|v i| ≤ M` with
    `rw [mul_div_cancel₀ _ (by norm_num : (127 : ℝ) ≠ 0)]`; finish with `exact quantize_error _ _ hs hx`.
-/
