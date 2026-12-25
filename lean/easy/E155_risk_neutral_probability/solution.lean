/- E155 | The risk-neutral probability of a binomial step | 2-3 min | noncomputable def, unfold, field_simp, sub_ne_zero, ring, binomial model, risk-neutral probability, mathlib
GOAL
  One-step binomial model: over one period a stock's price is multiplied by the up factor `u` or the
  down factor `d` (reals, `d < u`), and the riskless bond pays the gross return `1 + r`, where `r` is
  the per-period interest rate. The risk-neutral up probability is `q r u d = (1 + r - d) / (u - d)`.
  Prove the martingale condition `q * u + (1 - q) * d = 1 + r`: weighting up by `q` and down by
  `1 - q`, the expected gross stock return equals the riskless gross return. The identity holds for every
  `d < u`; `q` is a probability (between 0 and 1) only when also `d ≤ 1 + r ≤ u`.
BANNED: grind, try?

GUIDE
  Entries R1–R4: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace E155

-- BEGIN SPEC
noncomputable def q (r u d : ℝ) : ℝ := (1 + r - d) / (u - d)
-- END SPEC

/- SKELETON · risk_neutral_probability
  1. Open the definition of `q`:                                             R1
  2. Prove the denominator is nonzero BEFORE clearing it:
       h : u - d ≠ 0          proof: R2 → R3
  3. Clear the division by `u - d` (it needs `h` in the context):            R4
  4. Close the polynomial identity that is left:                             ring
-/
-- BEGIN SPEC
theorem risk_neutral_probability (r u d : ℝ) (hdu : d < u) :
    q r u d * u + (1 - q r u d) * d = 1 + r :=
-- END SPEC
  by
    unfold q
    -- WHY: without `h` in the context, `field_simp` leaves the division and `ring` fails.
    have h : u - d ≠ 0 := sub_ne_zero.2 hdu.ne'
    field_simp
    ring

end E155

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. `q r u d` is a fraction with denominator `u - d`. Open it (R1) and clear the denominator (R4);
    then only `+`, `-` and `*` remain, and `ring` finishes.
H2. `field_simp` clears a denominator only when it can see that it is nonzero. Put
    `u - d ≠ 0` in the context with `have` first: `hdu.ne'` gives `u ≠ d` (R2), and `sub_ne_zero`
    turns that into `u - d ≠ 0` (R3).
H3. `unfold q`, then `have h : u - d ≠ 0 := sub_ne_zero.2 hdu.ne'`, then `field_simp` and `ring`.
-/
