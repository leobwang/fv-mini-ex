/- M291 | Von Neumann's fair coin from a biased one | 20 min | PMF, PMF.bind, tsum_bool, PMF.tsum_coe, ENNReal.toReal, finiteness, nlinarith, fixed point, Las Vegas loop, randomized algorithm, mathlib
GOAL
  Von Neumann's trick makes a fair coin from a biased coin `c`: flip `c` twice; if the flips differ, output
  the first one; if they agree, start again. A coin is a `PMF Bool`: `c true` and `c false` are its two
  probabilities, in `ℝ≥0∞` (the reals ≥ 0, with ∞). `vnStep c retry` is the output distribution of one round
  that draws from the distribution `retry` instead of starting again. The unbounded loop is modelled by its
  fixed-point equation: its output distribution is a `p` with `vnStep c p = p` ("one round, then the loop"
  is the loop). Prove that if both sides of `c` can come up, every such `p` gives `true` probability 1/2.

GUIDE
  Entries R1–R16: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M291

-- BEGIN SPEC
noncomputable def vnStep (c retry : PMF Bool) : PMF Bool :=
  c.bind fun a => c.bind fun b => if a = b then retry else PMF.pure a
-- END SPEC

/- SKELETON · vn_fair
  1. Compare the two sides of `hp` at `true`; call the equation `e`:        R1
  2. Work on `e`:
       unfold `vnStep`                                                      R2
       first flip: probability → sum over `Bool` → two terms                R3 → R4
       second flip, now visible in both terms                               R3, R3 → R4, R4
       evaluate the four `if`s and the `PMF.pure`s                          R5
     `e` now reads
       c false * (c false * p true) + c true * (c false + c true * p true) = p true
  3. The other facts about the coins, still in `ℝ≥0∞`:
       the probabilities of `c` add up to 1; call it `s`                    R6 → R4
       `c true`, `c false`, `p true` are not `∞`                            R7 (three times)
       `c true`, `c false` are positive as real numbers                     R8 (twice)
  4. Move `e` and `s` to `ℝ`; call the results `er` and `sr`:                R9
       push `toReal` inwards, from the outside in, until it sits only on
       `c true`, `c false` and `p true`                                     R10, R11, R12
     `sr` now reads  (c false).toReal + (c true).toReal = 1
  5. Move the goal to `ℝ`, and evaluate `(1 / 2).toReal`:                    R13 → R14
  6. Only real algebra is left. Solve `sr` for `(c false).toReal`,
     substitute it in `er`, and finish:                                     R15 → R16
-/
-- BEGIN SPEC
theorem vn_fair (c p : PMF Bool) (h1 : c true ≠ 0) (h0 : c false ≠ 0) (hp : vnStep c p = p) :
    p true = 1 / 2 :=
-- END SPEC
  sorry

end M291

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Do not reason about infinitely many rounds: `hp` already says everything about the loop. At `true` it
    is one linear equation for the unknown `p true` (R1).
H2. Write a, b, x for the real numbers `c true`, `c false`, `p true`. The equation is
    b(bx) + a(b + ax) = x, with a + b = 1 and a, b > 0. Get there with R2–R12. On paper: since
    1 - a² - b² = 2ab, the equation says 2ab·x = ab, and ab > 0 lets you cancel. That is where `h1` and
    `h0` are needed.
H3. `have e := DFunLike.congr_fun hp true`, `rw [vnStep, PMF.bind_apply, tsum_bool] at e`,
    `rw [PMF.bind_apply, PMF.bind_apply, tsum_bool, tsum_bool] at e`, `simp at e`. In `ℝ`, each sum needs
    `rw [ENNReal.toReal_add (by finiteness) (by finiteness)] at er`. With `a0`, `b0` the positivity facts and
    `hb : (c false).toReal = 1 - (c true).toReal`: `rw [hb] at er b0`, then `nlinarith [mul_pos a0 b0]`.
-/
