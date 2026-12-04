/- E153 | Dual numbers carry a derivative | 2-3 min | DualNumber, ε, inl, fst/snd, ext, product rule, pow_two, mathlib
GOAL
  `DualNumber ℝ` (printed `ℝ[ε]`) holds the numbers `a + b ε` with `a b : ℝ` and a new unit `ε` with
  `ε * ε = 0`. `inl a` is `a + 0 ε`; `fst d` and `snd d` read off `a` and `b`. Prove `ε * ε = 0`, and
  `(x + ε)² = x² + 2x ε`: evaluating `f(t) = t²` at `x + ε` gives `f(x) + f'(x) ε`, the idea behind
  forward-mode automatic differentiation (AD).

GUIDE
  Entries R1–R10: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

open DualNumber TrivSqZeroExt

namespace E153

/- SKELETON · eps_squared_is_zero
  1. Rewrite `ε * ε` with the defining rule of dual numbers (`rw` then closes `0 = 0`)    R1
-/
-- BEGIN SPEC
theorem eps_squared_is_zero : (ε * ε : DualNumber ℝ) = 0 :=
-- END SPEC
  by
    rw [DualNumber.eps_mul_eps]

/- SKELETON · square_carries_derivative
  1. Turn the square into a product, so the product rule can apply                       R2
  2. Split the equation into its real part and its ε-coefficient                         R3
  3. Real part (`case h1`): first component of a product                                 R4
       evaluate the components of `inl x + ε` and `inl (x ^ 2) + (2 * x) • ε`              R10 (R6–R9)
       finish `x * x = x ^ 2`                                                             ring
  4. ε-coefficient (`case h2`): the product rule                                         R5
       evaluate the components                                                            R10 (R6–R9)
       finish `x + x = 2 * x`                                                             ring
  `simp` would also apply R4 and R5 itself; rewrite with them first to see the product rule work
  (the AD medium M265 needs it by name, inside an induction).
-/
-- BEGIN SPEC
theorem square_carries_derivative (x : ℝ) :
    (inl x + ε : DualNumber ℝ) ^ 2 = inl (x ^ 2) + (2 * x) • ε :=
-- END SPEC
  by
    rw [pow_two]
    ext
    · rw [TrivSqZeroExt.fst_mul]
      simp
      ring
    · -- WHY: write `DualNumber.snd_mul` in full: with both namespaces open, `snd_mul` is ambiguous.
      rw [DualNumber.snd_mul]
      simp
      ring

end E153

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Two dual numbers are equal when their `fst` parts and their `snd` parts are (R3). The `snd` part of
    a product follows the product rule (R5), and `simp` knows `fst`/`snd` of `inl`, `ε`, `+` and `•`.
H2. `ε * ε = 0` is a Mathlib lemma (R1). For the square: `rw [pow_two]`, then `ext`, then work on the
    two goals separately; each ends with an identity of real numbers for `ring`.
H3. `rw [DualNumber.eps_mul_eps]`. Square: `rw [pow_two]`, `ext`, then
    `· rw [TrivSqZeroExt.fst_mul]; simp; ring` and `· rw [DualNumber.snd_mul]; simp; ring`.
-/
