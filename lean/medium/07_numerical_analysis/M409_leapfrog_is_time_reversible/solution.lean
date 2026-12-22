/- M409 | Leapfrog is time-reversible | 15-20 min | Prod.ext, funext, function composition, Function.iterate, induction, ring_nf, counterexample, mathlib [R65]
GOAL
  For a state `(q, p)` (position, momentum) and any force `F : ℝ → ℝ`, a leapfrog step of size `-h` undoes one of
  size `h`; and running `n` steps, negating `p`, running `n` steps and negating `p` again returns to the start.
  Explicit Euler is different: with the spring force `F q = -q` and `h ≠ 0`, its step of size `-h` is no inverse.

BANNED: grind, try?

GUIDE
  Entries R1–R14: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M409

-- BEGIN SPEC
/-- one leapfrog step (kick, drift, kick) of size `h` for q' = p, p' = F q; a state is (q, p) -/
noncomputable def leapfrog (F : ℝ → ℝ) (h : ℝ) (s : ℝ × ℝ) : ℝ × ℝ :=
  let pHalf := s.2 + h / 2 * F s.1
  let q' := s.1 + h * pHalf
  (q', pHalf + h / 2 * F q')

/-- reverse the direction of motion: same position, opposite momentum -/
def momentumFlip (s : ℝ × ℝ) : ℝ × ℝ := (s.1, -s.2)

/-- one explicit Euler step of size `h`: both updates use the old state -/
def euler (F : ℝ → ℝ) (h : ℝ) (s : ℝ × ℝ) : ℝ × ℝ :=
  (s.1 + h * s.2, s.2 + h * F s.1)
-- END SPEC

/- SKELETON · leapfrog_neg_step
  1. Equation of functions → equation of states:                            R1
  2. Equation of states → position goal and momentum goal:                  R2
  3. In both, unfold `∘`, `id` and the step:                                R3  (d = leapfrog)
       in the momentum goal `F` is now applied to a long expression that equals `s.1`
  4. Close both; the tactic must also simplify inside `F (…)`:              R4
-/
-- BEGIN SPEC
theorem leapfrog_neg_step (F : ℝ → ℝ) (h : ℝ) : leapfrog F (-h) ∘ leapfrog F h = id :=
-- END SPEC
  by
    funext s
    -- WHY: the momentum goal needs `F (long expression) = F s.1`; `ring_nf` also normalizes inside `F (…)`
    ext <;> simp only [leapfrog, Function.comp_apply, id_eq] <;> ring_nf

/- SKELETON · flip_leapfrog
  1. The same four steps; unfold `momentumFlip` as well:                    R1, R2, R3, R4
-/
-- BEGIN SPEC
theorem flip_leapfrog (F : ℝ → ℝ) (h : ℝ) :
    momentumFlip ∘ leapfrog F h ∘ momentumFlip ∘ leapfrog F h = id :=
-- END SPEC
  by
    funext s
    ext <;> simp only [leapfrog, momentumFlip, Function.comp_apply, id_eq] <;> ring_nf

/- SKELETON · flip_leapfrog_iterate   (never unfold `leapfrog` here: `flip_leapfrog` does that work)
  1. Move the outer flip of `flip_leapfrog` to the other side:              R5
       key : ∀ x, leapfrog F h (momentumFlip (leapfrog F h x)) = momentumFlip x
                                                    proof: R6 → R7 → R8 → R9
  2. Induct on `n`:                                                         R10
  3. `zero`: no steps, two flips:                                           R1, R11
  4. `succ`: apply both sides, and `ih`, to a state `s`:                    R1, R6, R7
  5. Peel one step off each run so that the two peeled steps meet around
     the inner flip:                                                        R12 → R13
       ⊢ momentumFlip ((leapfrog F h)^[n] (leapfrog F h (momentumFlip (leapfrog F h ((leapfrog F h)^[n] s))))) = s
  6. Cancel the pair, then what is left is `ih` at `s`:                     rw [key], exact
-/
-- BEGIN SPEC
theorem flip_leapfrog_iterate (F : ℝ → ℝ) (h : ℝ) (n : ℕ) :
    momentumFlip ∘ (leapfrog F h)^[n] ∘ momentumFlip ∘ (leapfrog F h)^[n] = id :=
-- END SPEC
  by
    have key : ∀ x, leapfrog F h (momentumFlip (leapfrog F h x)) = momentumFlip x := by
      intro x
      have hx := congrFun (flip_leapfrog F h) x
      simp only [Function.comp_apply, id_eq] at hx
      have h2 := congrArg momentumFlip hx
      simpa only [momentumFlip, neg_neg] using h2
    induction n with
    | zero => funext s; simp [momentumFlip]
    | succ n ih =>
      funext s
      have hs := congrFun ih s
      simp only [Function.comp_apply, id_eq] at hs ⊢
      -- WHY: the inner run loses its last step, the outer run its first, so the two meet at the flip
      rw [Function.iterate_succ_apply' (leapfrog F h) n s, Function.iterate_succ_apply, key]
      exact hs

/- SKELETON · euler_not_reversible
  1. Assume the `∀` and use it at one simple state, not the origin:         intro
  2. Keep only the position component of that equation:                      R8  (f = Prod.fst)
  3. Unfold the two Euler steps in it:                                      R7  (d = euler)
  4. It says `h ^ 2 = 0`, which contradicts `h ≠ 0`:                        R14
-/
-- BEGIN SPEC
theorem euler_not_reversible (h : ℝ) (hh : h ≠ 0) :
    ¬ ∀ s : ℝ × ℝ, euler (fun q => -q) (-h) (euler (fun q => -q) h s) = s :=
-- END SPEC
  by
    intro H
    have h1 := congrArg Prod.fst (H (1, 0))
    simp only [euler] at h1
    apply hh
    rw [← pow_eq_zero_iff two_ne_zero]
    linear_combination h1

end M409

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. One step: two functions are equal when they agree at every state, and two states are equal when both
    components are (R1, R2). `n` steps: induct, and use the one-step theorem instead of unfolding. Euler: one
    state is enough to refute a `∀`.
H2. One step: after unfolding (R3), `F` is applied to a sum that equals `s.1`, so the algebra has to happen inside
    `F (…)` too; `ring_nf` does that (R4). `n` steps: peel the last step of the inner run (R12) and the first step
    of the outer run (R13); `key` turns `leapfrog, flip, leapfrog` into one flip. Euler: look at the position
    after the two steps from `(1, 0)`.
H3. One step: `simp only [leapfrog, Function.comp_apply, id_eq]` in each component goal, before the algebra.
    `n` steps: `rw [Function.iterate_succ_apply' (leapfrog F h) n s, Function.iterate_succ_apply, key]`.
    Euler: from `(1, 0)` the position comes back as `1 + h ^ 2`; `congrArg Prod.fst (H (1, 0))` says it is `1`.
-/
