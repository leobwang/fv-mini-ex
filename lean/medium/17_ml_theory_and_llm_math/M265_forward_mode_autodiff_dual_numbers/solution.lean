/- M265 | Forward-mode AD with dual numbers is correct | 15-20 min | forward-mode AD, DualNumber, structural induction, HasDerivAt, product rule, chain rule, HasDerivAt.congr_deriv, mathlib
GOAL
  `Expr` is an expression in one real variable (constant, the variable, `+`, `*`, `exp`); `eval e x : ℝ` is its
  value at `x`. `evalD e d` evaluates it on a dual number `d : DualNumber ℝ` (printed `ℝ[ε]`: `a + b ε`, `ε * ε = 0`,
  `inl a = a + 0 ε`, parts `fst`, `snd`). Over ℝ (never floats), prove forward-mode AD correct: at `d = inl x + ε`,
  `fst` is `eval e x` and `snd` is the derivative of `eval e` at `x` (`HasDerivAt`).

GUIDE
  Entries R1–R14: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

open DualNumber TrivSqZeroExt

namespace M265

-- BEGIN SPEC
inductive Expr where
  | const (c : ℝ)
  | var
  | add (a b : Expr)
  | mul (a b : Expr)
  | exp (a : Expr)

noncomputable def eval : Expr → ℝ → ℝ
  | .const c, _ => c
  | .var, x => x
  | .add a b, x => eval a x + eval b x
  | .mul a b, x => eval a x * eval b x
  | .exp a, x => Real.exp (eval a x)

noncomputable def evalD : Expr → DualNumber ℝ → DualNumber ℝ
  | .const c, _ => inl c
  | .var, d => d
  | .add a b, d => evalD a d + evalD b d
  | .mul a b, d => evalD a d * evalD b d
  | .exp a, d => inl (Real.exp (evalD a d).fst) + (Real.exp (evalD a d).fst * (evalD a d).snd) • ε
-- END SPEC

/- SKELETON · evalD_value_and_derivative
  Below, d is `inl x + ε` (the input x with derivative seed 1).
  1. Induction on `e`, one goal per constructor. Prove BOTH halves in every case:
     the mul and exp cases need the subterms' value facts:                             R1
  2. In add, mul and exp, split each induction hypothesis into its halves:             R2
       ha1 : fst (evalD a d) = eval a x
       ha2 : HasDerivAt (eval a) (snd (evalD a d)) x      (hb1, hb2 likewise)
  3. Split the goal:                                                                    constructor
  4. Value half (`fst … = eval … x`):
       const, var: `simp`, given both definitions, closes it                           R3, R7
       add, mul: one step of both definitions, the `fst` rule, then substitute the
       subterms' value facts; that `rw` closes it                                       R3 → R4, R5 → rw
       exp: one step of both and the dual parts; what is left is one of the value
       facts, so `exact` it                                                             R3 → R7
  5. Derivative half:
       const, add: `exact` the rule at once (constant; sum of the two derivative
              facts); it unfolds `evalD`, `snd` and `eval` itself                       R8, R10, R14
       var:   one step of `evalD`, then the dual parts turn `snd d` into `1` (`exact`
              cannot: `0 + 1` is not `1` by unfolding); then `exact` the identity rule  R3, R7 → R9, R14
       mul:   one step of `evalD`, the dual product rule, substitute the value facts,
              then the HasDerivAt product rule; its two terms come in the other
              order, so `exact` alone fails: close it up to reordering                 R3 → R6 → rw → R11 → R13
       exp:   one step of `evalD`, the dual parts give the ε-coefficient, substitute
              the value fact (the chain rule speaks of `eval a x`), then `exact` the
              chain rule                                                                R3 → R7 → rw → R12
-/
-- BEGIN SPEC
theorem evalD_value_and_derivative (e : Expr) (x : ℝ) :
    (evalD e (inl x + ε)).fst = eval e x ∧ HasDerivAt (eval e) (evalD e (inl x + ε)).snd x :=
-- END SPEC
  by
    induction e with
    | const c =>
      constructor
      · simp [evalD, eval]
      · -- WHY: `exact` unfolds `evalD`, `snd (inl c)` and `eval` itself (R14).
        exact hasDerivAt_const x c
    | var =>
      constructor
      · simp [evalD, eval]
      · simp only [evalD]
        simp
        exact hasDerivAt_id x
    | add a b iha ihb =>
      obtain ⟨ha1, ha2⟩ := iha
      obtain ⟨hb1, hb2⟩ := ihb
      constructor
      · simp only [evalD, eval]
        rw [fst_add, ha1, hb1]
      · -- WHY: `exact` unfolds `evalD`, `snd` of a sum and `eval (a.add b)` itself (R14).
        exact ha2.add hb2
    | mul a b iha ihb =>
      obtain ⟨ha1, ha2⟩ := iha
      obtain ⟨hb1, hb2⟩ := ihb
      constructor
      · simp only [evalD, eval]
        rw [fst_mul, ha1, hb1]
      · simp only [evalD]
        rw [DualNumber.snd_mul, ha1, hb1]
        -- WHY: `HasDerivAt.mul` gives `a' * b + a * b'`; the dual product rule gave `a * b' + a' * b`.
        exact (ha2.mul hb2).congr_deriv (by ring)
    | exp a iha =>
      obtain ⟨ha1, ha2⟩ := iha
      constructor
      · simp only [evalD, eval]
        simp
        exact ha1
      · simp only [evalD]
        simp
        -- WHY: the chain rule `ha2.exp` is about `Real.exp (eval a x)`; `evalD` wrote `fst (evalD a d)`.
        rw [ha1]
        exact ha2.exp

end M265

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. One structural induction on `e` (R1) proves both halves at once. The value half is bookkeeping with
    the `fst` lemmas; the derivative half pairs each `evalD` clause with a `HasDerivAt` rule: constant,
    identity, sum, product, chain rule for `exp` (R8–R12). The induction hypotheses speak of
    `eval a x`, while `evalD` produces `fst (evalD a d)`: the value half `ha1` converts one into the other.
H2. Induct on `e` with one named case per constructor (R1). In add, mul and exp, split each
    induction hypothesis (R2), then split the goal with `constructor`. Value half: one step of both
    definitions, the `fst` rules, the value facts. Derivative half: const and add close at once by `exact`
    (R14 explains why no unfolding is needed); var, mul and exp first take one step of `evalD` and read off
    the dual parts, and mul and exp also substitute the value facts before the rule applies.
H3. `induction e with | const c => … | var => … | add a b iha ihb => … | mul a b iha ihb => … | exp a iha => …`.
    The two hard derivative cases: in mul, after `rw [DualNumber.snd_mul, ha1, hb1]` the goal is the
    product rule with its terms swapped, so the key line is `(ha2.mul hb2).congr_deriv (by ring)`; in exp,
    `rw [ha1]` must come before `ha2.exp`, which is stated with `Real.exp (eval a x)`.
-/
