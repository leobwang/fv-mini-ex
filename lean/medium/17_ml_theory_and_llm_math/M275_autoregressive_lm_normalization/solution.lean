/- M275 | An autoregressive model defines a distribution over sequences | 15-20 min | autoregressive language model, chain rule of probability, marginalization, list induction, induction generalizing, List.ofFn, Fin.consEquiv, Equiv.sum_comp, Fintype.sum_prod_type, Finset.mul_sum, mathlib
GOAL
  Finite vocabulary `V`; a model `model : List V → V → ℝ` gives `model ctx v`, the probability of next
  token `v` after context `ctx` (all ≥ 0, `∑ v, model ctx v = 1`). `seqProb model ctx s` is the product
  of next-token probabilities along `s`, each appended to the context; `List.ofFn s` is the list
  `[s 0, …, s (T - 1)]` of `s : Fin T → V`. Over ℝ (reals, never floats), prove: `seqProb ≥ 0`; it sums
  to 1 over all length-`T` sequences; and summing out a length-`T` continuation of `s` gives `seqProb` of `s`.

GUIDE
  Entries R1–R13: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

open Finset

namespace M275

-- BEGIN SPEC
-- `seqProb model ctx s`: the probability that the model, started after the context `ctx`, generates
-- exactly the tokens of `s`, one at a time (each token is appended to the context before the next).
def seqProb {V : Type} (model : List V → V → ℝ) : List V → List V → ℝ
  | _, [] => 1
  | ctx, v :: s => model ctx v * seqProb model (ctx ++ [v]) s
-- END SPEC

/- SKELETON · seqProb_nonneg
  1. Induct on `s`, keeping `ctx` general: the step needs the hypothesis
     at the longer context `ctx ++ [v]`, not at `ctx`:                      R1 (not R2)
  2. Case `[]`: one equation of `seqProb`, then `norm_num` closes `0 ≤ 1`:  R3, norm_num
  3. Case `v :: s`: the goal is a product of two nonnegatives, from
     `h0 ctx v` and `ih (ctx ++ [v])`; `exact` it:                          R4
     (`exact` unfolds `seqProb model ctx (v :: s)` by itself, R12;
     `rw [seqProb]` first, R3, only shows you the product.)
-/
-- BEGIN SPEC
theorem seqProb_nonneg {V : Type} (model : List V → V → ℝ) (ctx s : List V)
    (h0 : ∀ c v, 0 ≤ model c v) : 0 ≤ seqProb model ctx s :=
-- END SPEC
  by
    -- WHY: `generalizing ctx`, since the step uses the hypothesis at `ctx ++ [v]`.
    induction s generalizing ctx with
    | nil =>
      rw [seqProb]
      norm_num
    | cons v s ih =>
      exact mul_nonneg (h0 ctx v) (ih (ctx ++ [v]))

/- SKELETON · sum_seqProb_eq_one
  1. Induct on `T`, keeping `ctx` general:                                  R1
  2. Case `0`: `simp` evaluates the sum over the one sequence of length 0;
     then `rw` with the `[]` equation of `seqProb` closes `1 = 1`:          R5, R3
  3. Case `T + 1`:
       split each sequence into its first token and the rest              R6 → R7
       turn the list into `x :: (rest)` under the two sums                 R8
       one equation of `seqProb` under the sums                            R9
       pull `model ctx x` out of the inner sum                             R10
       the inner sum is `ih (ctx ++ [x])`, i.e. `1`; drop the `* 1`        R11
       what is left is `h1 ctx`; `exact` it.
     From R8 on, `rw` fails: each target sits under `∑ x`. Use `simp only`.
-/
-- BEGIN SPEC
theorem sum_seqProb_eq_one {V : Type} [Fintype V] {T : ℕ} (model : List V → V → ℝ)
    (ctx : List V) (h1 : ∀ c, ∑ v, model c v = 1) :
    ∑ s : Fin T → V, seqProb model ctx (List.ofFn s) = 1 :=
-- END SPEC
  by
    induction T generalizing ctx with
    | zero =>
      simp
      rw [seqProb]
    | succ T ih =>
      -- WHY: a sequence of length `T + 1` is a first token and a sequence of length `T`.
      rw [← (Fin.consEquiv _).sum_comp, Fintype.sum_prod_type]
      simp only [List.ofFn_succ, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ, seqProb]
      -- WHY: `simp only`, not `rw`: the factor and `ih`'s sum sit under the outer `∑ x`.
      simp only [← mul_sum, ih, mul_one]
      exact h1 ctx

/- SKELETON · sum_seqProb_append
  Use the theorem above.
  1. Induct on the prefix `s`, keeping `ctx` general:                       R1
  2. Case `[]`: up to unfolding (`[] ++ t` is `t`, `seqProb model ctx []`
     is `1`) the goal is `sum_seqProb_eq_one` at `ctx`; `exact` it:         R12
  3. Case `v :: s`: move `v` to the front of `v :: s ++ …` and apply the
     equation of `seqProb` on both sides (one `simp only` with both):       R13, R9
     pull `model ctx v` out of the sum (top level, so `rw` works), then
     `rw [ih]` closes the goal:                                             R10 (W4), rw [ih]
-/
-- BEGIN SPEC
theorem sum_seqProb_append {V : Type} [Fintype V] {T : ℕ} (model : List V → V → ℝ)
    (ctx s : List V) (h1 : ∀ c, ∑ v, model c v = 1) :
    ∑ s' : Fin T → V, seqProb model ctx (s ++ List.ofFn s') = seqProb model ctx s :=
-- END SPEC
  by
    induction s generalizing ctx with
    | nil =>
      -- WHY: `exact` unfolds `[] ++ t` to `t` and `seqProb model ctx []` to `1`.
      exact sum_seqProb_eq_one model ctx h1
    | cons v s ih =>
      simp only [List.cons_append, seqProb]
      rw [← mul_sum, ih]

end M275

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Every proof is an induction (on `s`, on `T`, on the prefix `s`), and in every step the context
    grows: `seqProb model ctx (v :: s)` calls `seqProb model (ctx ++ [v]) s`. So the induction
    hypothesis must hold for all contexts: `induction … generalizing ctx`.
H2. For the sum: a sequence of length `T + 1` is a first token plus a sequence of length `T`
    (`Fin.consEquiv`). Re-index the sum with `Equiv.sum_comp`, split it with `Fintype.sum_prod_type`,
    and simplify the list to `x :: List.ofFn …`. Then `seqProb` factors out `model ctx x`
    (`Finset.mul_sum`), the inner sum is `1` by `ih`, and the outer one is `1` by `h1`.
    The marginal: induct on `s`; the `[]` case is the theorem above, the `v :: s` case is
    `Finset.mul_sum` and `ih`.
H3. Sum, step case:
      `rw [← (Fin.consEquiv _).sum_comp, Fintype.sum_prod_type]`
      `simp only [List.ofFn_succ, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ, seqProb]`
      `simp only [← mul_sum, ih, mul_one]`, then `exact h1 ctx`.
    Zero case: `simp`, then `rw [seqProb]`. Nonnegativity, step case:
      `exact mul_nonneg (h0 ctx v) (ih (ctx ++ [v]))`.
    Marginal: `exact sum_seqProb_eq_one model ctx h1` for `[]`, and
      `simp only [List.cons_append, seqProb]; rw [← mul_sum, ih]` for `v :: s`.
-/
