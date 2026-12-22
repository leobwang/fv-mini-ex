/- M292 | Polynomial identity testing at a random point | 10-15 min | Polynomial, roots, natDegree, Finset.filter, card, calc, PMF.uniformOfFintype, toOuterMeasure, ENNReal, gcongr, randomized algorithm, mathlib
GOAL
  A randomized test for `f = g`, where `f` and `g` are polynomials over a finite field `F`: draw one point
  `r` uniformly from `F`, evaluate both there, and answer "equal" if `f.eval r = g.eval r`. The answer can
  only be wrong when `f ≠ g`. Let `d` be a bound on both degrees (`f.natDegree ≤ d`, `g.natDegree ≤ d`).
  For `f ≠ g`, prove that at most `d` points `r` give the wrong answer (`pit_card`), and so that its
  probability is at most `d / |F|` (`pit_prob`). `|F|`, written `Fintype.card F`, is the number of elements
  of `F`. `(PMF.uniformOfFintype F).toOuterMeasure A` is the probability that a uniform draw lands in the
  set `A`, a number in `ENNReal` (the reals ≥ 0, with ∞).
BANNED: schwartz_zippel_totalDegree, schwartz_zippel_sum_degreeOf, schwartz_zippel_sup_sum, eq_of_natDegree_lt_card_of_eval_eq, eq_of_natDegree_lt_card_of_eval_eq', eq_zero_of_natDegree_lt_card_of_eval_eq_zero, eq_zero_of_natDegree_lt_card_of_eval_eq_zero', eq_of_degree_sub_lt_of_eval_finset_eq, eq_of_degrees_lt_of_eval_finset_eq, eq_of_degree_sub_lt_of_eval_index_eq, eq_of_degrees_lt_of_eval_index_eq, eq_zero_of_degree_lt_of_eval_finset_eq_zero, eq_zero_of_degree_lt_of_eval_index_eq_zero

GUIDE
  Entries R1–R18: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M292

/- SKELETON · pit_card
  1. The difference is not the zero polynomial; name this fact `hne`:       R1
  2. Every point that gives the wrong answer is a root of `f - g`:
       hsub : (Finset.univ.filter fun r => f.eval r = g.eval r) ⊆ (f - g).roots.toFinset
       take a point `r` of the left set; read off its equation              R2 → R3
       membership in the root set → an equation between values              R4 → R5 → R6
       value of a difference → the equation you already have                R7 → R8
     Now `hr : r ∈ Finset.univ ∧ Polynomial.eval r f = Polynomial.eval r g`
     and the goal is `Polynomial.eval r f = Polynomial.eval r g`.
  3. Bound the number of points by a chain of `≤`:                          R9
       number of points ≤ size of the root set                              R10
                        ≤ number of roots, counted with multiplicity        R11
                        ≤ degree of `f - g`                                 R12
                        ≤ the larger of the two degrees                     R13
                        ≤ d                                                 R14
-/
-- BEGIN SPEC
theorem pit_card {F : Type} [Field F] [Fintype F] [DecidableEq F] (f g : Polynomial F) (d : ℕ)
    (hfg : f ≠ g) (hf : f.natDegree ≤ d) (hg : g.natDegree ≤ d) :
    (Finset.univ.filter fun r => f.eval r = g.eval r).card ≤ d :=
-- END SPEC
  by
    -- WHY: `roots 0` is empty by convention, so `mem_roots` needs a proof that the polynomial is not 0.
    have hne : f - g ≠ 0 := sub_ne_zero.mpr hfg
    have hsub : (Finset.univ.filter fun r => f.eval r = g.eval r) ⊆ (f - g).roots.toFinset := by
      intro r hr
      rw [Finset.mem_filter] at hr
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def, Polynomial.eval_sub,
        sub_eq_zero]
      exact hr.2
    calc (Finset.univ.filter fun r => f.eval r = g.eval r).card
      _ ≤ (f - g).roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ (f - g).roots.card := Multiset.toFinset_card_le _
      _ ≤ (f - g).natDegree := Polynomial.card_roots' _
      _ ≤ max f.natDegree g.natDegree := Polynomial.natDegree_sub_le f g
      _ ≤ d := max_le hf hg

/- SKELETON · pit_prob
  1. Probability → (size of the event) / |F|:                               R15
  2. Size of the event → size of a filtered `Finset`, as in `pit_card`:     R16 → R17
     The goal is now
       ↑{x | Polynomial.eval x f = Polynomial.eval x g}.card / ↑(Fintype.card F) ≤ ↑d / ↑(Fintype.card F)
     R17 is optional: `exact` in step 4 also accepts the goal without it. R17 only makes the goal
     easier to read.
  3. Both sides have the same denominator; compare the numerators:          R18
  4. What is left is the first theorem:                                     pit_card
-/
-- BEGIN SPEC
theorem pit_prob {F : Type} [Field F] [Fintype F] [DecidableEq F] (f g : Polynomial F) (d : ℕ)
    (hfg : f ≠ g) (hf : f.natDegree ≤ d) (hg : g.natDegree ≤ d) :
    (PMF.uniformOfFintype F).toOuterMeasure {r | f.eval r = g.eval r}
      ≤ (d : ENNReal) / (Fintype.card F : ENNReal) :=
-- END SPEC
  by
    rw [PMF.toOuterMeasure_uniformOfFintype_apply, Fintype.card_subtype]
    simp only [Set.mem_setOf_eq]
    gcongr
    exact pit_card f g d hfg hf hg

end M292

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. `f` and `g` agree at `r` exactly when `f - g` has the root `r`. How many roots can a nonzero polynomial
    have? The second theorem only divides the first one by `|F|`.
H2. `pit_card`: get `f - g ≠ 0` (R1), show that the set of bad points is a subset of the root set (R2–R8),
    then chain five inequalities with `calc` (R9–R14).
    `pit_prob`: rewrite the probability to a quotient of two counts (R15–R17), drop the denominator (R18),
    and use `pit_card`.
H3. `have hne : f - g ≠ 0 := sub_ne_zero.mpr hfg`. Inside `hsub`, after `intro r hr`:
    `rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def, Polynomial.eval_sub, sub_eq_zero]`.
    The chain starts `calc _ ≤ (f - g).roots.toFinset.card := Finset.card_le_card hsub`.
    `pit_prob` ends with `gcongr`, then `exact pit_card f g d hfg hf hg`.
-/
