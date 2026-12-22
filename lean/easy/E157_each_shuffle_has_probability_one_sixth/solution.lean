/- E157 | A uniform shuffle of three cards | 2-3 min | PMF, uniformOfFintype, Equiv.Perm, Fintype.card_perm, factorial, mathlib
GOAL
  An ordering of a 3-card deck is a permutation `σ : Equiv.Perm (Fin 3)`: a bijection from the positions
  `{0, 1, 2}` to the cards `{0, 1, 2}`. A perfect shuffle picks one uniformly at random; it is the
  distribution `PMF.uniformOfFintype (Equiv.Perm (Fin 3))`. Show that every ordering has probability `1/6`.

GUIDE
  Entries R1–R4: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace E157

/- SKELETON · each_perm
  1. Uniform weight → one over the number of orderings:                     R1
       (↑(Fintype.card (Equiv.Perm (Fin 3))))⁻¹ = 1 / 6
  2. Number of orderings → factorial of the number of cards:                R2
       (↑(Fintype.card (Fin 3)).factorial)⁻¹ = 1 / 6
  3. Number of cards → 3:                                                   R3
       (↑(Nat.factorial 3))⁻¹ = 1 / 6
  4. Evaluate the factorial and compare the numerals:                       R4
-/
-- BEGIN SPEC
theorem each_perm (σ : Equiv.Perm (Fin 3)) :
    PMF.uniformOfFintype (Equiv.Perm (Fin 3)) σ = 1 / 6 :=
-- END SPEC
  by
    rw [PMF.uniformOfFintype_apply]
    rw [Fintype.card_perm]
    rw [Fintype.card_fin]
    norm_num

end E157

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Under a uniform distribution every outcome weighs one over the number of outcomes (R1). So the question
    is how many permutations `Fin 3` has.
H2. Rewrite three times: the weight (R1), the number of permutations (R2), the number of cards (R3). What is
    left is a statement about numerals (R4).
H3. `rw [PMF.uniformOfFintype_apply, Fintype.card_perm, Fintype.card_fin]` leaves `(↑(Nat.factorial 3))⁻¹ = 1 / 6`,
    and `norm_num` knows how to evaluate a factorial.
-/
