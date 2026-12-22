/- M300 | Stable roommates can have no stable matching | 15-20 min | stable matching, involution, Fin, omega, rcases, refine, unfold, simp, mathlib
GOAL
  Four persons 0, 1, 2, 3 must share two double rooms. `rank i j` is the place of person `j` on person
  `i`'s list, 0 = best: 0 likes 1 best, 1 likes 2 best, 2 likes 0 best, and all three put 3 last.
  A pairing is a function `μ`, person → roommate, with `μ i ≠ i` and `μ (μ i) = i`. Persons `i` and `j`
  block `μ` when they are not roommates but each prefers the other to their own roommate.
  Prove that every pairing has a blocking pair, so no pairing is stable.
BANNED: decide, of_decide_eq_true, fin_cases

GUIDE
  Entries R1–R9: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M300

-- BEGIN SPEC
/-- `rank i j`: the place of person `j` on person `i`'s list, 0 = best. Row = the person who ranks.
The diagonal entry 3 is a filler: nobody can be their own roommate. -/
def rank : Fin 4 → Fin 4 → ℕ :=
  ![![3, 0, 1, 2],
    ![1, 3, 0, 2],
    ![0, 1, 3, 2],
    ![0, 1, 2, 3]]

/-- `μ` (person → roommate) is a pairing: nobody is alone, and my roommate's roommate is me. -/
def IsPairing (μ : Fin 4 → Fin 4) : Prop :=
  ∀ i, μ i ≠ i ∧ μ (μ i) = i

/-- Persons `i` and `j` block `μ`: they are two different persons, not roommates, `i` prefers `j` to
the roommate `μ i`, and `j` prefers `i` to the roommate `μ j`. -/
def Blocks (μ : Fin 4 → Fin 4) (i j : Fin 4) : Prop :=
  i ≠ j ∧ μ i ≠ j ∧ rank i j < rank i (μ i) ∧ rank j i < rank j (μ j)
-- END SPEC

/- SKELETON · no_stable
  1. `intro μ h`. Then prove once, BEFORE splitting, that "is the roommate of" goes both ways:
       sym : ∀ i j, μ i = j → μ j = i                         intro i j e, then R1 → R2
  2. Person 3 has one of the three others as roommate:
       hc : μ 3 = 0 ∨ μ 3 = 1 ∨ μ 3 = 2                       R1 → R3
     Split into the three cases:                              R4
       h3 : μ 3 = 0 ⊢ ∃ i j, Blocks μ i j      (and the same with 1 and with 2)
  3. In each case, find the rest of `μ`:
       the roommate of 3 has roommate 3                       R5
         h3 : μ 3 = 0, h0 : μ 0 = 3 ⊢ ∃ i j, Blocks μ i j
       take one of the two persons left, and exclude everybody
       but the other one                                      R1, R5 → R6
       the other one, by `sym` again                          R5
  4. On paper, with all of `μ` known: which two prefer each other to their roommates?
     Name that pair:                                          R7
  5. Check the pair: replace the name `Blocks`, then put in the known values of `μ` and
     compare the ranks:                                       R8 → R9
-/
-- BEGIN SPEC
theorem no_stable : ∀ μ : Fin 4 → Fin 4, IsPairing μ → ∃ i j, Blocks μ i j :=
-- END SPEC
  by
    intro μ h
    -- WHY: proved before the split, so all three cases can use it.
    have sym : ∀ i j, μ i = j → μ j = i := by
      intro i j e
      obtain ⟨_, q⟩ := h i
      rw [← e]
      exact q
    have hc : μ 3 = 0 ∨ μ 3 = 1 ∨ μ 3 = 2 := by
      obtain ⟨p, _⟩ := h 3
      omega
    rcases hc with h3 | h3 | h3
    · -- 3 lives with 0, and 1 with 2
      have h0 := sym 3 0 h3
      have h1 : μ 1 = 2 := by
        obtain ⟨p, _⟩ := h 1
        have b := sym 1 0
        have c := sym 1 3
        omega
      have h2 := sym 1 2 h1
      refine ⟨2, 0, ?_⟩
      unfold Blocks
      simp [rank, h0, h2]
    · -- 3 lives with 1, and 0 with 2
      have h1 := sym 3 1 h3
      have h0 : μ 0 = 2 := by
        obtain ⟨p, _⟩ := h 0
        have b := sym 0 1
        have c := sym 0 3
        omega
      refine ⟨0, 1, ?_⟩
      unfold Blocks
      simp [rank, h0, h1]
    · -- 3 lives with 2, and 0 with 1
      have h2 := sym 3 2 h3
      have h0 : μ 0 = 1 := by
        obtain ⟨p, _⟩ := h 0
        have b := sym 0 2
        have c := sym 0 3
        omega
      have h1 := sym 0 1 h0
      refine ⟨1, 2, ?_⟩
      unfold Blocks
      simp [rank, h1, h2]

end M300

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Everybody ranks 3 last, so 3's roommate would leave 3 for anybody. Persons 0, 1, 2 like each other
    in a circle, so one of the other two would rather live with 3's roommate than with their own.
    Split on who 3's roommate is.
H2. One fact `sym : ∀ i j, μ i = j → μ j = i` (R1, R2) does most of the work. The split comes from
    `μ 3 ≠ 3` and `omega` (R3, R4). In a case, `omega` finds a roommate from `μ i ≠ i` and instances of
    `sym` (R5, R6). Then give the pair (R7) and compute (R8, R9).
H3. Case `h3 : μ 3 = 0`: `have h0 := sym 3 0 h3`. For `h1 : μ 1 = 2`, collect `μ 1 ≠ 1`, `sym 1 0` and
    `sym 1 3`, then `omega`. `have h2 := sym 1 2 h1`. The pair is `refine ⟨2, 0, ?_⟩`; finish with
    `unfold Blocks` and `simp [rank, h0, h2]`. The other two cases follow the circle 0 → 1 → 2 → 0.
-/
