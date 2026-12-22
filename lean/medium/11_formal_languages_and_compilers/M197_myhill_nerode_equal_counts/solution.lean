/- M197 | Equal counts is not regular (Myhill–Nerode) | 15-20 min | Myhill–Nerode, Language, leftQuotient, IsRegular, List.count, injectivity, infinite sets, mathlib
GOAL
  A word is a `List AB` over the two letters `a` and `b`; `w.count c` is how often the letter `c` occurs
  in `w`. `eqCount` is the language (set of words) with as many `a`s as `b`s, in any order. A language is
  regular when some DFA (deterministic finite automaton: finitely many states, one move per letter, some
  states marked accepting) accepts exactly its words. Prove that `eqCount` is not regular.
  Tool: the left quotient of a language `L` by a word `x` is the set of words `y` with `x ++ y ∈ L`, where
  `x ++ y` is `x` followed by `y`. The Myhill–Nerode theorem, which is in Mathlib, says that `L` is regular
  iff it has only finitely many left quotients.

GUIDE
  Entries R1–R12: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib.Computability.MyhillNerode
import Mathlib.Tactic

namespace M197

-- BEGIN SPEC
inductive AB | a | b
  deriving DecidableEq

/-- The words with as many `a`s as `b`s. -/
def eqCount : Language AB := {w | w.count .a = w.count .b}
-- END SPEC

/- SKELETON · eqCount_not_regular
  1. Regularity → a statement about the set of all left quotients:           R1
  2. Choose a family of words, one word `x n` for each `n : ℕ`, such that no two of them have the same
     left quotient. Which words must an automaton tell apart here? (Your decision.) Prove with `have`:
       hinj : the function `n ↦ left quotient of eqCount by x n` is injective
     a. Take `m`, `n` with equal left quotients, `h`, and tidy `h`:          R2 → R3
     b. Choose one word `z` that completes `x m` to a word of `eqCount`, but completes `x n` only if
        `m = n`. (Your decision; `z` may depend on `m`.) Prove with `have`:
          hz : `z` is in the left quotient by `x m`                          R4 → R5 → R6 → R7 → R8
     c. Carry hz over to the left quotient by `x n`:                         R9
     d. Read hz as an equation between two counts; it gives `m = n`:         R4 → R5 → R6 → R7 → R8
     In b and d, R4 only shows you which word is counted; R5 would work without it. With `rw`, repeat R6
     and then R7 until no count is left on either side of the equation; with `simp`, one call does it (W2).
  3. An injective function on ℕ has infinitely many values. With `have`:
       hinf : the set of the left quotients by the words `x n` is infinite   R10
  4. That set is only a part of the set in the goal. A set with an infinite
     part is infinite, so the inclusion is all that is left to show:         R11
  5. Prove the inclusion, element by element:                                R12
-/
-- BEGIN SPEC
theorem eqCount_not_regular : ¬ eqCount.IsRegular :=
-- END SPEC
  by
    rw [Language.isRegular_iff_finite_range_leftQuotient]
    -- WHY: aⁿ is completed by bⁿ and by no other power of b, so the quotients by a⁰, a¹, a², … all differ.
    have hinj : Function.Injective fun n : ℕ => eqCount.leftQuotient (List.replicate n .a) := by
      intro m n h
      dsimp only at h
      have hz : List.replicate m .b ∈ eqCount.leftQuotient (List.replicate m .a) := by
        rw [Language.mem_leftQuotient]
        change List.count _ _ = List.count _ _
        simp [List.count_replicate]
      rw [h, Language.mem_leftQuotient] at hz
      change List.count _ _ = List.count _ _ at hz
      simp [List.count_replicate] at hz
      exact hz.symm
    have hinf := Set.infinite_range_of_injective hinj
    refine Set.Infinite.mono ?_ hinf
    rintro _ ⟨n, rfl⟩
    exact ⟨List.replicate n .a, rfl⟩

end M197

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Read a word from left to right. After `aaa`, exactly what is missing for a word of `eqCount`? After
    `aaaaa`? A machine must remember that difference, and it has no upper bound. W1 in the guide separates
    two words of another language in the same way.
H2. Take `x n = aⁿ`, that is `List.replicate n .a`, and `z = bᵐ`, that is `List.replicate m .b`:
    `have hinj : Function.Injective fun n : ℕ => eqCount.leftQuotient (List.replicate n .a)`.
    Inside it (R2, R3), `have hz : List.replicate m .b ∈ eqCount.leftQuotient (List.replicate m .a)`, then
    R9 with `h`. For the end: `Set.infinite_range_of_injective` (R10) and `Set.Infinite.mono` (R11).
H3. hz: `rw [Language.mem_leftQuotient]`, `change List.count _ _ = List.count _ _`,
    `simp [List.count_replicate]`. Then `rw [h] at hz` and the same three steps `at hz` leave `hz : n = m`.
    Last step: `refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective hinj)`, then
    `rintro _ ⟨n, rfl⟩`, and the word that `⟨_, rfl⟩` needs is `List.replicate n .a`.
-/
