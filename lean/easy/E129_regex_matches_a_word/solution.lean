/- E129 | A regular expression matches a word | 2-3 min | regular expressions, RegularExpression, Language, matches', RegularExpression.matches'_mul, RegularExpression.matches'_star, RegularExpression.matches'_char, Language.append_mem_mul, Language.join_mem_kstar, List.flatten, show, apply, mathlib
GOAL
  A word over an alphabet `α` is a list `w : List α`, and a language `L : Language α` is a set of
  words. A regular expression `R : RegularExpression α` is syntax, and `R.matches'` is the language
  it describes. Here `char a` matches only the one-letter word `[a]`, `R * S` matches a word of `R`
  followed by a word of `S`, and `R.star` matches any number of words of `R` in a row (also none).
  Prove, for any letters `a` and `b`, that `char a * (char b).star` (on paper: ab*) matches the word
  `[a, b, b]`.

GUIDE
  Entries R1–R8: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

open Computability

namespace E129

/- SKELETON · matches_abb
  1. Turn the regular expression into operations on languages:             R1 → R2 → R3 (once per letter)
       [a, b, b] ∈ {[a]} * {[b]}∗
     (This makes the goal readable; Lean accepts steps 2–5 without it.)
  2. Write the word as (part for `a`) ++ (part for `b*`), then split:      R4 → R5
  3. First part: a one-word language contains its word:                    R6
  4. Second part: write it as the `flatten` of a list of pieces, one
     piece per round of the star. It is then enough to check each piece:   R4 → R7
  5. Every piece is the same word; it lies in the one-word language:       R8 → R6
-/
-- BEGIN SPEC
theorem matches_abb {α : Type} (a b : α) :
    [a, b, b] ∈ (RegularExpression.char a * (RegularExpression.char b).star).matches' :=
-- END SPEC
  by
    rw [RegularExpression.matches'_mul, RegularExpression.matches'_star,
      RegularExpression.matches'_char, RegularExpression.matches'_char]
    show [a] ++ [b, b] ∈ _
    apply Language.append_mem_mul
    · rfl
    · show [[b], [b]].flatten ∈ _
      apply Language.join_mem_kstar
      simp
      rfl

end E129

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Two choices are yours, and no tactic makes them for you: where to cut `[a, b, b]` into a part for
    `a` and a part for `b*`, and how to cut the second part into one piece per round of the star.
H2. Rewrite with the three `matches'` lemmas (R1–R3) to reach `[a, b, b] ∈ {[a]} * {[b]}∗`. State
    each cut with `show` (R4), as `… ++ …` for `*` and as `[…].flatten` for `∗`, then apply
    `Language.append_mem_mul` (R5) or `Language.join_mem_kstar` (R7).
H3. The cuts are `show [a] ++ [b, b] ∈ _` and `show [[b], [b]].flatten ∈ _`. After
    `apply Language.join_mem_kstar`, `simp` leaves `[b] ∈ {[b]}` (R8), which `rfl` closes (R6).
-/
