/- M198 | Reversing a regular expression | 5-10 min | RegularExpression, matches', structural induction, Language.reverse, Language.reverse_mul, Kleene star, ext, mathlib
GOAL
  `P` is a regular expression (a syntax tree), and `P.matches'` is the set of words (`List α`) it matches.
  `rrev P` swaps the two parts of every `comp`, so on paper ab* becomes b*a. Prove that `rrev P` matches
  exactly the words of `P` written backwards (`L.reverse`: every word of the set `L` written backwards).

GUIDE
  Entries R1–R11: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib.Computability.RegularExpressions
import Mathlib.Tactic

open Computability

namespace M198

-- BEGIN SPEC
/-- The regular expression read from right to left: every `comp` swaps its two parts.
The comments say what the constructor on the left matches. -/
def rrev {α : Type} : RegularExpression α → RegularExpression α
  | .zero => .zero                         -- matches no word
  | .epsilon => .epsilon                   -- matches only the empty word
  | .char a => .char a                     -- matches only the word `[a]`
  | .plus P Q => .plus (rrev P) (rrev Q)   -- `P` or `Q`
  | .comp P Q => .comp (rrev Q) (rrev P)   -- first `P`, then `Q`
  | .star P => .star (rrev P)              -- any number of rounds of `P`
-- END SPEC

/- SKELETON · rrev_matches
  1. Induction on the tree `P`: one case per constructor, six in all:        R1
  2. In each case, compute one layer of `rrev` and of `matches'`. No regular
     expression operation is left, only operations on languages:            R2 with R3
  3. `zero` and `epsilon`: what is the reverse of these two languages?       R4
  4. `plus`, `comp`, `star`: put the induction hypotheses in on the left     rw [ih…]
     and push `reverse` through the operation on the right:                  R5, R6, R7
     In `comp`, look at the order of the two factors before you rewrite.
  5. `char`: no library lemma reverses a one-word language. Go to words:
       language equation → an `↔` about one word `w`                        R8
       reverse of the language → reverse of `w`                             R9
       membership in a one-word language → an equation, on both sides       R10
       move `reverse` from `w` to the known word, then compute it            R11
     (Here step 2 and R9 only make the goal readable: R10 sees through both.)
-/
-- BEGIN SPEC
theorem rrev_matches {α : Type} (P : RegularExpression α) :
    (rrev P).matches' = P.matches'.reverse :=
-- END SPEC
  by
    induction P with
    | zero =>
      simp only [rrev, RegularExpression.matches']
      rw [Language.reverse_zero]
    | epsilon =>
      simp only [rrev, RegularExpression.matches']
      rw [Language.reverse_one]
    | char a =>
      simp only [rrev, RegularExpression.matches']
      ext w
      rw [Language.mem_reverse]
      -- WHY: `rw [Set.mem_singleton_iff]` fails here, because `{[a]}` is a `Language`, not a `Set`.
      change w = [a] ↔ w.reverse = [a]
      rw [List.reverse_eq_iff, List.reverse_singleton]
    | plus P Q ihP ihQ =>
      simp only [rrev, RegularExpression.matches']
      rw [ihP, ihQ, Language.reverse_add]
    | comp P Q ihP ihQ =>
      simp only [rrev, RegularExpression.matches']
      rw [ihP, ihQ, Language.reverse_mul]
    | star P ih =>
      simp only [rrev, RegularExpression.matches']
      rw [ih, Language.reverse_kstar]

end M198

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Follow the tree. A word of `comp P Q` is a word of `P`, then a word of `Q`. Read backwards, the
    part from `Q` comes first, which is why `rrev` swaps. Mathlib knows this fact about languages.
H2. `induction P with` (R1), then in every case `simp only [rrev, RegularExpression.matches']` (R2, R3).
    Five cases end with one `rw`: the induction hypotheses, then the lemma for that operation, one of
    `Language.reverse_zero`, `reverse_one` (R4), `reverse_add` (R5), `reverse_mul` (R6),
    `reverse_kstar` (R7). The case `char a` is left with `{[a]} = {[a]}.reverse`; start it with `ext w`.
H3. `comp`: `rw [ihP, ihQ, Language.reverse_mul]`. `char`, after `ext w` and
    `rw [Language.mem_reverse]`: `change w = [a] ↔ w.reverse = [a]`, then R11 closes it.
-/
