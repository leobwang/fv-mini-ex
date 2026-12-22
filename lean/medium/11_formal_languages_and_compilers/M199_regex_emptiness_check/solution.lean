/- M199 | Deciding whether a regular expression matches nothing | 15-20 min | RegularExpression, Language, matches', structural induction, iff, by_contra, zero product, Kleene star, mathlib
GOAL
  A word over an alphabet `α` is a list `w : List α`; a language `L : Language α` is a set of words,
  and `0` is the language with no words. A regular expression `P : RegularExpression α` is syntax, and
  `P.matches'` is the language it describes. `isEmpty` looks only at the syntax and answers a `Bool`.
  Prove that the answer is right: `isEmpty P` is `true` exactly when `P` matches no word at all.
BANNED: Set.image2_eq_empty_iff, Set.image2_nonempty_iff, Set.mul_eq_empty, Set.mul_nonempty, Set.smul_eq_empty, Set.smul_nonempty

GUIDE
  Entries R1–R22: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib.Computability.RegularExpressions
import Mathlib.Tactic

namespace M199

-- BEGIN SPEC
/-- Does this expression match nothing? Decided by recursion on the syntax, without looking at words. -/
def isEmpty {α : Type} : RegularExpression α → Bool
  | .zero => true                             -- 0: matches nothing
  | .epsilon => false                         -- ε: matches only the empty word
  | .char _ => false                          -- a letter: matches only that one-letter word
  | .plus P Q => isEmpty P && isEmpty Q       -- P + Q: matches what P matches or Q matches
  | .comp P Q => isEmpty P || isEmpty Q       -- P * Q: a word of P followed by a word of Q
  | .star _ => false                          -- P.star: zero or more words of P in a row
-- END SPEC

/- SKELETON · isEmpty_iff
  1. Before the induction, prove two facts about arbitrary languages with `have`:
       hz   : when is a language `0`? Say it with its words, for every language.
              Prove the two directions one at a time:                        R1
         →  Replace `L` by `0`:                                                rw [h], R3
         ←  Compare the two languages word by word:                         R2 → R4 with R3
       hmul : when is a product `l * m` equal to `0`, in terms of `l` and `m`?
              Mathlib does not state this for languages (its lemmas about sets are banned here).
              The two directions:                                            R1
         →  Suppose the right side is false. Then each factor has a word:    R6 → R7 → rw [hz], R8 → R9
            Which word does that put in `l * m`? But `l * m` has none:       R10 → R11 → R12
         ←  One factor is `0`:                                               R13 → rw [h], R14
  2. Induction on `P`; one case per constructor:                             R15
       zero                  both sides of the `↔` are true:                 R5, R17
       epsilon, char, star   both sides are false:                           R4, R16
                             for the right side, name a word that matches:   rw [hz], R8, then R17 or R22
       plus, comp            unfold one level of both sides:                 R18
                             split the `Bool` side and the language side:    R19, then R20 or hmul
                             finish with the induction hypotheses:           R21
-/
-- BEGIN SPEC
theorem isEmpty_iff {α : Type} (P : RegularExpression α) : isEmpty P = true ↔ P.matches' = 0 :=
-- END SPEC
  by
    have hz : ∀ L : Language α, L = 0 ↔ ∀ w, w ∉ L := by
      intro L
      constructor
      · intro h w
        rw [h]
        exact Language.notMem_zero w
      · intro h
        ext w
        exact iff_of_false (h w) (Language.notMem_zero w)
    have hmul : ∀ l m : Language α, l * m = 0 ↔ l = 0 ∨ m = 0 := by
      intro l m
      constructor
      · intro h
        by_contra hne
        rw [not_or, hz, hz, not_forall_not, not_forall_not] at hne
        obtain ⟨⟨u, hu⟩, v, hv⟩ := hne
        rw [hz] at h
        apply h (u ++ v)
        exact Language.append_mem_mul hu hv
      · intro h
        rcases h with h | h
        · rw [h, zero_mul]
        · rw [h, mul_zero]
    induction P with
    | zero => exact iff_of_true rfl rfl
    | epsilon =>
      refine iff_of_false Bool.false_ne_true ?_
      rw [hz, not_forall_not]
      exact ⟨[], rfl⟩
    | char a =>
      refine iff_of_false Bool.false_ne_true ?_
      rw [hz, not_forall_not]
      exact ⟨[a], rfl⟩
    | plus P Q ihP ihQ =>
      change (isEmpty P && isEmpty Q) = true ↔ P.matches' + Q.matches' = 0
      rw [Bool.and_eq_true, add_eq_zero]
      exact and_congr ihP ihQ
    | comp P Q ihP ihQ =>
      change (isEmpty P || isEmpty Q) = true ↔ P.matches' * Q.matches' = 0
      rw [Bool.or_eq_true, hmul]
      exact or_congr ihP ihQ
    | star P ih =>
      refine iff_of_false Bool.false_ne_true ?_
      rw [hz, not_forall_not]
      exact ⟨[], Language.nil_mem_kstar P.matches'⟩

end M199

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Five of the six cases need only "a language is `0` when it has no words". The case `P * Q` needs a
    fact about languages that has nothing to do with regular expressions. State it before the
    induction. How do you build a word of `l * m`, and what do you need for that?
H2. The two facts are `hz : ∀ L : Language α, L = 0 ↔ ∀ w, w ∉ L` and
    `hmul : ∀ l m : Language α, l * m = 0 ↔ l = 0 ∨ m = 0`. For `→` in `hmul`, assume the `∨` is false
    (R6), get `u ∈ l` and `v ∈ m` (R7–R9), and use the word `u ++ v` (R12).
    Matching words: `[]` for `epsilon` and `star`, `[a]` for `char a`. For `star P`, use R22 with the
    language `P.matches'`, not with the expression `P`.
H3. In `hmul`: `by_contra hne`, `rw [not_or, hz, hz, not_forall_not, not_forall_not] at hne`,
    `obtain ⟨⟨u, hu⟩, v, hv⟩ := hne`, `rw [hz] at h`, `apply h (u ++ v)`.
    Case `char a`: `refine iff_of_false Bool.false_ne_true ?_`, `rw [hz, not_forall_not]`, `exact ⟨[a], rfl⟩`.
    Case `comp`: `change (isEmpty P || isEmpty Q) = true ↔ P.matches' * Q.matches' = 0`, then
    `rw [Bool.or_eq_true, hmul]`, then `exact or_congr ihP ihQ`.
-/
