/- E130 | A two-step context-free derivation | 2-3 min | ContextFreeGrammar, ContextFreeRule, Symbol, ContextFreeGrammar.Derives.trans_produces, ContextFreeGrammar.Produces.single, ContextFreeRule.Rewrites.head, ContextFreeRule.Rewrites.cons, mathlib
GOAL
  A context-free grammar rewrites strings of symbols. A symbol is a terminal (a letter of the
  alphabet, here `a` or `b`) or a nonterminal (a placeholder still to be rewritten, here only `S`,
  written `()`). The grammar `g` has the rules `ruleWrap : S → a S b` and `ruleEps : S → ε`
  (`ε` is the empty string) and starts from `S`. Its language is the set of all-terminal strings
  reachable from `S`. Prove that the word `ab` is in the language, by the derivation `S ⇒ a S b ⇒ a b`.

GUIDE
  Entries R1–R7: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace E130

-- BEGIN SPEC
inductive AB | a | b
  deriving DecidableEq

/-- The rule S → a S b. -/
abbrev ruleWrap : ContextFreeRule AB Unit := ⟨(), [.terminal .a, .nonterminal (), .terminal .b]⟩

/-- The rule S → ε. -/
abbrev ruleEps : ContextFreeRule AB Unit := ⟨(), []⟩

/-- Nonterminals `Unit` (its one value `()` is S), start symbol S, rules S → a S b and S → ε. -/
abbrev g : ContextFreeGrammar AB := ⟨Unit, (), {ruleWrap, ruleEps}⟩
-- END SPEC

/- SKELETON · ab_mem_language
  1. Membership in the language → a derivation from `S`:                    R1
  2. Split off the last step, naming the string `a S b` in the middle:      R2
  3. First goal, `S` derives `a S b`:
       a derivation of one step                                             R3
       name the rule used; it is in the grammar, and it rewrites `S`        R4, R5, R6
  4. Second goal, `a S b` produces `a b`:
       name the rule used; it is in the grammar                             R4, R5
       step over the leading `a`, then rewrite `S`                          R7 → R6
-/
-- BEGIN SPEC
theorem ab_mem_language : [AB.a, AB.b] ∈ g.language :=
-- END SPEC
  by
    rw [ContextFreeGrammar.mem_language_iff]
    refine ContextFreeGrammar.Derives.trans_produces
      (v := [.terminal .a, .nonterminal (), .terminal .b]) ?_ ?_
    · -- S ⇒ a S b
      refine ContextFreeGrammar.Produces.single ?_
      exact ⟨ruleWrap, by simp, ContextFreeRule.Rewrites.head _⟩
    · -- a S b ⇒ a b
      exact ⟨ruleEps, by simp, ContextFreeRule.Rewrites.cons _ (ContextFreeRule.Rewrites.head _)⟩

end E130

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Which rule does each step of `S ⇒ a S b ⇒ a b` use, and at which position in the string? Lean
    cannot guess the middle string `a S b`: you must write it down (R2).
H2. After `rw [ContextFreeGrammar.mem_language_iff]`, use `ContextFreeGrammar.Derives.trans_produces`
    with the middle string as `v` (R2). The first goal needs `Produces.single` (R3) before
    you can name a rule (R4). In the second goal `S` is not at the front, so `Rewrites.cons`
    comes before `Rewrites.head` (R7, R6).
H3. The middle string is `(v := [.terminal .a, .nonterminal (), .terminal .b])`. The second goal is
    `exact ⟨ruleEps, by simp, ContextFreeRule.Rewrites.cons _ (ContextFreeRule.Rewrites.head _)⟩`.
-/
