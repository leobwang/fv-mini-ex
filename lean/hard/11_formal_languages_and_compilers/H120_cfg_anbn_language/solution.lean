/- H120 | The grammar S → aSb or ε generates exactly aⁿbⁿ | 1-1.5 h | ContextFreeGrammar, Derives, Produces, ContextFreeRule.Rewrites.exists_parts, rewrites_iff, induction on a derivation, invariant, List.replicate, List.append_cons_inj_of_notMem, List.map_injective_iff, Language.IsContextFree, mathlib
GOAL
  A context-free grammar rewrites strings of symbols. A symbol is a terminal (a letter of the alphabet,
  here `a` or `b`) or a nonterminal (a placeholder still to be rewritten, here only `S`, written `()`).
  The grammar `g` has the rules `ruleWrap : S → a S b` and `ruleEps : S → ε` (`ε` is the empty string) and
  starts from `S`. One step, `g.Produces u v`, replaces one nonterminal of `u` by the right side of one of its
  rules. `g.Derives u v` means zero or more steps. `g.language` is the set of words (lists of terminals) that
  `S` derives. `anbn` is the set of words aⁿbⁿ: `n` letters `a`, then `n` letters `b`, for some `n`.
  Prove that `g` generates every word aⁿbⁿ and no other word, so `anbn` is context-free: some context-free
  grammar has it as its language.

GUIDE
  Entries R1–R25: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Tactic

namespace H120

-- BEGIN SPEC
inductive AB | a | b
  deriving DecidableEq

/-- The rule S → a S b. -/
abbrev ruleWrap : ContextFreeRule AB Unit := ⟨(), [.terminal .a, .nonterminal (), .terminal .b]⟩

/-- The rule S → ε. -/
abbrev ruleEps : ContextFreeRule AB Unit := ⟨(), []⟩

/-- Nonterminals `Unit` (its one value `()` is S), start symbol S, rules S → a S b and S → ε. -/
abbrev g : ContextFreeGrammar AB := ⟨Unit, (), {ruleWrap, ruleEps}⟩

/-- The words aⁿbⁿ: `n` times the letter `a`, then `n` times the letter `b`. -/
def anbn : Language AB := {w | ∃ n, w = List.replicate n .a ++ List.replicate n .b}
-- END SPEC

/- Short names for the milestones (not part of the spec): the symbol S, and the strings of symbols aⁿ, bⁿ. -/
abbrev S : Symbol AB Unit := .nonterminal ()
abbrev aPow (n : ℕ) : List (Symbol AB Unit) := List.replicate n (.terminal .a)
abbrev bPow (n : ℕ) : List (Symbol AB Unit) := List.replicate n (.terminal .b)

/- SKELETON · wrap_eq   (milestone 1: used by milestones 2 and 4)
  aⁿ (a S b) bⁿ and aⁿ⁺¹ S bⁿ⁺¹ are the same string. Only the brackets differ.
  1. Replace the names `aPow`, `bPow` by their bodies, so that `rw` can see `replicate`:   R1
  2. The new `a` must end up next to `S`, and so must the new `b`. At which end of its
     block does each one go? Split off the `a`, then the `b`:                              R2, R3
     Checkpoint: the right side is
       `replicate n a ++ [a] ++ [S] ++ b :: replicate n b`   (`a`, `b` short for `Symbol.terminal …`)
  3. The rest is regrouping:                                                               R4
-/
-- MILESTONE (optional: change or delete)
theorem wrap_eq (n : ℕ) :
    aPow n ++ ruleWrap.output ++ bPow n = aPow (n + 1) ++ [S] ++ bPow (n + 1) := by
  unfold aPow bPow
  -- WHY: the new `a` goes at the end of its block, the new `b` at the front, so both touch S.
  rw [List.replicate_succ']
  rw [List.replicate_succ]
  simp

/- SKELETON · wrap_derives   (milestone 2: used by the main theorem, direction ⊇)
  1. Induct on `n`:                                                                        R5
     Checkpoint: case zero `⊢ g.Derives [S] (aPow 0 ++ [S] ++ bPow 0)`.
  2. Case zero: that string is `[S]` by computation, so no step is needed:                 R6
  3. Case succ: `ih` derives all but the last step:                                        R7
       name the rule of the last step; it is in the grammar, and it rewrites               R8, R9
       say where it rewrites: the string before `S` and the string after it                R10
     Checkpoint: after `rw` of R10, `⊢ ∃ p q, aPow n ++ [S] ++ bPow n = … ∧ aPow (n + 1) ++ … = …`.
       The first equation holds by `rfl`. The second is milestone 1, right to left (`.symm`).
-/
-- MILESTONE (optional: change or delete)
theorem wrap_derives (n : ℕ) : g.Derives [S] (aPow n ++ [S] ++ bPow n) := by
  induction n with
  | zero => exact ContextFreeGrammar.Derives.refl _
  | succ n ih =>
    refine ContextFreeGrammar.Derives.trans_produces ih ?_
    refine ⟨ruleWrap, by simp, ?_⟩
    rw [ContextFreeRule.rewrites_iff]
    exact ⟨aPow n, bPow n, rfl, (wrap_eq n).symm⟩

/- SKELETON · split_unique   (milestone 3: used by milestone 4)
  There is only one `S` in aⁿ S bⁿ, so there is only one way to cut the string at an `S`.
  1. Say why, as two facts about `S`, one per block:                                       R11
  2. Bring both sides of `h` to the form `before ++ S :: after`:                           R12
     Checkpoint: `h : p ++ S :: q = aPow n ++ S :: bPow n`.
  3. Compare the parts. The lemma wants the side WITHOUT a second `S` on the left:         R13
     You get three equations. The middle one, `S = S`, says nothing.
-/
-- MILESTONE (optional: change or delete)
theorem split_unique {n : ℕ} {p q : List (Symbol AB Unit)}
    (h : p ++ [S] ++ q = aPow n ++ [S] ++ bPow n) : p = aPow n ∧ q = bPow n := by
  have ha : S ∉ aPow n := by simp
  have hb : S ∉ bPow n := by simp
  simp only [List.append_assoc, List.singleton_append] at h
  -- WHY `h.symm`: the lemma needs "no S" for the parts of the left side, and we know it for aⁿ and bⁿ.
  obtain ⟨hp, _, hq⟩ := (List.append_cons_inj_of_notMem ha hb).mp h.symm
  exact ⟨hp.symm, hq.symm⟩

/- SKELETON · produces_inv   (milestone 4: used by milestone 5)
  What can one step make out of aⁿ S bⁿ?
  1. Take the step `h` apart: a rule `r`, that it is in the grammar, that it rewrites:     R14
  2. Take the rewriting apart: the strings `p` before and `q` after the rewritten symbol.
     Replace `v` by what it equals:                                                        R15
     Checkpoint: `hu : aPow n ++ [S] ++ bPow n = p ++ [Symbol.nonterminal r.input] ++ q`.
     The nonterminal there is `S`: `Unit` has only one value.
  3. Milestone 3 says what `p` and `q` are (turn `hu` around with `.symm`). Replace them:  R16
  4. Which rule was it? Two cases:                                                         R17
       ruleWrap   left side of the `∨`: milestone 1
       ruleEps    right side of the `∨`: nothing was put in place of `S`                   R4
-/
-- MILESTONE (optional: change or delete)
theorem produces_inv {n : ℕ} {v : List (Symbol AB Unit)}
    (h : g.Produces (aPow n ++ [S] ++ bPow n) v) :
    v = aPow (n + 1) ++ [S] ++ bPow (n + 1) ∨ v = aPow n ++ bPow n := by
  obtain ⟨r, hr, hrw⟩ := h
  obtain ⟨p, q, hu, rfl⟩ := hrw.exists_parts
  obtain ⟨rfl, rfl⟩ := split_unique hu.symm
  simp at hr
  rcases hr with rfl | rfl
  · exact Or.inl (wrap_eq n)
  · exact Or.inr (by simp)

/- SKELETON · invariant   (milestone 5: used by the main theorem, direction ⊆)
  Every string on the way, finished or not, has one of two shapes.
  1. Induct on the derivation:                                                             R18
     Checkpoint: case refl `⊢ ∃ n, [S] = aPow n ++ [S] ++ bPow n ∨ [S] = aPow n ++ bPow n`;
     case tail, with `b✝` the string before the last step and `c✝` the one after it,
       `hstep : g.Produces b✝ c✝, ih : ∃ n, b✝ = aPow n ++ [S] ++ bPow n ∨ b✝ = aPow n ++ bPow n`.
  2. Case refl: no step yet. Which `n`, and which side of the `∨`?
  3. Case tail: `ih` gives `n` and two cases for `b✝`; replace `b✝` in each:               R16
       aⁿ S bⁿ   milestone 4 on `hstep`, again two cases. Which `n` now, in each?          R16
       aⁿ bⁿ     no nonterminal is left, so no step is possible: from `hstep`, some
                 nonterminal occurs in aⁿ bⁿ, which `simp` refutes                         R19, R11
-/
-- MILESTONE (optional: change or delete)
theorem invariant {u : List (Symbol AB Unit)} (h : g.Derives [S] u) :
    ∃ n, u = aPow n ++ [S] ++ bPow n ∨ u = aPow n ++ bPow n := by
  induction h with
  | refl => exact ⟨0, Or.inl rfl⟩
  | tail _ hstep ih =>
    obtain ⟨n, rfl | rfl⟩ := ih
    · obtain rfl | rfl := produces_inv hstep
      · exact ⟨n + 1, Or.inl rfl⟩
      · exact ⟨n, Or.inr rfl⟩
    · obtain ⟨r, _, hr⟩ := hstep.exists_nonterminal_input_mem
      simp at hr

/- SKELETON · language_eq_anbn
  Prove milestones 2 and 5 first (2 needs 1; 5 needs 4, and 4 needs 1 and 3). The statement ends in `:=`:
  start the proof with `by`.
  1. Two languages are equal when they have the same words; then split the `↔`:            R20, constructor
  2. Direction →. Optional, only to see that `h` is a derivation: rewrite the membership.  R21
     Milestone 5 on `h` gives `n` and two cases:                                           R16
     a. `h : List.map Symbol.terminal w = aPow n ++ [S] ++ bPow n`: impossible. As a fact `hS`: `S` is in
        `w.map Symbol.terminal`, by `h`. But every symbol there is a terminal:             R11
     b. `h : List.map Symbol.terminal w = aPow n ++ bPow n`: give the `n`:                 R22
        Checkpoint: `⊢ w = List.replicate n AB.a ++ List.replicate n AB.b`.
        `h` is about symbols, the goal about letters. Go to symbols on both sides; this
        needs that different letters are different symbols. Then compute the right side:   R24, `rw [h]`, R23
  3. Direction ←. Take the membership apart; `w` becomes aⁿbⁿ:                             R22
       optional, only to see the goal as a derivation of a string of symbols               R21, R23
       milestone 2 derives all but the last step; then one step with the other rule        R7, R8–R10
     Checkpoint, after `rw` of R10: `⊢ ∃ p q, aPow n ++ [S] ++ bPow n = … ∧ … = p ++ ruleEps.output ++ q`.
-/
-- BEGIN SPEC
theorem language_eq_anbn : g.language = anbn :=
-- END SPEC
  by
    ext w
    constructor
    · intro h
      -- Optional: only shows that `h` is a derivation.
      rw [ContextFreeGrammar.mem_language_iff] at h
      obtain ⟨n, h | h⟩ := invariant h
      · have hS : S ∈ w.map Symbol.terminal := by rw [h]; simp
        simp at hS
      · refine ⟨n, ?_⟩
        have hinj : Function.Injective (Symbol.terminal : AB → Symbol AB Unit) :=
          fun _ _ hxy => Symbol.terminal.inj hxy
        apply List.map_injective_iff.mpr hinj
        rw [h]
        rw [List.map_append, List.map_replicate, List.map_replicate]
    · rintro ⟨n, rfl⟩
      -- Optional: these two lines only show the goal as a derivation of a string of symbols.
      rw [ContextFreeGrammar.mem_language_iff]
      rw [List.map_append, List.map_replicate, List.map_replicate]
      refine ContextFreeGrammar.Derives.trans_produces (wrap_derives n) ?_
      refine ⟨ruleEps, by simp, ?_⟩
      rw [ContextFreeRule.rewrites_iff]
      exact ⟨aPow n, bPow n, rfl, by simp⟩

/- SKELETON · anbn_isContextFree
  1. "Context-free" says that some grammar has this language. Which one?                   R25
-/
-- BEGIN SPEC
theorem anbn_isContextFree : anbn.IsContextFree :=
-- END SPEC
  ⟨g, language_eq_anbn⟩

end H120

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. ⊇: derive aⁿ S bⁿ by wrapping `n` times, then erase the `S`. ⊆: do not reason about finished words
    only. A derivation passes through strings that still contain `S`, so say what EVERY string on the way
    looks like: aⁿ S bⁿ or aⁿ bⁿ. One step keeps this true, because the `S` is unique, so it is clear
    which symbol was replaced.
H2. `wrap_eq`: `List.replicate_succ'` for the `a`s (R2), `List.replicate_succ` for the `b`s (R3).
    `wrap_derives`: induct on `n`. The last step uses `ruleWrap` (R8), and by `rewrites_iff` (R10) you say
    where: aⁿ stands before the `S` and bⁿ after it.
    `split_unique`: `S` is not in `aPow n` and not in `bPow n` (R11). `List.append_cons_inj_of_notMem` (R13)
    turns these two facts and `h` into equations between the parts.
    `produces_inv`: take the step apart down to `p` and `q` (R14, R15), let `split_unique` name them, then
    ask which rule it was (R17).
    `invariant`: induction on the derivation (R18), with `produces_inv` for the last step. The new `n` is
    `n + 1` after `ruleWrap` and `n` after `ruleEps`. For aⁿ bⁿ: `exists_nonterminal_input_mem` (R19).
    `language_eq_anbn`: `invariant h` and `List.map_injective_iff` (R24) for →; `wrap_derives n` and
    `ruleEps` for ←.
H3. One key line each; the lines around it are yours.
    `wrap_derives`, case succ: `refine ContextFreeGrammar.Derives.trans_produces ih ?_`.
    `split_unique`: `(List.append_cons_inj_of_notMem ha hb).mp h.symm`, where `ha` and `hb` are the two facts
    about `S`. It needs `h` in the form of the checkpoint (R12).
    `produces_inv`: `obtain ⟨rfl, rfl⟩ := split_unique hu.symm`.
    `invariant`, case tail, for aⁿ S bⁿ: `obtain rfl | rfl := produces_inv hstep`.
    `language_eq_anbn`, 2a: `have hS : S ∈ w.map Symbol.terminal := by rw [h]; simp`.
    2b: `have hinj : Function.Injective (Symbol.terminal : AB → Symbol AB Unit)`, proved as in R24.
    3: `refine ContextFreeGrammar.Derives.trans_produces (wrap_derives n) ?_`.
-/
