/- Guide for E130 (A two-step context-free derivation).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`T` is the type of terminals, `N` the type of nonterminals, `g` any grammar, `r` any rule, and
`u v w` are strings of symbols. A hypothesis `h` in an entry is only there to finish the example; it
shows what the goal became.
Part W: worked combinations on a grammar that is NOT the exercise's (S → true S | false, over `Bool`).
Assumed: Lean basics (E001–E033).
-/
import Mathlib

namespace E130Guide

/-! # Part R · Reference entries -/

/-! ## From the language to a derivation -/

/-! ### R1. `ContextFreeGrammar.mem_language_iff` · goal: membership → a derivation from the start symbol
`w` is a list of terminals; `List.map Symbol.terminal w` is the same word as a string of symbols. -/
example {T : Type} (g : ContextFreeGrammar T) (w : List T)
    (h : g.Derives [.nonterminal g.initial] (w.map .terminal)) : w ∈ g.language := by
  rw [ContextFreeGrammar.mem_language_iff]
  exact h

/-! ## Cutting a derivation into steps -/

/-! ### R2. `ContextFreeGrammar.Derives.trans_produces (v := v)` · goal → two goals: up to `v`, then one step
`(v := …)` names the string in the middle. Lean cannot find it by itself. -/
example {T : Type} (g : ContextFreeGrammar T) (u v w : List (Symbol T g.NT))
    (h₁ : g.Derives u v) (h₂ : g.Produces v w) : g.Derives u w := by
  refine ContextFreeGrammar.Derives.trans_produces (v := v) ?_ ?_
  · exact h₁
  · exact h₂

/-! ### R3. `ContextFreeGrammar.Produces.single` · goal: a derivation → a single step -/
example {T : Type} (g : ContextFreeGrammar T) (u v : List (Symbol T g.NT))
    (h : g.Produces u v) : g.Derives u v := by
  refine ContextFreeGrammar.Produces.single ?_
  exact h

/-! ## One step: name the rule -/

/-! ### R4. `refine ⟨r, ?_, ?_⟩` · goal: one step → `r` is a rule of `g`, and `r` rewrites `u` to `v`
`g.Produces u v` is defined as `∃ r ∈ g.rules, r.Rewrites u v`. -/
example {T : Type} (g : ContextFreeGrammar T) (r : ContextFreeRule T g.NT)
    (u v : List (Symbol T g.NT)) (hr : r ∈ g.rules) (h : r.Rewrites u v) : g.Produces u v := by
  refine ⟨r, ?_, ?_⟩
  · exact hr
  · exact h

/-! ### R5. `simp` on `r ∈ {r₁, r₂}` · closes the goal when `r` is one of the listed rules -/
example {T N : Type} [DecidableEq T] [DecidableEq N] (r₁ r₂ : ContextFreeRule T N) :
    r₂ ∈ ({r₁, r₂} : Finset (ContextFreeRule T N)) := by
  simp

/-! ## One step: where the rule is applied -/

/-! ### R6. `ContextFreeRule.Rewrites.head s` · closes the goal: the rule rewrites the first symbol
The first symbol is the rule's left-hand side `r.input`; it is replaced by the right-hand side
`r.output`, and the rest `s` stays. Write `_` for `s` and Lean fills it in. -/
example {T N : Type} (r : ContextFreeRule T N) (s : List (Symbol T N)) :
    r.Rewrites (.nonterminal r.input :: s) (r.output ++ s) := by
  exact ContextFreeRule.Rewrites.head s

/-! ### R7. `ContextFreeRule.Rewrites.cons x` · goal: drop the first symbol `x`, the same on both sides -/
example {T N : Type} (r : ContextFreeRule T N) (x : Symbol T N) (u v : List (Symbol T N))
    (h : r.Rewrites u v) : r.Rewrites (x :: u) (x :: v) := by
  refine ContextFreeRule.Rewrites.cons x ?_
  exact h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-- The rule S → true S. -/
abbrev ruleLoop : ContextFreeRule Bool Unit := ⟨(), [.terminal true, .nonterminal ()]⟩
/-- The rule S → false. -/
abbrev ruleStop : ContextFreeRule Bool Unit := ⟨(), [.terminal false]⟩
/-- S → true S | false: the words `true … true false`. -/
abbrev k : ContextFreeGrammar Bool := ⟨Unit, (), {ruleLoop, ruleStop}⟩

/-! ### W1. A word derived in ONE step, `S ⇒ false`: R1, R3, R4, R5, R6 -/
example : [false] ∈ k.language := by
  rw [ContextFreeGrammar.mem_language_iff]
  refine ContextFreeGrammar.Produces.single ?_
  refine ⟨ruleStop, ?_, ?_⟩
  · simp
  · exact ContextFreeRule.Rewrites.head _

/-! ### W2. Rewriting an `S` that is not at the front: one R7 per symbol before it, then R6 -/
example : ruleStop.Rewrites [.terminal true, .terminal true, .nonterminal ()]
    [.terminal true, .terminal true, .terminal false] := by
  refine ContextFreeRule.Rewrites.cons _ ?_
  refine ContextFreeRule.Rewrites.cons _ ?_
  exact ContextFreeRule.Rewrites.head _

end E130Guide
