/- Guide for M200 (Chomsky-normal-form derivations are Mathlib derivations).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`T` is the type of terminals, `N` the type of nonterminals, `G` any Mathlib grammar, `r` any rule, and
`p u v w` are strings of symbols. `P` stands for "the rest of your goal": the step changes only the part
shown inside `P (…)`. A hypothesis `h` or `k` in an entry is often only there to finish the example; it
shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (words of doubled letters, and the
grammar S → true S | false over `Bool`).
Assumed: Lean basics.
-/
import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Tactic

namespace M200Guide

/-- `Pairs n w`: the word `w` is made of `n` doubled letters, such as `aabb` with `n = 2`. -/
inductive Pairs {α : Type} : ℕ → List α → Prop
  | two (x : α) : Pairs 1 [x, x]
  | join (m n : ℕ) (s t : List α) (hs : Pairs m s) (ht : Pairs n t) : Pairs (m + n) (s ++ t)

/-! # Part R · Reference entries -/

/-! ## Induction on a proof -/

/-! ### R1. `induction h` for `h : Pairs n w`, an inductive predicate · goal list: one goal per constructor
Each argument of the constructor that is itself a `Pairs` gives one induction hypothesis, so `join` gives
two. The entry writes `=> ?_` so that both cases show up as goals; in the exercise you may put the
tactics right after each `=>` instead. -/
example {α : Type} (Q : ℕ → List α → Prop) (h2 : ∀ x, Q 1 [x, x])
    (hj : ∀ m n s t, Q m s → Q n t → Q (m + n) (s ++ t)) (n : ℕ) (w : List α) (h : Pairs n w) :
    Q n w := by
  induction h with | two x => ?_ | join m n s t hs ht ihs iht => ?_
  · exact h2 x
  · exact hj m n s t ihs iht

/-! ### R2. `List.map_append` · goal: `map` of a joined list → two `map`s joined -/
example {α β : Type} (f : α → β) (s t : List α) (P : List β → Prop) (h : P (s.map f ++ t.map f)) :
    P ((s ++ t).map f) := by
  rw [List.map_append]
  exact h

/-! ## A derivation of one step -/

/-! ### R3. `ContextFreeGrammar.Produces.single` · goal: a derivation → a single step -/
example {T : Type} (G : ContextFreeGrammar T) (u v : List (Symbol T G.NT)) (h : G.Produces u v) :
    G.Derives u v := by
  refine ContextFreeGrammar.Produces.single ?_
  exact h

/-! ### R4. `refine ⟨r, ?_, ?_⟩` · goal: one step → `r` is a rule of `G`, and `r` rewrites `u` to `v`
`G.Produces u v` is defined as `∃ r ∈ G.rules, r.Rewrites u v`. -/
example {T : Type} (G : ContextFreeGrammar T) (r : ContextFreeRule T G.NT)
    (u v : List (Symbol T G.NT)) (hr : r ∈ G.rules) (h : r.Rewrites u v) : G.Produces u v := by
  refine ⟨r, ?_, ?_⟩
  · exact hr
  · exact h

/-! ### R5. `ContextFreeRule.Rewrites.input_output` · closes the goal: a rule rewrites its left side,
alone in the string, to its right side. A rule is a pair `⟨left side, right side⟩`. -/
example {T N : Type} (A : N) (s : List (Symbol T N)) :
    (⟨A, s⟩ : ContextFreeRule T N).Rewrites [.nonterminal A] s := by
  exact ContextFreeRule.Rewrites.input_output

/-! ## The rule is in the grammar -/

/-! ### R6. `Finset.mem_union` · goal: membership in a union of finite sets → an `∨` -/
example {α : Type} [DecidableEq α] (s t : Finset α) (x : α) (h : x ∈ s ∨ x ∈ t) : x ∈ s ∪ t := by
  rw [Finset.mem_union]
  exact h

/-! ### R7. `List.mem_toFinset` · goal: membership in `l.toFinset` → membership in the list `l` -/
example {α : Type} [DecidableEq α] (l : List α) (x : α) (h : x ∈ l) : x ∈ l.toFinset := by
  rw [List.mem_toFinset]
  exact h

/-! ### R8. `List.mem_map` · goal: `y` is in `l.map f` → some element of `l` is sent to `y` -/
example {α β : Type} (f : α → β) (l : List α) (y : β) (h : ∃ a, a ∈ l ∧ f a = y) : y ∈ l.map f := by
  rw [List.mem_map]
  exact h

/-! ### R9. `simpa using h` · closes the goal: simplifies the goal and `h`, then matches them
`simp` uses R6, R7 and R8 by itself and compares the rules part by part. The first example shows what
`simp` turns the goal into; the second does everything in one step. -/
example {T N : Type} [DecidableEq T] [DecidableEq N] (l : List (N × N)) (A B : N) (h : (A, B) ∈ l) :
    (⟨A, [.nonterminal B]⟩ : ContextFreeRule T N) ∈
      (l.map fun (X, Y) => (⟨X, [.nonterminal Y]⟩ : ContextFreeRule T N)).toFinset := by
  simp
  exact h

example {T N : Type} [DecidableEq T] [DecidableEq N] (l : List (N × N)) (A B : N) (h : (A, B) ∈ l) :
    (⟨A, [.nonterminal B]⟩ : ContextFreeRule T N) ∈
      (l.map fun (X, Y) => (⟨X, [.nonterminal Y]⟩ : ContextFreeRule T N)).toFinset := by
  simpa using h

/-! ## Longer derivations -/

/-! ### R10. `ContextFreeGrammar.Derives.trans (v := v)` · goal → two goals: up to `v`, then on from `v`
`(v := …)` names the string in the middle. If you already have both parts, `h₁.trans h₂` is the proof. -/
example {T : Type} (G : ContextFreeGrammar T) (u v w : List (Symbol T G.NT))
    (h₁ : G.Derives u v) (h₂ : G.Derives v w) : G.Derives u w := by
  refine ContextFreeGrammar.Derives.trans (v := v) ?_ ?_
  · exact h₁
  · exact h₂

example {T : Type} (G : ContextFreeGrammar T) (u v w : List (Symbol T G.NT))
    (h₁ : G.Derives u v) (h₂ : G.Derives v w) : G.Derives u w := by
  exact h₁.trans h₂

/-! ### R11. `h.append_right p` for `h : G.Derives v w` · context gains the derivation with `p` added on
the RIGHT of both strings. The lemma is `ContextFreeGrammar.Derives.append_right`. -/
example {T : Type} (G : ContextFreeGrammar T) (p v w : List (Symbol T G.NT)) (Q : Prop)
    (k : G.Derives (v ++ p) (w ++ p) → Q) (h : G.Derives v w) : Q := by
  have h' := h.append_right p
  exact k h'

/-! ### R12. `h.append_left p` for `h : G.Derives v w` · context gains the derivation with `p` added on
the LEFT of both strings. The lemma is `ContextFreeGrammar.Derives.append_left`. -/
example {T : Type} (G : ContextFreeGrammar T) (p v w : List (Symbol T G.NT)) (Q : Prop)
    (k : G.Derives (p ++ v) (p ++ w) → Q) (h : G.Derives v w) : Q := by
  have h' := h.append_left p
  exact k h'

/-! ### R13. `[x] ++ [y]` and `[x, y]` · `exact` takes one for the other
Lean computes `++` on written-out lists. `change` replaces the goal by such an equal one; you need it only
to see the other form. -/
example {T : Type} (G : ContextFreeGrammar T) (x y : Symbol T G.NT) (w : List (Symbol T G.NT))
    (h : G.Derives ([x] ++ [y]) w) : G.Derives [x, y] w := by
  change G.Derives ([x] ++ [y]) w
  exact h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. A fact about every `Pairs n w`, by induction on the proof (R1): the length is `2 * n`
In the second case the goal is about `s ++ t`, the hypotheses about `s` and `t`. A lemma about `++` splits
the goal, so that both hypotheses fit. -/
example {α : Type} (n : ℕ) (w : List α) (h : Pairs n w) : w.length = 2 * n := by
  induction h with | two x => ?_ | join m n s t hs ht ihs iht => ?_
  · rfl
  rw [List.length_append]
  rw [ihs, iht]
  ring

/-- The rule S → true S. -/
abbrev ruleLoop : ContextFreeRule Bool Unit := ⟨(), [.terminal true, .nonterminal ()]⟩
/-- The rule S → false. -/
abbrev ruleStop : ContextFreeRule Bool Unit := ⟨(), [.terminal false]⟩
/-- S → true S | false: the words `true … true false`. -/
abbrev k : ContextFreeGrammar Bool := ⟨Unit, (), {ruleLoop, ruleStop}⟩

/-! ### W2. One step, with the rule named: R3, R4, R5. Here the grammar lists its rules, and `simp` finds one -/
theorem loop_once : k.Derives [.nonterminal ()] [.terminal true, .nonterminal ()] := by
  refine ContextFreeGrammar.Produces.single ?_
  refine ⟨ruleLoop, ?_, ?_⟩
  · simp
  · exact ContextFreeRule.Rewrites.input_output

/-! ### W3. The same derivation used twice, the second time with a `true` in front of it: R12, R10, R13
`loop_once` starts from `S` alone. After one use the string is `true S`, so the second use needs `true`
added on the left of both sides. -/
example : k.Derives [.nonterminal ()] [.terminal true, .terminal true, .nonterminal ()] := by
  have h' := loop_once.append_left [.terminal true]
  exact loop_once.trans h'

end M200Guide
