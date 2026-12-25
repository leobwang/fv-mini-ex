/- M200 | Chomsky-normal-form derivations are Mathlib derivations | 10-15 min | ContextFreeGrammar, ContextFreeGrammar.Derives.trans, ContextFreeGrammar.Derives.append_left, ContextFreeGrammar.Derives.append_right, ContextFreeGrammar.Produces.single, List.toFinset, induction on a predicate, mathlib
GOAL
  A context-free grammar rewrites strings of symbols. A symbol is a terminal (a letter, of type `T`) or a
  nonterminal (a placeholder still to be rewritten, of type `N`). In Chomsky normal form (CNF) every rule
  is `A → B C` or `A → a`, with `A B C` nonterminals and `a` a terminal. `Gen g A w` says that the
  nonterminal `A` generates the word `w` (a list of terminals), by cutting `w` in two at each rule
  `A → B C`. `toCFG g` is the same grammar as a Mathlib `ContextFreeGrammar`, where `Derives u v` says that
  zero or more steps, each replacing one nonterminal by the right side of a rule, turn the string `u` into
  `v`. Prove that whatever `A` generates, Mathlib derives from the one-symbol string `A`.

GUIDE
  Entries R1–R13: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Tactic

namespace M200

-- BEGIN SPEC
/-- A grammar in Chomsky normal form: `(A, B, C) ∈ bin` is the rule A → B C, and `(A, a) ∈ term` is A → a. -/
structure CNF (N T : Type) where
  bin : List (N × N × N)
  term : List (N × T)
  start : N

/-- `Gen g A w`: the nonterminal `A` generates the word `w`. -/
inductive Gen {N T : Type} (g : CNF N T) : N → List T → Prop
  | term (A : N) (a : T) (h : (A, a) ∈ g.term) : Gen g A [a]
  | bin (A B C : N) (u v : List T) (h : (A, B, C) ∈ g.bin) (hB : Gen g B u) (hC : Gen g C v) :
      Gen g A (u ++ v)

/-- The same rules as a Mathlib grammar. `toFinset` turns a list into a finite set. -/
abbrev toCFG {N T : Type} [DecidableEq N] [DecidableEq T] (g : CNF N T) : ContextFreeGrammar T where
  NT := N
  initial := g.start
  rules := (g.bin.map fun (A, B, C) => ⟨A, [.nonterminal B, .nonterminal C]⟩).toFinset ∪
    (g.term.map fun (A, a) => ⟨A, [.terminal a]⟩).toFinset
-- END SPEC

/- SKELETON · gen_derives
  1. Induction on the proof `h` of `Gen g A w`: one case per constructor.     R1
  2. Case `term`, the word is `[a]`. The derivation has one step:             R3
       name the rule; it is in the grammar, and it rewrites `A`               R4, R9, R5
     R9 shows in one go that the rule is in the grammar. By hand: open the
     union, choose its side, then the finite set, then the map.               R6 → R7 → R8
  3. Case `bin`, the word is `u ++ v`. The derivation goes through two
     strings in the middle. Decide what they are:
       one just after the rule A → B C,
       one where `B` has become `u` and `C` is still there.
     Prove the three parts as `have`s:
       hrule  : from `A` to the first middle string, one step as in 2         R3, R4, R9, R5
       hleft  : from the first to the second; `ihB`, with what stands
                to the right of `B` added on both sides                       R11
       hright : from the second to the end; `ihC`, with what stands
                to the left of `C` added on both sides                        R12
  4. Split the word in the goal at the `++`, then chain the three parts:      R2, R10 (R13)
-/
-- BEGIN SPEC
theorem gen_derives {N T : Type} [DecidableEq N] [DecidableEq T] (g : CNF N T) (A : N) (w : List T)
    (h : Gen g A w) : (toCFG g).Derives [.nonterminal A] (w.map .terminal) :=
-- END SPEC
  by
    induction h with
    | term A a h =>
      refine ContextFreeGrammar.Produces.single ?_
      refine ⟨⟨A, [.terminal a]⟩, ?_, ContextFreeRule.Rewrites.input_output⟩
      simpa using h
    | bin A B C u v h _ _ ihB ihC =>
      have hrule : (toCFG g).Derives [.nonterminal A] [.nonterminal B, .nonterminal C] := by
        refine ContextFreeGrammar.Produces.single ?_
        refine ⟨⟨A, [.nonterminal B, .nonterminal C]⟩, ?_, ContextFreeRule.Rewrites.input_output⟩
        simpa using h
      have hleft : (toCFG g).Derives [.nonterminal B, .nonterminal C]
          (u.map .terminal ++ [.nonterminal C]) := ihB.append_right [.nonterminal C]
      have hright : (toCFG g).Derives (u.map .terminal ++ [.nonterminal C])
          (u.map .terminal ++ v.map .terminal) := ihC.append_left (u.map .terminal)
      rw [List.map_append]
      exact hrule.trans (hleft.trans hright)

end M200

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. In the case `bin`, write the derivation on paper: `A ⇒ B C ⇒ … ⇒ u C ⇒ … ⇒ u v`. The induction
    hypothesis `ihB` is about the string `B` alone. In `B C` there is a `C` next to it, so `ihB` does not
    fit until you add that `C` on both sides (R11).
H2. `induction h with | term A a h => … | bin A B C u v h hB hC ihB ihC => …` (R1). The three parts, with
    every `Derives` in the grammar `toCFG g`:
      hrule  : Derives [.nonterminal A] [.nonterminal B, .nonterminal C]
      hleft  : Derives [.nonterminal B, .nonterminal C] (u.map .terminal ++ [.nonterminal C])
      hright : Derives (u.map .terminal ++ [.nonterminal C]) (u.map .terminal ++ v.map .terminal)
    The goal has `(u ++ v).map .terminal`; `rw [List.map_append]` (R2) gives it the shape of `hright`.
H3. A one-step part: `refine ContextFreeGrammar.Produces.single ?_` (R3), then
    `refine ⟨⟨A, [.nonterminal B, .nonterminal C]⟩, ?_, ContextFreeRule.Rewrites.input_output⟩` (R4, R5),
    then `simpa using h` (R9). `hleft` is `ihB.append_right [.nonterminal C]` (R11) and `hright` is
    `ihC.append_left (u.map .terminal)` (R12). The end is `exact hrule.trans (hleft.trans hright)` (R10).
-/
