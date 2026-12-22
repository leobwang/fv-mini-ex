/- Guide for E128 (Running a DFA on a word).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's (an automaton for "all letters
are `a`").
Assumed: Lean basics (E001–E033).
-/
import Mathlib

namespace E128Guide

/-- An alphabet with two letters. -/
inductive AB | a | b

/-- `true` for the letter `a`, `false` for the letter `b`. -/
def isA : AB → Bool
  | .a => true
  | .b => false

/-- Its state is `true` as long as every letter read so far was `a`. -/
def allA : DFA AB Bool where
  step s x := s && isA x
  start := true
  accept := {true}

/-! # Part R · Reference entries -/

/-! ## From the language to the run -/

/-! ### R1. `rw [DFA.mem_accepts]` · goal: `w ∈ M.accepts` → `M.eval w ∈ M.accept`
`M.accepts` is a set of words; `M.accept` is a set of states. -/
example {α σ : Type} (M : DFA α σ) (w : List α) (h : M.eval w ∈ M.accept) : w ∈ M.accepts := by
  rw [DFA.mem_accepts]
  exact h

/-! ### R2. `rfl` · closes `M.eval w ∈ M.accept` when `M` and `w` are concrete, `M.accept` is `{a}`,
and the run ends in `a`
`x ∈ {a}` unfolds to `x = a`, and `rfl` computes both sides. -/
example : allA.eval [.a, .a] ∈ allA.accept := by
  rfl

/-! ## The run, letter by letter -/

/-! ### R3. `rw [DFA.eval]` · goal: `M.eval w` → `M.evalFrom M.start w` (unfolds a definition) -/
example {α σ : Type} (M : DFA α σ) (w : List α) (P : σ → Prop) (h : P (M.evalFrom M.start w)) :
    P (M.eval w) := by
  rw [DFA.eval]
  exact h

/-! ### R4. `rw [DFA.evalFrom_cons]` · goal: read the first letter `a`; the state `s` → `M.step s a`
`[a]` is `a :: []`, so this also reads the letter of a one-letter word. -/
example {α σ : Type} (M : DFA α σ) (s : σ) (a : α) (w : List α) (P : σ → Prop)
    (h : P (M.evalFrom (M.step s a) w)) : P (M.evalFrom s (a :: w)) := by
  rw [DFA.evalFrom_cons]
  exact h

/-! ### R5. `rw [DFA.evalFrom_nil]` · goal: no letters left, so the run ends in the current state -/
example {α σ : Type} (M : DFA α σ) (s : σ) (P : σ → Prop) (h : P s) : P (M.evalFrom s []) := by
  rw [DFA.evalFrom_nil]
  exact h

/-! ## Computing with a concrete automaton -/

/-! ### R6. `simp only [M]` · goal: the fields of the defined automaton `M` → their values -/
example (x : AB) (P : Bool → Set Bool → Prop) (h : P (true && isA x) {true}) :
    P (allA.step allA.start x) allA.accept := by
  simp only [allA]
  exact h

/-! ### R7. `decide` · closes a concrete statement about `Bool`, such as `x ∉ {a}`, by computing it
`{a}` must be written out: `decide` does not find a set behind a name such as `allA.accept`. -/
example : (true && false) ∉ ({true} : Set Bool) := by
  decide

/-! # Part W · Worked combinations (not the exercise's object) -/

/-! ### W1. An accepted word: R1, then R2 -/
example : [.a, .a, .a] ∈ allA.accepts := by
  rw [DFA.mem_accepts]
  rfl

/-! ### W2. A rejected word of two letters: R1, R3, R4 once per letter, R5, R6, R7 -/
example : [.a, .b] ∉ allA.accepts := by
  rw [DFA.mem_accepts]
  rw [DFA.eval]
  rw [DFA.evalFrom_cons]
  rw [DFA.evalFrom_cons]
  rw [DFA.evalFrom_nil]
  simp only [allA]
  decide

/-! ### W3. The same in one step: give `simp` R1, R3, the automaton, and the function `isA` it uses
`simp` uses R4, R5 and `Set.mem_singleton_iff : x ∈ {a} ↔ x = a` by itself. -/
example : [.a, .b] ∉ allA.accepts := by
  simp [DFA.mem_accepts, DFA.eval, allA, isA]

end E128Guide
