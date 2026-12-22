/- M194 | An NFA guesses the second-from-last symbol | 15-20 min | NFA, stepSet, mem_stepSet, eval_append_singleton, mem_accepts, Language, reverse list induction, case analysis on the last letters, mathlib
GOAL
  An NFA (nondeterministic finite automaton) `M` may have several possible next states, or none:
  `M.step s a` is the SET of states it can move to from state `s` on letter `a`. `M.eval w` is the set of
  states it can be in after reading the word `w`, a list of letters read from left to right. A word is
  accepted if at least one of those states is an accepting one; `M.accepts` is the set of accepted words.
  `second` waits in `q0`. On any `true` it may guess that this letter is the second-from-last and move to
  `q1`; the next letter takes it to the accepting state `q2`, from which it cannot move.
  Prove that it accepts exactly the words whose second-from-last letter is `true`.

GUIDE
  Entries R1–R20: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib.Computability.NFA
import Mathlib.Tactic

namespace M194

-- BEGIN SPEC
inductive Q | q0 | q1 | q2

/-- Reads Booleans. `q0`: still waiting. `q1`: has just guessed. `q2`: one letter after the guess. -/
def second : NFA Bool Q where
  step
    | .q0, b => if b then {.q0, .q1} else {.q0}
    | .q1, _ => {.q2}
    | .q2, _ => ∅
  start := {.q0}
  accept := {.q2}

/-- The words with at least two letters whose second-from-last letter is `true`. -/
def secondFromLast : Language Bool := {w | ∃ u b, w = u ++ [true, b]}
-- END SPEC

/- SKELETON · second_accepts
  Below, "`s` is possible after `w`" means `s ∈ second.eval w`.
  1. Before touching the languages, prove one fact about each state with `have`, in this order:
     a. h0 : after which words `w` is `q0` possible?
          Induction that splits off the LAST letter; empty word:               R1, R9
          Word `w ++ [b]`: the state must come from a state possible after `w`: R2 → R3
          Name that state, then evaluate the step for each letter:             R4, R6 → R7
     b. h1 : `q1` is possible after `w ++ [b]` ↔ a condition on the letter `b` alone.
          No induction. Same start, then the two directions:                   R2 → R3, R12
          →  take the state it came from; all states, all letters:             R5, R6 → R8
          ←  name the state it came from; h0 says it is possible:              R18, R4, R7
     c. h2 : `q2` is possible after `w ++ [b]` ↔ a condition on the states after `w`.
          As in b. In →, two of the six cases survive (one per letter), and the
          hypothesis about the state it came from closes both.
  2. acc : `w` is accepted ↔ one particular state is possible after `w`:       R13, R12
          →  take the accepting state; the rest is true by definition:         R14, R15
          ←  name the accepting state; the rest is again true by definition:   R4, R9, R15
  3. Equality of languages → an `↔` for one word; use acc; split:              R11, rw [acc w], R12
  4. →  Cut off the last letter, use h2, cut off another one, use h1:          R16 → R17, twice
        An empty word is impossible each time:                                 R10
        Two letters are off now. Put the one you know in, name `u` and `b`:    R18, R20
  5. ←  Take `u` and `b` from the hypothesis (as in R5, with `rfl` for the
        equation), regroup the word so that it ends in ONE letter, use h2, h1: R19, rw
-/
-- BEGIN SPEC
theorem second_accepts : second.accepts = secondFromLast :=
-- END SPEC
  by
    have h0 : ∀ w, Q.q0 ∈ second.eval w := by
      intro w
      induction w using List.reverseRecOn with
      | nil => rfl
      | append_singleton w b ih =>
        rw [NFA.eval_append_singleton, NFA.mem_stepSet]
        refine ⟨.q0, ih, ?_⟩
        cases b <;> simp [second]
    have h1 : ∀ w b, Q.q1 ∈ second.eval (w ++ [b]) ↔ b = true := by
      intro w b
      rw [NFA.eval_append_singleton, NFA.mem_stepSet]
      constructor
      · rintro ⟨t, hS, ht⟩
        cases t <;> cases b <;> simp [second] at ht ⊢
      · rintro rfl
        exact ⟨.q0, h0 w, by simp [second]⟩
    have h2 : ∀ w b, Q.q2 ∈ second.eval (w ++ [b]) ↔ Q.q1 ∈ second.eval w := by
      intro w b
      rw [NFA.eval_append_singleton, NFA.mem_stepSet]
      constructor
      · rintro ⟨t, hS, ht⟩
        cases t <;> cases b <;> simp [second] at ht
        -- WHY: both survivors came from `q1`, one for each letter.
        all_goals exact hS
      · intro h
        exact ⟨.q1, h, by simp [second]⟩
    have acc : ∀ w, w ∈ second.accepts ↔ Q.q2 ∈ second.eval w := by
      intro w
      rw [NFA.mem_accepts]
      constructor
      · rintro ⟨s, rfl, h⟩
        exact h
      · intro h
        exact ⟨.q2, rfl, h⟩
    ext w
    rw [acc w]
    constructor
    · intro h
      rcases List.eq_nil_or_concat' w with rfl | ⟨v, b, rfl⟩
      · cases h
      rw [h2] at h
      rcases List.eq_nil_or_concat' v with rfl | ⟨u, c, rfl⟩
      · cases h
      rw [h1] at h
      subst h
      exact ⟨u, b, by simp⟩
    · rintro ⟨u, b, rfl⟩
      -- WHY: h2 needs a word that ends in one letter, `(u ++ [true]) ++ [b]`.
      rw [List.append_cons, h2, h1]

end M194

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. `second` is in several states at once, so do not ask "which state is it in?". Ask for each state
    separately: what must a word look like for this state to be possible? For `q1` and `q2` one step
    back is enough; only `q0` needs induction (R1).
H2. The four facts:
      `h0 : ∀ w, Q.q0 ∈ second.eval w`
      `h1 : ∀ w b, Q.q1 ∈ second.eval (w ++ [b]) ↔ b = true`
      `h2 : ∀ w b, Q.q2 ∈ second.eval (w ++ [b]) ↔ Q.q1 ∈ second.eval w`
      `acc : ∀ w, w ∈ second.accepts ↔ Q.q2 ∈ second.eval w`
    h0, h1 and h2 begin with `rw [NFA.eval_append_singleton, NFA.mem_stepSet]` (R2, R3), and acc with
    `rw [NFA.mem_accepts]` (R13). Cut words with `List.eq_nil_or_concat'` (R16).
H3. h1, →: `rintro ⟨t, hS, ht⟩`, then `cases t <;> cases b <;> simp [second] at ht ⊢`.
    h1, ←: `rintro rfl`, then `exact ⟨.q0, h0 w, by simp [second]⟩`.
    acc, →: `rintro ⟨s, rfl, h⟩`, then `exact h`.
    Main, →: `rcases List.eq_nil_or_concat' w with rfl | ⟨v, b, rfl⟩`; `cases h` in the first case,
    `rw [h2] at h` in the second. Cut `v` the same way, `rw [h1] at h`, and end with
    `exact ⟨u, b, by simp⟩`. Main, ←: `rintro ⟨u, b, rfl⟩`, then `rw [List.append_cons, h2, h1]`.
-/
