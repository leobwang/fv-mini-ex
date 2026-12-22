/- E128 | Running a DFA on a word | 1-2 min | formal languages, automata, DFA, DFA.accepts, DFA.mem_accepts, DFA.eval, DFA.evalFrom, simp only, rfl, decide, mathlib
GOAL
  A DFA (deterministic finite automaton) `M : DFA α σ` reads a word, a list of letters in `α`, from
  left to right. It begins in the state `M.start : σ`; reading letter `a` in state `s` moves it to
  `M.step s a`. `M.accepts` is the set of words on which it ends in a state of the set `M.accept`.
  `parity` reads Booleans, and its state is `true` exactly when it has read an odd number of `true`s
  (`xor s b` flips `s` when `b` is `true`). It accepts when it ends in `false`: an even number.
  Prove that `parity` accepts `[true, false, true]` and does not accept `[true]`.

GUIDE
  Entries R1–R7: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace E128

-- BEGIN SPEC
-- Letters and states are both `Bool`. State `true`: an odd number of `true`s has been read so far.
def parity : DFA Bool Bool where
  step s b := xor s b
  start := false
  accept := {false}
-- END SPEC

/- SKELETON · parity_accepts_two_trues
  1. "The word is accepted" → "the run ends in an accepting state":         R1
       parity.eval [true, false, true] ∈ parity.accept
  2. Everything is concrete, so let Lean compute the run:                   R2
-/
-- BEGIN SPEC
theorem parity_accepts_two_trues : [true, false, true] ∈ parity.accepts :=
-- END SPEC
  by
    rw [DFA.mem_accepts]
    rfl

/- SKELETON · parity_rejects_one_true
  1. Membership → the last state of the run, as before:                     R1
       parity.eval [true] ∉ parity.accept
  2. Run the automaton letter by letter, from the start state:              R3 → R4 → R5
       parity.step parity.start true ∉ parity.accept
  3. Put in the fields of `parity`:                                         R6
       (false ^^ true) ∉ {false}
  4. No names are left, only Booleans, so let Lean compute:                 R7
-/
-- BEGIN SPEC
theorem parity_rejects_one_true : [true] ∉ parity.accepts :=
-- END SPEC
  by
    rw [DFA.mem_accepts]
    rw [DFA.eval, DFA.evalFrom_cons, DFA.evalFrom_nil]
    simp only [parity]
    decide

end E128

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Run `parity` on paper. On `[true, false, true]` the states are false, true, true, false; on
    `[true]` they are false, true. In both proofs, first turn `∈ parity.accepts` into a statement
    about the last state (R1).
H2. `parity_accepts_two_trues`: after R1, `rfl` computes the run (R2).
    `parity_rejects_one_true`: `rfl` does not prove a `∉`. Unfold the run with `rw` (R3–R5), then
    `parity` with `simp only` (R6); what is left is a concrete statement about Booleans (R7).
H3. The run in the second proof: `rw [DFA.eval, DFA.evalFrom_cons, DFA.evalFrom_nil]`. Then
    `simp only [parity]` leaves `(false ^^ true) ∉ {false}`, which `decide` closes.
-/
