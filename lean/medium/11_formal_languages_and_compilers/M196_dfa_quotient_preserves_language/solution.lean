/- M196 | Quotienting a DFA by a congruence preserves its language | 15-20 min | DFA, Language, Setoid, Quotient, Quotient.map, Quotient.exact, list induction, mathlib
GOAL
  A DFA (deterministic finite automaton) `M` reads a word, a `List α`, letter by letter: `M.step s a` is
  the state after reading the letter `a` in state `s`. `M` accepts the word if the run from `M.start`
  ends in a state of `M.accept`. Let `r` be an equivalence relation on the states that is a congruence:
  related states step to related states (`hstep`). `quot M r hstep` is the DFA whose states are the
  classes `⟦s⟧` of `r` (`⟦s⟧` is the set of states related to `s`, as one object).
  1. If related states are also both accepting or both not (`hacc`), prove that `quot M r hstep` accepts
     the same words as `M`.
  2. `sameFuture M` relates two states when the same words lead from them to acceptance. Prove that it
     satisfies both conditions, so by part 1 states with the same future can be merged. (A DFA is
     minimized this way, after its unreachable states are dropped.)

GUIDE
  Entries R1–R15: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib.Computability.DFA
import Mathlib.Tactic

namespace M196

-- BEGIN SPEC
/-- `M` with related states merged: a state is a class of `r`, and it accepts if some member does. -/
def quot {α σ : Type} (M : DFA α σ) (r : Setoid σ)
    (hstep : ∀ s t a, r s t → r (M.step s a) (M.step t a)) : DFA α (Quotient r) where
  step q a := Quotient.map (fun s => M.step s a) (fun s t h => hstep s t a h) q
  start := ⟦M.start⟧
  accept := {q | ∃ s ∈ M.accept, ⟦s⟧ = q}

/-- Related: the same words lead from `s` and from `t` to acceptance (`acceptsFrom s`: those words). -/
def sameFuture {α σ : Type} (M : DFA α σ) : Setoid σ where
  r s t := M.acceptsFrom s = M.acceptsFrom t
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩
-- END SPEC

/- SKELETON · quot_accepts
  1. Before touching the languages, compare runs of the two automata, with `have`:
       key : for EVERY word `w` and EVERY state `s`: which class does `quot M r hstep` reach from
             the class of `s`, in terms of the state that `M` reaches from `s`?
     a. Introduce the word only, then induction on it:                        R1
     b. Empty word: neither run moves:                                        R2, twice
     c. Word `a :: w`. Take the first step out of both runs:                  R3, twice
          hs : one step of `quot M r hstep` from a class, as a class          R4
        then rw [hs], and the induction hypothesis at the NEXT state of `M`   (W1)
  2. Equality of languages → an `↔` for one word `w`:                         R5
  3. Membership in both languages → statements about the last states:         R6, twice
     (Step 4 needs the first R6. The second only makes the goal readable: Lean accepts the proof
     without it.)
  4. hq : `key` for the run from the start state, stated with `eval`:         R7, rw [hq]
  5. Two implications:                                                        R8
     → : the class of `M.eval w` accepts because of some member `s`:          R9
         `s` need not be `M.eval w`, but it is related to it:                 R10
         move acceptance from `s` to `M.eval w`: which hypothesis does that?  R11
     ← : you choose the member:                                               R12
-/
-- BEGIN SPEC
theorem quot_accepts {α σ : Type} (M : DFA α σ) (r : Setoid σ)
    (hstep : ∀ s t a, r s t → r (M.step s a) (M.step t a))
    (hacc : ∀ s t, r s t → (s ∈ M.accept ↔ t ∈ M.accept)) :
    (quot M r hstep).accepts = M.accepts :=
-- END SPEC
  by
    have key : ∀ (w : List α) (s : σ), (quot M r hstep).evalFrom ⟦s⟧ w = ⟦M.evalFrom s w⟧ := by
      intro w
      induction w with
      | nil => intro s; rw [DFA.evalFrom_nil, DFA.evalFrom_nil]
      | cons a w ih =>
        intro s
        have hs : (quot M r hstep).step ⟦s⟧ a = ⟦M.step s a⟧ := rfl
        rw [DFA.evalFrom_cons, DFA.evalFrom_cons, hs, ih]
    ext w
    rw [DFA.mem_accepts, DFA.mem_accepts]
    have hq : (quot M r hstep).eval w = ⟦M.eval w⟧ := key w M.start
    rw [hq]
    constructor
    · intro h
      obtain ⟨s, hs, hsw⟩ := h
      -- WHY: `s` is only some member of the class; `hacc` is what carries acceptance to `M.eval w`.
      exact (hacc _ _ (Quotient.exact hsw)).mp hs
    · intro h
      exact ⟨M.eval w, h, rfl⟩

/- SKELETON · sameFuture_congruence
  1. Split the `∧`; `intro` the states, the letter and the hypothesis `h`:    constructor, intro
  2. First goal (steps):
     a. Restate `h` as an equation of two languages:                          R13
     b. The goal is an equation of languages too: take one word `w`:          R5
     c. Say what both memberships mean for runs:                              R15, twice
     d. hw : use `h` for ONE word. Which word, read from `s`, first moves to
             `M.step s a` and then reads `w`?                                 R14
     e. Rewrite hw until it is the goal:                                      R15, R3 at hw (W4)
     Steps a, c and e only make definitions visible: with the right word in d, Lean accepts the
     proof without them.
  3. Second goal (acceptance): again `h` for one word. Which word leads from
     `s` to `s` itself?                                                       R13, R14, then R15, R2
     Again only R14 is needed; R13, R15 and R2 make definitions visible.
-/
-- BEGIN SPEC
theorem sameFuture_congruence {α σ : Type} (M : DFA α σ) :
    (∀ s t a, sameFuture M s t → sameFuture M (M.step s a) (M.step t a)) ∧
      (∀ s t, sameFuture M s t → (s ∈ M.accept ↔ t ∈ M.accept)) :=
-- END SPEC
  by
    constructor
    · intro s t a h
      change M.acceptsFrom s = M.acceptsFrom t at h
      ext w
      rw [DFA.mem_acceptsFrom, DFA.mem_acceptsFrom]
      have hw : a :: w ∈ M.acceptsFrom s ↔ a :: w ∈ M.acceptsFrom t := by rw [h]
      rw [DFA.mem_acceptsFrom, DFA.mem_acceptsFrom, DFA.evalFrom_cons, DFA.evalFrom_cons] at hw
      exact hw
    · intro s t h
      change M.acceptsFrom s = M.acceptsFrom t at h
      have h0 : [] ∈ M.acceptsFrom s ↔ [] ∈ M.acceptsFrom t := by rw [h]
      rw [DFA.mem_acceptsFrom, DFA.mem_acceptsFrom, DFA.evalFrom_nil, DFA.evalFrom_nil] at h0
      exact h0

end M196

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Part 1: merging states does not disturb a run. Reading a word and then taking the class gives the
    same as taking the class and then reading the word. After one letter the run is in a new state, so
    say this for every starting state (W2). Part 2: an equation of languages gives one `↔` for each word
    (R14); the whole proof is the choice of the word.
H2. `key : ∀ (w : List α) (s : σ), (quot M r hstep).evalFrom ⟦s⟧ w = ⟦M.evalFrom s w⟧`, by R1.
    In the case `a :: w`: `hs : (quot M r hstep).step ⟦s⟧ a = ⟦M.step s a⟧` (R4).
    For step 4: `hq : (quot M r hstep).eval w = ⟦M.eval w⟧` (R7). In the direction →, `Quotient.exact`
    (R10) relates `s` to `M.eval w`, and `hacc` carries acceptance across.
    Part 2: the word is `a :: w` for the steps (`DFA.evalFrom_cons`, R3) and `[]` for the acceptance.
H3. Case `a :: w` of key: `intro s; rw [DFA.evalFrom_cons, DFA.evalFrom_cons, hs, ih]`. `hq` is
    `key w M.start`. Direction →: `obtain ⟨s, hs, hsw⟩ := h`, then
    `exact (hacc _ _ (Quotient.exact hsw)).mp hs`; direction ←: `exact ⟨M.eval w, h, rfl⟩`.
    Part 2: `have hw : a :: w ∈ M.acceptsFrom s ↔ a :: w ∈ M.acceptsFrom t := by rw [h]`, then
    `rw [DFA.mem_acceptsFrom, DFA.mem_acceptsFrom, DFA.evalFrom_cons, DFA.evalFrom_cons] at hw`.
-/
