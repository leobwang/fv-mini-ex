/- H116 | Moore's partition refinement computes state equivalence | 1-1.5 h | DFA, Language, partition refinement, recursive relation, induction generalizing, Nat.le induction, pigeonhole, Finite.exists_ne_map_eq_of_infinite, mathlib
GOAL
  A DFA (deterministic finite automaton) `M` reads a word, a `List α`, letter by letter: `M.step s a` is the
  state after the letter `a` in state `s`, and `M.evalFrom s w` the state after the whole word `w`. States in
  `M.accept` are accepting. `M.acceptsFrom s` is the set of words that lead from `s` to an accepting state.
  Two states with `M.acceptsFrom s = M.acceptsFrom t` are equivalent: they can be merged. (A DFA is minimized this
  way, after its unreachable states are dropped.) But this compares two sets of words that may both be infinite.
  Moore's algorithm finds the equivalent states in rounds. At the start it separates the accepting states from
  the others. Each round then also separates two states if some letter leads them to states that are already
  separated.
  `E M k s t` says that `s` and `t` are not separated after `k` rounds. Prove:
  1. `E M k` relates two states exactly when no word of length at most `k` tells them apart.
  2. If one round changes nothing, the relation is already the equivalence of states.
  3. With finitely many states (`Finite σ`), some round changes nothing.
  4. So with finitely many states, some `E M k` is the equivalence of states.

GUIDE
  Entries R1–R26: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib.Computability.DFA
import Mathlib.Data.Finite.Prod
import Mathlib.Tactic

namespace H116

-- BEGIN SPEC
/-- `s` and `t` are not separated after `k` rounds: at the start, both are accepting or both are not;
one more round also asks that every letter `a` leads them to states that are not separated. -/
def E {α σ : Type} (M : DFA α σ) : ℕ → σ → σ → Prop
  | 0, s, t => s ∈ M.accept ↔ t ∈ M.accept
  | k + 1, s, t => E M k s t ∧ ∀ a, E M k (M.step s a) (M.step t a)
-- END SPEC

/- SKELETON · E_iff_words
  The rounds look at the first letter first, and so does a run. The statement ends in `:=`: start with `by`.
  1. Induction on `k`. After a letter you are in two other states, so `ih` must hold for them:  R1
     Checkpoint, case succ:
       ih : ∀ (s t : σ), E M k s t ↔ ∀ (w : List α), w.length ≤ k → (…)
     Split the `↔` in both cases; `intro` what stands before each `→`:                         R2, intro
  2. Case zero. →: split the word; the empty one is `h`, a longer one is impossible:           R6, R7, R8
               ←: use `h` for the only word there is:                                          R13, R14
  3. Case succ, →. Take `h` apart into two facts:                                              R3
       h0 : E M k s t,  hs : ∀ (a : α), E M k (M.step s a) (M.step t a)
     Split the word:                                                                           R6
       empty word    `ih` for `s` and `t`, with h0:                                            R11, R14, R7
       a :: w        take the first step out of both runs, and the 1 out of the length:        R9 twice, R10
                     Checkpoint: `⊢ M.evalFrom (M.step s a) w ∈ M.accept ↔ M.evalFrom (M.step t a) w ∈ M.accept`
                     Then `ih` for which two states, with which fact?                           R11
  4. Case succ, ←. The goal `E M (k + 1) s t` has two parts:                                   R5
       first part    turn it into words, then use `h` for shorter words:                       R12, R13
       second part   `intro` the letter first, then turn the goal into words:                  R12
                     Checkpoint: the goal of step 3, with `hw : w.length ≤ k`.
                     `h` starts in `s` and `t`. For which word does it say this?                R13, R10
                     Take the first step out of both runs in that fact:                        R9 `at`
-/
-- BEGIN SPEC
theorem E_iff_words {α σ : Type} (M : DFA α σ) (k : ℕ) (s t : σ) :
    E M k s t ↔ ∀ w, w.length ≤ k → (M.evalFrom s w ∈ M.accept ↔ M.evalFrom t w ∈ M.accept) :=
-- END SPEC
  by
    induction k generalizing s t with
    | zero =>
      constructor
      · intro h w hw
        cases w with
        | nil => exact h
        | cons a w => simp at hw
      · intro h
        exact h [] (Nat.zero_le 0)
    | succ k ih =>
      constructor
      · intro h w hw
        obtain ⟨h0, hs⟩ := h
        cases w with
        | nil => exact (ih s t).mp h0 [] (Nat.zero_le k)
        | cons a w =>
          rw [List.length_cons] at hw
          rw [DFA.evalFrom_cons, DFA.evalFrom_cons]
          exact (ih _ _).mp (hs a) w (by omega)
      · intro h
        refine ⟨?_, ?_⟩
        · rw [ih]
          intro w hw
          exact h w (by omega)
        · intro a
          rw [ih]
          intro w hw
          have h1 := h (a :: w) (by rw [List.length_cons]; omega)
          rw [DFA.evalFrom_cons, DFA.evalFrom_cons] at h1
          exact h1

/- SKELETON · E_anti   (milestone 1: used by `stable_iff_acceptsFrom` and by milestone 3)
  Separated states stay separated, so the relations can only shrink as the rounds go on.
  1. Induction on the proof `h` of `i ≤ j`:                                               R15
     Checkpoint, case step: `ih : E M m✝ s t → E M i s t, hE : E M m✝.succ s t ⊢ E M i s t`.
  2. Case refl is `hE`. Case step: which part of hE does ih want?                          R4
-/
-- MILESTONE (optional: change or delete)
theorem E_anti {α σ : Type} (M : DFA α σ) {i j : ℕ} (h : i ≤ j) {s t : σ} (hE : E M j s t) :
    E M i s t := by
  induction h with
  | refl => exact hE
  | step hm ih => exact ih hE.1

/- SKELETON · stable_run   (milestone 2: used by `stable_iff_acceptsFrom`)
  If round `k + 1` changes nothing, related states stay related along every run.
  1. Induction on `w`, for all states at once. `hE` must move along with the states:       R16
     Checkpoint, case cons:
       ih : ∀ {s t : σ}, E M k s t → E M k (M.evalFrom s w) (M.evalFrom t w),  hE : E M k s t
  2. Empty word: the runs do not move:                                                    R7
  3. Word `a :: w`: take the first step out of both runs:                                 R9, twice
     Checkpoint: `⊢ E M k (M.evalFrom (M.step s a) w) (M.evalFrom (M.step t a) w)`.
     Now `ih` needs that `M.step s a` and `M.step t a` are related after `k` rounds. `E M k s t` does
     not say that. Which statement about `s` and `t` does, and which hypothesis gives it?   R11, R4
-/
-- MILESTONE (optional: change or delete)
theorem stable_run {α σ : Type} (M : DFA α σ) {k : ℕ} (h : ∀ s t, E M (k + 1) s t ↔ E M k s t)
    (w : List α) {s t : σ} (hE : E M k s t) : E M k (M.evalFrom s w) (M.evalFrom t w) := by
  induction w generalizing s t with
  | nil => exact hE
  | cons a w ih =>
    rw [DFA.evalFrom_cons, DFA.evalFrom_cons]
    -- WHY: only round `k + 1` speaks about the next states; `h` lifts `hE` to it.
    have h' : E M (k + 1) s t := (h s t).mpr hE
    exact ih (h'.2 a)

/- SKELETON · stable_iff_acceptsFrom
  1. Split the `↔`:                                                                       R2
  2. Direction →. The goal is an equation of languages; go to one word `w`, then to states: R17, R18 twice
     Checkpoint: `hE : E M k s t ⊢ M.evalFrom s w ∈ M.accept ↔ M.evalFrom t w ∈ M.accept`.
     `w` can be longer than `k`, so the first theorem does not help. Milestone 2 does:
       hk : E M k (M.evalFrom s w) (M.evalFrom t w)
     The goal is `E M 0` of these two states, by definition. Go down to round 0:            milestone 1, R14, R7
  3. Direction ←. Here the first theorem helps: turn the goal into words:                 rw, intro
     Go back from states to languages, then use the equation:                              R19 twice, rw [heq]
-/
-- BEGIN SPEC
theorem stable_iff_acceptsFrom {α σ : Type} (M : DFA α σ) {k : ℕ}
    (h : ∀ s t, E M (k + 1) s t ↔ E M k s t) (s t : σ) :
    E M k s t ↔ M.acceptsFrom s = M.acceptsFrom t :=
-- END SPEC
  by
    constructor
    · intro hE
      ext w
      rw [DFA.mem_acceptsFrom, DFA.mem_acceptsFrom]
      have hk : E M k (M.evalFrom s w) (M.evalFrom t w) := stable_run M h w hE
      exact E_anti M (Nat.zero_le k) hk
    · intro heq
      rw [E_iff_words]
      intro w hw
      rw [← DFA.mem_acceptsFrom, ← DFA.mem_acceptsFrom, heq]

/- SKELETON · stable_of_eq   (milestone 3: used by `stabilizes`)
  If rounds `i` and `j` give the same relation, everything between them is the same too. Round `i + 1` is
  between them.
  1. Split the `↔`:                                                                       R2
  2. Direction → holds in every round:                                                    R4
  3. Direction ←. Move `h` to the other end of the range with heq:                        R20
     Checkpoint: `h : E M j s t ⊢ E M (i + 1) s t`.
     Then come back down to `i + 1`. Why is `i + 1 ≤ j`?                                   milestone 1, R21
-/
-- MILESTONE (optional: change or delete)
theorem stable_of_eq {α σ : Type} (M : DFA α σ) {i j : ℕ} (hij : i < j) (heq : E M i = E M j)
    (s t : σ) : E M (i + 1) s t ↔ E M i s t := by
  constructor
  · intro h
    exact h.1
  · intro h
    rw [heq] at h
    exact E_anti M hij h

/- SKELETON · pigeonhole   (milestone 4: used by `stabilizes`)
  `E M` is a function: it sends a round, a number in `ℕ`, to a relation in `σ → σ → Prop`. On a finite type
  `σ` there are only finitely many relations. Lean finds that by itself.
  1. Two different rounds with the same relation:                                         R22
     Checkpoint: `hne : i ≠ j, heq : E M i = E M j ⊢ ∃ i j, i < j ∧ E M i = E M j`.
  2. Which one is earlier? In the second case, give them in the other order:               R23, R24
-/
-- MILESTONE (optional: change or delete)
theorem pigeonhole {α σ : Type} [Finite σ] (M : DFA α σ) : ∃ i j, i < j ∧ E M i = E M j := by
  obtain ⟨i, j, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite (E M)
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact ⟨i, j, h, heq⟩
  · exact ⟨j, i, h, heq.symm⟩

/- SKELETON · stabilizes
  1. Two rounds with the same relation, from milestone 4:                                  R25
  2. Which of them changes nothing? Give it, with milestone 3 as the proof. The goal then asks for all
     `s` and `t`:                                                                          R24, R26
-/
-- BEGIN SPEC
theorem stabilizes {α σ : Type} [Finite σ] (M : DFA α σ) :
    ∃ k, ∀ s t, E M (k + 1) s t ↔ E M k s t :=
-- END SPEC
  by
    obtain ⟨i, j, hij, heq⟩ := pigeonhole M
    exact ⟨i, stable_of_eq M hij heq⟩

/- SKELETON · moore_correct
  Combine the two theorems above: take the round from one and give it to the other:        R25, R24, R26
-/
-- BEGIN SPEC
theorem moore_correct {α σ : Type} [Finite σ] (M : DFA α σ) :
    ∃ k, ∀ s t, E M k s t ↔ M.acceptsFrom s = M.acceptsFrom t :=
-- END SPEC
  by
    obtain ⟨k, h⟩ := stabilizes M
    exact ⟨k, stable_iff_acceptsFrom M h⟩

end H116

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. `E_iff_words`: a word of length at most `k + 1` is empty, or a letter and a word of length at most `k`.
    That is how `E M (k + 1)` is built, so this is one induction on `k` for all pairs of states (R1).
    `stable_iff_acceptsFrom`: if a round changes nothing, being related survives every letter, so it
    survives every word. `stabilizes`: the relations only shrink, and there are finitely many of them, so
    one comes back; between two equal ones nothing can have changed.
H2. `E_iff_words`: `induction k generalizing s t with` (R1). In case succ →, for `a :: w`, use `ih` at
    `M.step s a` and `M.step t a` with `hs a` (R11). In ←, the word is `a :: w`, of length `w.length + 1` (R13).
    `E_anti`: `induction h with` (R15); `ih` wants `hE.1`.
    `stable_run`: `(h s t).mpr hE : E M (k + 1) s t` (R11); its second part, at `a`, is what `ih` needs (R4).
    `stable_iff_acceptsFrom`: → `stable_run M h w hE`, then `E_anti` with `Nat.zero_le k` (R14);
    ← `rw [E_iff_words]`, then `rw [← DFA.mem_acceptsFrom]` twice (R19).
    `stable_of_eq`: `rw [heq] at h` (R20), and `hij : i < j` is the proof of `i + 1 ≤ j` (R21).
    `pigeonhole`: `Finite.exists_ne_map_eq_of_infinite (E M)` (R22), `Nat.lt_or_gt_of_ne` (R23).
H3. `E_iff_words`, case succ: → ends with `exact (ih _ _).mp (hs a) w (by omega)`, after
    `rw [List.length_cons] at hw`. ← second part: `intro a; rw [ih]; intro w hw`, then
    `have h1 := h (a :: w) (by rw [List.length_cons]; omega)` and
    `rw [DFA.evalFrom_cons, DFA.evalFrom_cons] at h1`.
    `stable_run`, case cons, after the `rw`: `have h' : E M (k + 1) s t := (h s t).mpr hE`, then
    `exact ih (h'.2 a)`.
    `stable_iff_acceptsFrom`, →: `exact E_anti M (Nat.zero_le k) hk`.
    `stable_of_eq`, ←: `exact E_anti M hij h`. `pigeonhole`, second case: `exact ⟨j, i, h, heq.symm⟩`.
    `stabilizes`: `exact ⟨i, stable_of_eq M hij heq⟩`, without `s` and `t` (R26).
-/
