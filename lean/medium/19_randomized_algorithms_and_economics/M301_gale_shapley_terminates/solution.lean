/- M301 | Gale–Shapley terminates within n² proposals | 20 min | stable matching, state machine, structure, inductive relation, Relation.ReflTransGen, reachability, invariant, variant function, Nat.strong_induction_on, Finset.sum_update_of_mem, Function.update, cases, by_cases, omega, mathlib
GOAL
  `n` men and `n` women, both numbered by `Fin n`, rank each other (`Prefs n`). While some man is free
  (engaged to nobody) and has not yet asked every woman, such a man proposes to the next woman on his
  list. She accepts if she is free or ranks him better than her fiancé, whom she then leaves. Any such
  man may be the one to move, so many runs exist: `Step P s s'` is one proposal leading from state `s`
  to state `s'`, `Reachable P s` says that some run from the start ends in `s`, and `Stuck P s` says
  that no proposal is possible in `s`. `progress s` counts the proposals made so far, over all men.
  Prove: every step adds 1 to `progress`; `progress` never exceeds n² in a reachable state (so no run
  has more than n² steps); and some run reaches a stuck state, where the algorithm has stopped.
  These proofs use only the counters `next`. Who is free and whom a woman accepts (`Free`, `accepts`,
  `wrank`) decide whether the final matching is stable, which is the topic of H176, not of this problem.
BANNED: grind, try?

GUIDE
  Entries R1–R19: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M301

-- BEGIN SPEC
-- The preference lists of `n` men and `n` women, both numbered by `Fin n`; 0 is the best place.
-- `mpref m k` is the woman in place `k` on man `m`'s list.
-- `wrank w m` is the place of man `m` on woman `w`'s list.
structure Prefs (n : ℕ) where
  mpref : Fin n → (Fin n ≃ Fin n)
  wrank : Fin n → (Fin n ≃ Fin n)

-- `next m`: how many proposals man `m` has made. `fiance w`: the man woman `w` is engaged to.
structure State (n : ℕ) where
  next : Fin n → ℕ
  fiance : Fin n → Option (Fin n)

-- At the start nobody has proposed and nobody is engaged.
def init (n : ℕ) : State n := { next := fun _ => 0, fiance := fun _ => none }

-- Man `m` is free: no woman is engaged to him.
def Free {n : ℕ} (s : State n) (m : Fin n) : Prop := ∀ w, s.fiance w ≠ some m

-- Woman `w` accepts man `m`: she is free, or she ranks him better than her fiancé `m'`.
def accepts {n : ℕ} (P : Prefs n) (s : State n) (w m : Fin n) : Bool :=
  match s.fiance w with
  | none => true
  | some m' => decide (P.wrank w m < P.wrank w m')

-- `Step P s s'`: some free man `m` who has not yet asked everybody (`hk`) proposes to the next woman
-- on his list. His `next` goes up by one in any case; she becomes engaged to him if she accepts.
inductive Step {n : ℕ} (P : Prefs n) (s : State n) : State n → Prop
  | propose (m : Fin n) (hfree : Free s m) (hk : s.next m < n) :
      Step P s
        { next := Function.update s.next m (s.next m + 1)
          fiance :=
            if accepts P s (P.mpref m ⟨s.next m, hk⟩) m then
              Function.update s.fiance (P.mpref m ⟨s.next m, hk⟩) (some m)
            else s.fiance }

-- Some run of zero or more steps leads from the start to `s`.
def Reachable {n : ℕ} (P : Prefs n) (s : State n) : Prop :=
  Relation.ReflTransGen (Step P) (init n) s

-- No step is possible from `s`: the algorithm has stopped.
def Stuck {n : ℕ} (P : Prefs n) (s : State n) : Prop := ∀ s', ¬ Step P s s'
-- END SPEC

-- BEGIN SPEC
-- The total number of proposals made so far.
def progress {n : ℕ} (s : State n) : ℕ := ∑ m, s.next m
-- END SPEC

/- SKELETON · step_progress
  1. Take the step apart: a free man `m` proposed, with `hk : s.next m < n`; `s'` becomes the
     new state, written out                                                            R1
  2. Unfold `progress` on both sides                                                   R2
     Checkpoint: `∑ x, Function.update s.next m (s.next m + 1) x = ∑ m, s.next m + 1`
  3. Left side: split off the updated term, and write what is left as a sum over
     `Finset.univ.erase m`                                                             R3 → R4
  4. Right side: split off the same term                                               R5
     Checkpoint: `s.next m + 1 + ∑ x ∈ Finset.univ.erase m, s.next x =
                  s.next m + ∑ x ∈ Finset.univ.erase m, s.next x + 1`
  5. Close by arithmetic                                                               R6
-/
-- BEGIN SPEC
theorem step_progress {n : ℕ} (P : Prefs n) (s s' : State n) (h : Step P s s') :
    progress s' = progress s + 1 :=
-- END SPEC
  by
  cases h with
  | propose m hfree hk =>
    simp only [progress]
    rw [Finset.sum_update_of_mem (Finset.mem_univ m)]
    rw [Finset.sdiff_singleton_eq_erase]
    rw [← Finset.add_sum_erase Finset.univ s.next (Finset.mem_univ m)]
    omega

/- SKELETON · reach_bound
  1. First prove an invariant, a fact `hle` about each man separately: no man makes more than
     `n` proposals. By induction on the run `h`:                                       have, R7
     a. `refl`, the start: fix a man; he has made 0 proposals                          R8 → R9
     b. `tail`, one more step `hstep : Step P b✝ c✝` after a run to `b✝`, with
        `ih : ∀ (m : Fin n), b✝.next m ≤ n`: take the step apart, fix a man `i`,
        and evaluate the new counter at `i`                                            R1 → R8 → R10
        Checkpoint: `(if i = m then b✝.next m + 1 else b✝.next i) ≤ n`
     c. `i` is the man who proposed, or he is not                                      R11
        Checkpoint: two goals, `b✝.next m + 1 ≤ n` and `b✝.next i ≤ n`.
        The guard `hk : b✝.next m < n` gives the first, `ih` the second.
  2. Add the `n` bounds up, in a new fact `h1`                                         R12
  3. Evaluate the right side of `h1` to `n * n`; what remains is the goal, once
     `progress` is unfolded                                                            R13, R2
-/
-- BEGIN SPEC
theorem reach_bound {n : ℕ} (P : Prefs n) (s : State n) (h : Reachable P s) :
    progress s ≤ n * n :=
-- END SPEC
  by
  -- WHY: the sum alone is not inductive; the guard `next m < n` speaks about one man at a time.
  have hle : ∀ m, s.next m ≤ n := by
    induction h with
    | refl =>
      intro m
      exact Nat.zero_le n
    | tail _ hstep ih =>
      cases hstep with
      | propose m hfree hk =>
        intro i
        simp only [Function.update_apply]
        split_ifs with hi
        · exact hk
        · exact ih i
  have h1 := Finset.sum_le_card_nsmul Finset.univ s.next n (fun m _ => hle m)
  rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
  simp only [progress]
  exact h1

/- SKELETON · terminates
  The number of proposals still possible, `n * n - progress s`, drops at every step.
  1. State a stronger fact `key`, about every reachable state and not only the start: if
     `n * n - progress s = d`, then a reachable stuck state exists. Quantify over `d`
     first, then over `s`                                                              have
  2. Fix `d` only (not `s`), then prove `key` by strong induction on `d`               R8 → R14
     Checkpoint: `ih` holds for every `m < d` and every state `s`.
  3. Fix `s`, `hs : Reachable P s` and `hd`. Is `s` stuck?                             R8, R15
     a. Yes: `s` itself is the answer                                                  exact ⟨_, _, _⟩
     b. No: turn `¬ Stuck P s` into a possible step, and name it                       R16 → R17
        Checkpoint: `s' : State n`, `hstep : Step P s s'`
  4. `s'` is reachable too                                                             R18
  5. Its number is smaller: put `step_progress` for this step and `reach_bound` for `s'`
     in the context, then apply `ih` at the number of `s'`: give that number, the proof
     that it is smaller, `s'`, its run, and `rfl` for the equation `… = d`             have, R6, R19
  6. Back to the theorem: use `key` at the start state, a run of zero steps; the
     equation is `rfl` again                                                           R18, R19
-/
-- BEGIN SPEC
theorem terminates {n : ℕ} (P : Prefs n) : ∃ s, Reachable P s ∧ Stuck P s :=
-- END SPEC
  by
  have key : ∀ d s, Reachable P s → n * n - progress s = d → ∃ t, Reachable P t ∧ Stuck P t := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro s hs hd
      by_cases hst : Stuck P s
      · exact ⟨s, hs, hst⟩
      · simp only [Stuck] at hst
        push Not at hst
        obtain ⟨s', hstep⟩ := hst
        have hs' : Reachable P s' := hs.tail hstep
        have h1 := step_progress P s s' hstep
        -- WHY: subtraction on `ℕ` stops at 0, so "smaller" needs the bound for the new state `s'`.
        have h2 := reach_bound P s' hs'
        exact ih (n * n - progress s') (by omega) s' hs' rfl
  exact key _ (init n) .refl rfl

end M301

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. A step changes one counter by one, so compare the two sums term by term (R3, R5). For the bound,
    look at one man: why can he not make more than `n` proposals? For termination, find a natural
    number that gets smaller with every step.
H2. `step_progress`: `cases` (R1), unfold (R2), split the term of `m` off both sums (R3–R5), `omega`.
    `reach_bound`: prove `∀ m, s.next m ≤ n` by induction on the run (R7); in the `tail` case, R10 and
    R11 leave the guard and `ih`; then add up (R12, R13). `terminates`: strong induction (R14) on
    `n * n - progress s`, for all reachable `s` at once; a state that is not stuck has a step
    (R15–R17), and the step leads to a reachable state (R18) with a smaller number.
H3. `rw [Finset.sum_update_of_mem (Finset.mem_univ m)]`, and on the other side
    `rw [← Finset.add_sum_erase Finset.univ s.next (Finset.mem_univ m)]`.
    `have hle : ∀ m, s.next m ≤ n`, then `Finset.sum_le_card_nsmul Finset.univ s.next n (fun m _ => hle m)`.
    `have key : ∀ d s, Reachable P s → n * n - progress s = d → ∃ t, Reachable P t ∧ Stuck P t`, whose
    last line is `exact ih (n * n - progress s') (by omega) s' hs' rfl` with
    `step_progress P s s' hstep` and `reach_bound P s' hs'` in the context.
-/
