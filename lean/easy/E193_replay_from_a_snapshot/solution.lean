/- E193 | Simulation as a pure function: restoring a snapshot and replaying | 2 min | simulation, determinism, replay, List.foldl, foldl_append, take_append_drop
GOAL
  A simulation is a pure function `step : S → I → S`: from the state `s : S` and one frame's input
  `i : I` it computes the next state `step s i`. `run step s xs` starts in `s` and feeds in the recorded
  inputs `xs`, one per frame. Prove that running `xs ++ ys` is running `xs` and then `ys`, and that saving
  the state after `k` frames (a snapshot), restoring it and replaying the remaining inputs ends in the
  same state as the full run.

GUIDE
  Entries R1–R4: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/

namespace E193

-- BEGIN SPEC
/-- The state after feeding the inputs `xs` to the simulation, in order, starting in state `s`. -/
def run {S I : Type} (step : S → I → S) (s : S) (xs : List I) : S :=
  xs.foldl step s
-- END SPEC

/- SKELETON · run_append
  1. Unfold `run` everywhere:                                               R1
       ⊢ List.foldl step s (xs ++ ys) = List.foldl step (List.foldl step s xs) ys
  2. Split the fold over `xs ++ ys` into two folds:                         R2
-/
-- BEGIN SPEC
theorem run_append {S I : Type} (step : S → I → S) (s : S) (xs ys : List I) :
    run step s (xs ++ ys) = run step (run step s xs) ys :=
-- END SPEC
  by
    unfold run
    rw [List.foldl_append]

/- SKELETON · restore_and_replay
  1. The left side is a run of a run. Merge the two with `run_append`, used
     right to left:                                                         R3
       ⊢ run step s (List.take k xs ++ List.drop k xs) = run step s xs
  2. Put the two pieces of the input list back together:                    R4
-/
-- BEGIN SPEC
/-- `run step s (xs.take k)` is the snapshot; `xs.drop k` are the inputs that remain after it. -/
theorem restore_and_replay {S I : Type} (step : S → I → S) (s : S) (xs : List I) (k : Nat) :
    run step (run step s (xs.take k)) (xs.drop k) = run step s xs :=
-- END SPEC
  by
    rw [← run_append]
    rw [List.take_append_drop]

end E193

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. `run` is only a name for `List.foldl`, so the first theorem is a fact about folds (R1, R2). The second
    needs no unfolding: the first theorem already says what a run of a run is.
H2. First theorem: the core library's `List.foldl_append` splits a fold over `++` (R2). Second theorem:
    `run_append` from right to left (R3) gives one run over `xs.take k ++ xs.drop k`, which is `xs` (R4).
H3. First: `unfold run`, then rewrite with `List.foldl_append`.
    Second: `rw [← run_append]`, then rewrite with `List.take_append_drop`.
-/
