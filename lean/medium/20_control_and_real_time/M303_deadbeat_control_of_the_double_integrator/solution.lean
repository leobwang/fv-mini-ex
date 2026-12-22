/- M303 | Deadbeat control of the double integrator | 15-20 min | Matrix, mulVec, dotProduct, state feedback, def hole, congrFun, linarith, mathlib
GOAL
  A double integrator is a cart on a line: its state is `x : Fin 2 → ℝ`, with position `x 0` and velocity `x 1`.
  In one time step it moves to `A x + u B`, where the real number `u` is the command: the position gains the velocity,
  and the velocity gains `u`. State feedback with gain vector `k : Fin 2 → ℝ` always commands `u = -(k · x)`
  (minus the dot product), and `cl k x` is the state one step later (`cl` for closed loop).
  A gain is deadbeat when two steps bring every state exactly to 0. Write a deadbeat gain `K`, prove that it is one,
  prove that no other gain is, and prove that no gain brings every state to 0 in a single step.

GUIDE
  Entries R1–R18: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each hole below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

open Matrix

namespace M303

-- BEGIN SPEC
/-- the cart without a command: position gains velocity, velocity stays -/
def A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]

/-- the command acts on the velocity only -/
def B : Fin 2 → ℝ := ![0, 1]

/-- one step of the closed loop: the plant `A x + u B` with `u = -(k · x)` -/
def cl (k x : Fin 2 → ℝ) : Fin 2 → ℝ := A *ᵥ x - (k ⬝ᵥ x) • B
-- END SPEC

/- SKELETON · K (definition body)
  1. On paper, take an unknown gain with entries `a`, `b`. Run two steps of
     `cl` from the state (1, 0), then two steps from (0, 1).
  2. Both results must be the zero vector. Look at the position first: each
     start gives one linear equation, and the two equations fix `a` and `b`.
  3. Write the vector with these entries:                                  R1
-/
-- BEGIN SPEC
/-- the deadbeat gain -/
def K : Fin 2 → ℝ :=
-- END SPEC
  ![1, 2]

/- SKELETON · deadbeat
  1. Vector equation → one goal per coordinate:                            R2 → R3
       x : Fin 2 → ℝ ⊢ cl K (cl K x) ((fun i => i) ⟨0, ⋯⟩) = 0 ((fun i => i) ⟨0, ⋯⟩)
     and the same with `1`.
  2. In both goals, evaluate with one `simp`. Name the four definitions
     `cl`, `A`, `B`, `K`, and the two names in R7:                         R4, R7–R10
     Each goal is now an equation in `x 0` and `x 1`, with the entries of
     your `K` as numbers in it.
  3. Finish the algebra:                                                   R11
     If this fails, look at what is left. An equation such as `x 1 = 0` is
     not true for every `x`: then the gain is wrong, not the proof.
-/
-- BEGIN SPEC
theorem deadbeat (x : Fin 2 → ℝ) : cl K (cl K x) = 0 :=
-- END SPEC
  by
    ext i
    fin_cases i
    -- WHY: with the entries of `K` filled in, each coordinate is a polynomial identity in `x 0`, `x 1`
    all_goals simp [cl, A, B, K, Matrix.vecHead, Matrix.vecTail]
    all_goals ring

/- SKELETON · deadbeat_unique
  1. Use `h` at the two starts you used on paper, and keep one coordinate
     of each result:                                                       R12 → R13, twice
       h0 : cl K' (cl K' ![1, 0]) … = 0 …
       h1 : cl K' (cl K' ![0, 1]) … = 0 …
     Of the two coordinates, one gives a linear equation in `K' 0`, `K' 1`,
     and the other multiplies unknowns: `K' 1 * K' 0` from one start, and
     `K' 1` times itself from the other. Keep the linear one.
  2. Evaluate `h0` and `h1`, with the `simp` list of `deadbeat` without `K`: R14 (R4, R7–R10)
  3. The goal, coordinate by coordinate:                                   R2 → R3
     Evaluate the entries of `K`:                                          R4, R10
     Each goal follows from `h0` or `h1`:                                  R15
-/
-- BEGIN SPEC
theorem deadbeat_unique (K' : Fin 2 → ℝ) (h : ∀ x, cl K' (cl K' x) = 0) : K' = K :=
-- END SPEC
  by
    -- WHY: coordinate 0, the position after two steps, is linear in `K'`. Coordinate 1 multiplies unknowns:
    -- `K' 1 * K' 0` at (1, 0), `K' 1 * (1 - K' 1)` at (0, 1), and `linarith` cannot use that
    have h0 := congrFun (h ![1, 0]) 0
    have h1 := congrFun (h ![0, 1]) 0
    -- WHY: the starts are vectors of numbers; without `vecHead`/`vecTail`, `simp` stops at `vecHead (vecHead ∘ …)`
    simp [cl, A, B, Matrix.vecHead, Matrix.vecTail] at h0 h1
    ext i
    fin_cases i
    all_goals simp [K]
    all_goals linarith

/- SKELETON · not_in_one_step
  1. Choose a state that no command can bring to 0 in one step. The command
     changes the velocity only, so look at the next POSITION:              R16
  2. Evaluate, with the `simp` list of step 2 in `deadbeat_unique`. For a
     good choice this closes the goal:                                     R4, R7–R10, R17
     If a condition on `K' 0`, `K' 1` is left, some gain does bring your
     state to 0: choose another one.
     The same by hand: assume the vector is 0, look at one coordinate:     R18 → R13 → R14
-/
-- BEGIN SPEC
theorem not_in_one_step (K' : Fin 2 → ℝ) : ∃ x, cl K' x ≠ 0 :=
-- END SPEC
  by
    -- WHY: the next position is `x 0 + x 1 = 1`, and no command reaches it in this step
    refine ⟨![0, 1], ?_⟩
    simp [cl, A, B, Matrix.vecHead, Matrix.vecTail]

end M303

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. For the gain `(a, b)` one step sends (position, velocity) = (p, v) to (p + v, v - (a p + b v)). Do this twice
    from (1, 0) and from (0, 1). The same two starts prove uniqueness (R12). For the last theorem, a state with
    nonzero velocity at position 0 is a good candidate.
H2. The next position is `p + v`, whatever the gain. So after two steps the position is
    `(p + v) + (v - (a p + b v))`. Set this to 0 at both starts and solve for `a` and `b`.
    In `deadbeat_unique`, take coordinate 0 (R13) at both starts; then R14, and R15 at the end.
H3. `K` is `![1, 2]`. The list: `simp [cl, A, B, K, Matrix.vecHead, Matrix.vecTail]`.
    deadbeat: `ext i; fin_cases i`, then this `simp` and `ring` on all goals.
    deadbeat_unique: `have h0 := congrFun (h ![1, 0]) 0`, the same with `![0, 1]` for `h1`, then `simp [...] at h0 h1`;
    each coordinate ends with `simp [K]` and `linarith`.
    not_in_one_step: `refine ⟨![0, 1], ?_⟩`, then the `simp` without `K`.
-/
