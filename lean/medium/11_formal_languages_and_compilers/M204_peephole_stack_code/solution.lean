/- M204 | Peephole optimisation of stack code is a refinement | 15-20 min | compiler correctness, refinement, fun_induction, Option, decide
GOAL
  Stack code is a list of instructions run front to back on a stack of integers, top of the stack
  first. `push n` puts `n` on the stack, `load x` puts the value of variable `x` there, and `add` and
  `mul` replace the top two values by their sum or product. `run c s st` runs the code `c` in state
  `s` (the values of the variables) from the stack `st`. It returns `some` final stack, or `none` when
  an `add` or `mul` finds fewer than two values (stack underflow).
  `peep` is a peephole optimiser: it rewrites short windows of neighbouring instructions. It computes
  the sum of two pushed constants, and it drops `push 0; add` and `push 1; mul`.
  Prove (1) refinement: whenever the original code succeeds, the optimised code succeeds with the same
  stack, and (2) that this cannot be strengthened to an equality: on some code, state and stack the two
  results differ.

BANNED: grind, try?

GUIDE
  Entries R1–R12: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/

namespace M204

-- BEGIN SPEC
/-- The value of every variable; variables are numbered. -/
abbrev State := Nat → Int

/-- Stack-machine instructions. -/
inductive Instr where
  | push (n : Int)
  | load (x : Nat)
  | add
  | mul
deriving DecidableEq

/-- Run code from the stack `st` (top first); `none` means stack underflow. -/
def run : List Instr → State → List Int → Option (List Int)
  | [], _, st => some st
  | .push n :: c, s, st => run c s (n :: st)
  | .load x :: c, s, st => run c s (s x :: st)
  | .add :: c, s, b :: a :: st => run c s ((a + b) :: st)
  | .mul :: c, s, b :: a :: st => run c s ((a * b) :: st)
  | _, _, _ => none

/-- One left-to-right pass; the first rule that matches is used. -/
def peep : List Instr → List Instr
  | .push a :: .push b :: .add :: c => .push (a + b) :: peep c
  | .push 0 :: .add :: c => peep c
  | .push 1 :: .mul :: c => peep c
  | i :: c => i :: peep c
  | [] => []
-- END SPEC

/- SKELETON · peep_refines
  1. Induct along `peep`, not along `c`, and let the stack vary: one goal
     per equation of `peep`, in order. Name the cases:                       R1, R2
  2. case1 (two pushes, then `add`): run both programs as far as they go,
     then use the IH. At which stack?                                        R3 → R9
     (Here, and wherever R3 is followed by R6 or R9, running first is only for
     readability: Lean unfolds `run` by itself. Before R7 and R8 it is needed.)
  3. case2 (`push 0; add`): `run` cannot do the `add` until it sees a value
     under the 0, so split on the shape of the stack:                        R4
       empty stack: what does the original code return? So `h` is absurd:    R3 → R6
       a value on top: run, clean up the arithmetic in `h`, use the IH:      R3 → R7 → R9
  4. case3 (`push 1; mul`): the same, with the other arithmetic lemma:       R4, R3 → R6, R3 → R8 → R9
  5. case4 (instruction kept): split on which instruction it is:             R10
       push, load: as step 2:                                                R3 → R9
       add, mul: `run` needs to see TWO values, so there are three shapes
       of stack, and `h` is absurd in two of them:                           R5, R3 → R6, R3 → R9
     The hypotheses saying that no earlier rule matched are not needed.
  6. case5 (empty code): the goal is `h`:                                    exact h
-/
-- BEGIN SPEC
theorem peep_refines (c : List Instr) (s : State) (st r : List Int)
    (h : run c s st = some r) : run (peep c) s st = some r :=
-- END SPEC
  by
    fun_induction peep c generalizing st with
    | case1 a b c ih =>
      simp only [run] at h ⊢
      exact ih _ h
    | case2 c ih =>
      -- WHY: on the empty stack the original underflows but `peep c` may not; only `h` rules it out.
      rcases st with _ | ⟨x, st⟩
      · simp only [run] at h
        cases h
      · simp only [run] at h
        rw [Int.add_zero] at h
        exact ih _ h
    | case3 c ih =>
      rcases st with _ | ⟨x, st⟩
      · simp only [run] at h
        cases h
      · simp only [run] at h
        rw [Int.mul_one] at h
        exact ih _ h
    | case4 i c h1 h2 h3 ih =>
      cases i with
      | push n =>
        simp only [run] at h ⊢
        exact ih _ h
      | load x =>
        simp only [run] at h ⊢
        exact ih _ h
      | add =>
        rcases st with _ | ⟨b, _ | ⟨a, st⟩⟩
        · simp only [run] at h
          cases h
        · simp only [run] at h
          cases h
        · simp only [run] at h ⊢
          exact ih _ h
      | mul =>
        rcases st with _ | ⟨b, _ | ⟨a, st⟩⟩
        · simp only [run] at h
          cases h
        · simp only [run] at h
          cases h
        · simp only [run] at h ⊢
          exact ih _ h
    | case5 => exact h

/- SKELETON · peep_not_exact
  1. Decide on a program, a state and a stack. Look back at peep_refines: in
     which goals was `h` absurd while `peep` had removed the failing instruction?
     Give the three values:                                                  R11
  2. With concrete values both runs compute, so the `≠` is decidable:        R12
-/
-- BEGIN SPEC
theorem peep_not_exact : ∃ c s st, run (peep c) s st ≠ run c s st :=
-- END SPEC
  ⟨[.push 0, .add], fun _ => 0, [], by decide⟩

end M204

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. `peep` looks at up to three instructions at once, so induction on `c` gives an IH about the wrong
    tail. Use the induction principle of `peep` itself (R1), and generalise the stack, because it has
    changed by the time the IH is used. For (2), think of code that needs a value that is not there.
H2. `fun_induction peep c generalizing st with | case1 a b c ih => … | case5 => …` (R2; case4 is
    `| case4 i c h1 h2 h3 ih`). Except in case5, every surviving goal ends with `exact ih _ h` (R9). In
    case2 and case3 split the stack with R4, and use `Int.add_zero` or `Int.mul_one` on `h` (R7, R8). In
    case4 use `cases i with` (R10), then R5 for `add` and `mul`. For (2), take code that `peep` deletes
    completely, on a stack where the original underflows.
H3. case2: after `rcases st with _ | ⟨x, st⟩`, running `h` gives `h : none = some r` for the empty stack
    and `h : run c s ((x + 0) :: st) = some r` for the other; `rw [Int.add_zero] at h` makes the second
    one fit the IH. case4, `add`: `rcases st with _ | ⟨b, _ | ⟨a, st⟩⟩`; the first two goals close like
    case2 on the empty stack, the third like case1. (2): the term has the shape
    `⟨code, state, stack, by decide⟩`; any state works, for example `fun _ => 0`.
-/
