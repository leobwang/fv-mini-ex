/- M203 | Dead-code elimination, and why one pass is not enough | 15-20 min | compiler pass, program transformation, liveness, generalizing a lemma, List.filter, decide
GOAL
  `dce p L` deletes, in one pass, every dead assignment `x := a` of a program `p`: `x` is not live just
  after it (`live` over-approximates what can still affect the output variables `L`). Prove: it keeps the
  final values of `L` (`dce_sound`), and a second pass can delete more (`dce_not_idempotent`).

GUIDE
  Entries R1–R18: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/

namespace M203

-- BEGIN SPEC
/-- A state gives every variable (a number) its value. -/
abbrev State := Nat → Int

/-- Expressions: constants, variables, sums, products. -/
inductive AExp where
  | num (n : Int)
  | var (x : Nat)
  | plus (a b : AExp)
  | times (a b : AExp)
  deriving DecidableEq

/-- The value of an expression in state `s`. -/
def aeval (s : State) : AExp → Int
  | .num n => n
  | .var x => s x
  | .plus a b => aeval s a + aeval s b
  | .times a b => aeval s a * aeval s b

/-- `s` with variable `x` set to `v`. -/
def update (s : State) (x : Nat) (v : Int) : State := fun y => if y = x then v else s y

/-- Straight-line code: a list of assignments `x := a`, run front to back. -/
abbrev Prog := List (Nat × AExp)

/-- The final state after running a program from a given state. -/
def exec : Prog → State → State
  | [], s => s
  | (x, a) :: p, s => exec p (update s x (aeval s a))

/-- The variables occurring in an expression. -/
def fv : AExp → List Nat
  | .num _ => []
  | .var x => [x]
  | .plus a b => fv a ++ fv b
  | .times a b => fv a ++ fv b

/-- Backward liveness: a superset of the variables whose initial values can influence the
    variables in `L` after running `p` (`fv a` is added even when `x` is dead). -/
def live : Prog → List Nat → List Nat
  | [], L => L
  | (x, a) :: p, L => (live p L).filter (· ≠ x) ++ fv a

/-- One pass of dead-code elimination: keep `x := a` only if `x` is live just after it, where
    liveness is computed on the original program. -/
def dce : Prog → List Nat → Prog
  | [], _ => []
  | (x, a) :: p, L => if x ∈ live p L then (x, a) :: dce p L else dce p L

/-- With output `x0`, the program `x1 := x5 + 1; x2 := 7; x0 := x1 * x1` loses only `x2 := 7`. -/
theorem dce_demo :
    dce [(1, .plus (.var 5) (.num 1)), (2, .num 7), (0, .times (.var 1) (.var 1))] [0] =
    [(1, .plus (.var 5) (.num 1)), (0, .times (.var 1) (.var 1))] := rfl
-- END SPEC

/-- GIVEN, already proved (it is the milestone of M047): an expression has the same value in two
    states that agree on its variables. -/
theorem aeval_agree (a : AExp) (s1 s2 : State) (h : ∀ y ∈ fv a, s1 y = s2 y) :
    aeval s1 a = aeval s2 a := by
  induction a <;> simp_all [aeval, fv]

/-- The two runs may start in different states, as long as these agree on `live p L`. -/
theorem dce_agree (p : Prog) (L : List Nat) (s1 s2 : State)
    (h : ∀ z ∈ live p L, s1 z = s2 z) : ∀ y ∈ L, exec (dce p L) s1 y = exec p s2 y := by
  induction p generalizing s1 s2 with
  | nil => exact h
  | cons xa p ih =>
    obtain ⟨x, a⟩ := xa
    by_cases hx : x ∈ live p L
    · simp only [dce, if_pos hx]
      apply ih
      intro z hz
      by_cases hzx : z = x
      · subst hzx
        simp only [update, if_pos]
        exact aeval_agree a s1 s2 fun w hw => h w (by simp [live, hw])
      · simp only [update, if_neg hzx]
        exact h z (by simp [live, hz, hzx])
    · simp only [dce, if_neg hx]
      apply ih
      intro z hz
      -- WHY: only the run of `p` stores a value in `x`, and `x` is not live.
      have hzx : z ≠ x := fun e => hx (e ▸ hz)
      simp only [update, if_neg hzx]
      exact h z (by simp [live, hz, hzx])

/- SKELETON · dce_sound
  1. Your own lemma first, above this theorem and outside the spec regions:
       dce_agree : the same claim, but the two runs start in two states `s1` and `s2`
     It needs a hypothesis that relates `s1` and `s2`. To find it: when `x := a` has been deleted,
     only one of the two runs stores a value in `x`. On which variables must the states still agree?
     Proof: induction on `p`, for all pairs of states:                          R2
       nil:   the hypothesis is the goal, up to unfolding                       R3
       cons:  split the pair, then ask whether `x` is live after `x := a`:      R4, R5
         live: `dce` keeps `x := a`. Use the IH, then take one live `z`:        R6 → R8 → R9
           z = x:  both runs store the value of `a`; use `aeval_agree`          R5, R10 → R11 → R16
           z ≠ x:  neither run changes `z`; `z` was live before `x := a`        R12, R15 with R14
         not live: `dce` drops `x := a`. Use the IH, then take one live `z`:    R7 → R8 → R9
           hzx : `z` is not `x`, because `z` is live and `x` is not             R13
           the run that still has `x := a` does not change `z`                  R12, R15 with R14
  2. `dce_sound` is the lemma with the same state twice:                        R1
-/
-- BEGIN SPEC
theorem dce_sound (p : Prog) (L : List Nat) (s : State) :
    ∀ y ∈ L, exec (dce p L) s y = exec p s y :=
-- END SPEC
  dce_agree p L s s fun _ _ => rfl

/- SKELETON · dce_not_idempotent
  1. On paper: the second pass must delete an assignment that the first pass kept, so its target was
     live just after it in `p`, and is no longer live just after it in `dce p L`. (To test a target,
     apply `live` to the rest of the program after the assignment.) What made it live, and where did
     that go?
  2. Give your program and your list of outputs:                                R17
  3. What is left has no variables; let Lean compute both sides:                R18
-/
-- BEGIN SPEC
theorem dce_not_idempotent : ∃ p L, dce (dce p L) L ≠ dce p L :=
-- END SPEC
  ⟨[(1, .num 0), (2, .var 1)], [0], by decide⟩

end M203

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. (1) Direct induction on `dce_sound` gets stuck on a dropped assignment: the IH compares two runs
    from the same state, but there one run has stored a value in `x` and the other has not. The two
    states differ only at `x`, which is not live (R2, R8). (2) Liveness is computed before anything is
    deleted, so a dead assignment still keeps the variables that it reads alive.
H2. (1) The lemma is `dce_agree (p : Prog) (L : List Nat) (s1 s2 : State)
    (h : ∀ z ∈ live p L, s1 z = s2 z) : ∀ y ∈ L, exec (dce p L) s1 y = exec p s2 y`, by
    `induction p generalizing s1 s2` (R2), and in `cons` `by_cases hx : x ∈ live p L` (R5).
    (2) Two assignments are enough: the second is dead, and it is the only one that reads the
    target of the first.
H3. (1) In both cases: `simp only [dce, if_pos hx]` or `simp only [dce, if_neg hx]`, `apply ih`,
    `intro z hz` (R6–R9). Kept, `z = x`: `aeval_agree a s1 s2 fun w hw => h w (by simp [live, hw])`
    (R16). Dropped: `have hzx : z ≠ x := fun e => hx (e ▸ hz)` (R13). Every `z ≠ x` ends with
    `h z (by simp [live, hz, hzx])` (R15). Then `dce_sound` is `dce_agree p L s s fun _ _ => rfl` (R1).
    (2) `⟨[(1, .num 0), (2, …)], [0], by decide⟩`, where `…` reads variable 1 (R17, R18).
-/
