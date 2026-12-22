/- M202 | Constant propagation through straight-line code | 15-20 min | constant propagation, dataflow invariant, induction generalizing, split, Option, by_cases
GOAL
  `exec p s` runs the program `p`, a list of assignments `x := a`, from the state `s` (one integer per variable).
  The compiler pass `cp env p` puts constants for the variables whose value it knows; `env` is its table of known
  values. Prove that the pass, started with an empty table, never changes the final state of a program.

GUIDE
  Entries R1–R17: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/

namespace M202

-- BEGIN SPEC
/-- A program state: variable `x` holds the integer `s x`. -/
abbrev State := Nat → Int

/-- Expressions: a constant, a variable, a sum, a product. -/
inductive AExp where
  | num (n : Int)
  | var (x : Nat)
  | plus (a b : AExp)
  | times (a b : AExp)

/-- The value of an expression in state `s`. -/
def aeval (s : State) : AExp → Int
  | .num n => n
  | .var x => s x
  | .plus a b => aeval s a + aeval s b
  | .times a b => aeval s a * aeval s b

/-- `s` with `x` now holding `v`. -/
def update (s : State) (x : Nat) (v : Int) : State := fun y => if y = x then v else s y

/-- Straight-line code: a list of assignments `x := a`, run front to back. -/
abbrev Prog := List (Nat × AExp)

/-- The state after running a program. -/
def exec : Prog → State → State
  | [], s => s
  | (x, a) :: p, s => exec p (update s x (aeval s a))

/-- What the compiler knows: `some n` is "this variable holds `n`", `none` is "not known". -/
abbrev AEnv := Nat → Option Int

/-- Replace known variables by their constants; add and multiply constants. -/
def simpA (env : AEnv) : AExp → AExp
  | .num n => .num n
  | .var x => match env x with
    | some n => .num n
    | none => .var x
  | .plus a b => match simpA env a, simpA env b with
    | .num m, .num n => .num (m + n)
    | a', b' => .plus a' b'
  | .times a b => match simpA env a, simpA env b with
    | .num m, .num n => .num (m * n)
    | a', b' => .times a' b'

/-- The value of an expression that is a constant already. -/
def constOf : AExp → Option Int
  | .num n => some n
  | _ => none

/-- `env` with the entry of `x` replaced by `o`. -/
def setEnv (env : AEnv) (x : Nat) (o : Option Int) : AEnv := fun y => if y = x then o else env y

/-- Constant propagation: simplify each right-hand side, then record what is now known about `x`. -/
def cp : AEnv → Prog → Prog
  | _, [] => []
  | env, (x, a) :: p => (x, simpA env a) :: cp (setEnv env x (constOf (simpA env a))) p

/-- `x0 := 2; x1 := x0 + 3; x0 := x5; x2 := x0 * x1` becomes `x0 := 2; x1 := 5; x0 := x5; x2 := x0 * 5`. -/
theorem cp_demo : cp (fun _ => none)
    [(0, .num 2), (1, .plus (.var 0) (.num 3)), (0, .var 5), (2, .times (.var 0) (.var 1))] =
    [(0, .num 2), (1, .num 5), (0, .var 5), (2, .times (.var 0) (.num 5))] := rfl
-- END SPEC

/-- The table is right about the state: every variable with an entry holds that number. -/
def Agree (env : AEnv) (s : State) : Prop := ∀ x n, env x = some n → s x = n

theorem simpA_sound {env : AEnv} {s : State} (h : Agree env s) (a : AExp) :
    aeval s (simpA env a) = aeval s a := by
  induction a with
  | num n => rfl
  | var x =>
    simp only [simpA]
    split
    · next n hn => exact (h x n hn).symm
    · rfl
  | plus a b iha ihb =>
    simp only [simpA, aeval]
    rw [← iha, ← ihb]
    split
    · next m n ha hb => rw [ha, hb]; rfl
    · rfl
  | times a b iha ihb =>
    simp only [simpA, aeval]
    rw [← iha, ← ihb]
    split
    · next m n ha hb => rw [ha, hb]; rfl
    · rfl

theorem agree_set {env : AEnv} {s : State} (h : Agree env s) (x : Nat) (a : AExp) :
    Agree (setEnv env x (constOf (simpA env a))) (update s x (aeval s a)) := by
  intro y n hy
  by_cases hyx : y = x
  · simp only [setEnv, update, if_pos hyx] at hy ⊢
    rw [← simpA_sound h a]
    unfold constOf at hy
    split at hy
    · next m hm => rw [hm]; exact Option.some.inj hy
    · contradiction
  · simp only [setEnv, update, if_neg hyx] at hy ⊢
    exact h y n hy

-- WHY: `env` and `s` are generalized because both change at every assignment.
theorem key (p : Prog) (env : AEnv) (s : State) (h : Agree env s) :
    exec (cp env p) s = exec p s := by
  induction p generalizing env s with
  | nil => rfl
  | cons xa p ih =>
    obtain ⟨x, a⟩ := xa
    simp only [cp, exec]
    rw [simpA_sound h a]
    exact ih _ _ (agree_set h x a)

/- SKELETON · cp_correct
  The statement is about the empty table. After one assignment `cp` goes on with another table, so an
  induction on this statement gets stuck (Traps). Write one definition and three lemmas of your own
  first, above this theorem and outside the spec regions; then the theorem is a few lines.
  1. Agree (env : AEnv) (s : State) : Prop
       The table is right about the state. Which entries of `env` make a claim about `s`, and which claim?
  2. simpA_sound : if `Agree env s`, what is the value in `s` of the simplified expression `simpA env a`?
     Induction on `a`:                                                          R1
       num:          both sides compute to the same number                      R2
       var:          unfold `simpA`, one goal per answer of `env x`:            R3, R4
                       a known variable: here you use `Agree`; the goal only
                         computes to its equation, and `exact` accepts that     R5
                       an unknown one: nothing was replaced                     R2
       plus, times (the same steps):  unfold `simpA` and `aeval`                R3
                     right side: values of `a`, `b` → values of the simplified `a`, `b`   R6
                     one goal per arm of the `match`:                           R7
                       two constants: put them in, then compute                 rw, R2
                       anything else: compute                                   R2
  3. agree_set : one assignment `x := a` keeps `Agree`. For which new table, and which new state?
       (Read both off the cons equations of `cp` and `exec`.)
     Open `Agree` for one variable `y` and one entry:                           R8
     Is `y` the assigned variable?                                              R9
       yes: evaluate the table (in the hypothesis) and the state (in the goal)  R10
            replace the value of `a` by the value of `simpA env a`              R6, with step 2
            open `constOf` in the hypothesis, one goal per arm:                 R12
              a constant: put it in; the entry is that constant                 rw, R13
              not a constant: there is no entry                                 R14
       no:  evaluate both; the old `Agree` answers                              R11, R5
  4. key : the statement of cp_correct for every table that is right about the start state.
     Induction on `p`. Which variables must change along the program?           R15
       nil:   both programs are empty                                           R2
       cons:  split the pair, unfold `cp` and `exec` once                       R16, R3
              both programs now store the same value in `x`                     rw, with step 2
              the induction hypothesis at the new table and the new state       R17, with step 3
  5. cp_correct: `key` at the empty table; why is that table right about `s`?   R17, R8, R14
-/
-- BEGIN SPEC
theorem cp_correct (p : Prog) (s : State) : exec (cp (fun _ => none) p) s = exec p s :=
-- END SPEC
  by
    apply key
    intro x n hn
    contradiction

end M202

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. `cp` replaces `x` by a constant because the table says so. When is that safe? Look for a relation between a
    table and a state that makes every replacement right, and that the empty table has with every state.
    Then prove the theorem for all tables and states in this relation, not only for the empty table (R15).
H2. The relation (`Agree`): whenever the table has an entry for a variable, the state holds that number there.
    A variable without an entry is not mentioned. Three lemmas, each with `Agree` as a hypothesis:
    simplifying an expression keeps its value (induction on the expression, R1–R7); one assignment leads to a
    table and a state that agree again (is `y` the assigned variable? R8–R14); the theorem for every agreeing
    pair (induction on the program, where table and state both change, R15–R17).
H3. `def Agree (env : AEnv) (s : State) : Prop := ∀ x n, env x = some n → s x = n`
    `simpA_sound (h : Agree env s) (a : AExp) : aeval s (simpA env a) = aeval s a`
       In `plus` and `times`, rewrite with `← iha, ← ihb` (R6), then `split` (R7).
    `agree_set (h : Agree env s) (x : Nat) (a : AExp) :
       Agree (setEnv env x (constOf (simpA env a))) (update s x (aeval s a))`
       In the case `y = x`, rewrite with `← simpA_sound h a` (R6), then open `constOf` in `hy` (R12).
    `key (p : Prog) (env : AEnv) (s : State) (h : Agree env s) : exec (cp env p) s = exec p s`
       `induction p generalizing env s`; in `cons`, `ih` needs `agree_set h x a` (R17).
-/
