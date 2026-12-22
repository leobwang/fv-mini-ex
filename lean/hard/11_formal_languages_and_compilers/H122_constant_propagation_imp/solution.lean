/- H122 | Constant propagation for IMP with loops | 1-1.5 h | constant propagation, IMP, big-step semantics, induction on a derivation, dataflow invariant, frame lemma
GOAL
  IMP is a small language: assignments `x := a`, sequences, `if` and `while`. A state gives every variable an
  integer, and `BigStep c s t` says that the command `c`, started in the state `s`, ends in the state `t`.
  Constant propagation computes at compile time what it can: after `x0 := 2` it turns `x1 := x0 + 3` into
  `x1 := 5`. The pass `cpc env c` returns the new command and a new table. The table `env` holds what is known
  before `c`: `env x = some n` means "`x` holds `n`", `none` means "not known". After an `if`, it keeps the entries
  on which both branches agree. A loop body runs many times, so before a loop the pass erases the entry
  of every variable that the body assigns.
  Prove the pass correct for every run that ends: if the table is right about the start state (`Agree env s`),
  then the new command also runs from `s` to `t`, and the new table is right about `t`.
  (The empty table is right about every state, so the pass may always start with it.)
BANNED: grind, try?, simp_all

GUIDE
  Entries R1–R28: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/

namespace H122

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

/-- Conditions: true, false, `a ≤ b`, negation, conjunction. -/
inductive BExp where
  | tt
  | ff
  | le (a b : AExp)
  | not (b : BExp)
  | and (b1 b2 : BExp)

/-- The truth value of a condition in state `s`. -/
def beval (s : State) : BExp → Bool
  | .tt => true
  | .ff => false
  | .le a b => decide (aeval s a ≤ aeval s b)
  | .not b => !beval s b
  | .and b1 b2 => beval s b1 && beval s b2

/-- Commands: do nothing, `x := a`, `c1; c2`, `if b then c1 else c2`, `while b do c`. -/
inductive Com where
  | skip
  | assign (x : Nat) (a : AExp)
  | seq (c1 c2 : Com)
  | ite (b : BExp) (c1 c2 : Com)
  | while (b : BExp) (c : Com)

/-- `s` with `x` now holding `v`. -/
def update (s : State) (x : Nat) (v : Int) : State := fun y => if y = x then v else s y

/-- `BigStep c s t`: the command `c`, started in `s`, ends in `t`. A run that never ends has no `t`. -/
inductive BigStep : Com → State → State → Prop
  | skip {s : State} : BigStep .skip s s
  | assign {s : State} {x : Nat} {a : AExp} : BigStep (.assign x a) s (update s x (aeval s a))
  | seq {c1 c2 : Com} {s s' s'' : State} :
      BigStep c1 s s' → BigStep c2 s' s'' → BigStep (.seq c1 c2) s s''
  | iteT {b : BExp} {c1 c2 : Com} {s s' : State} :
      beval s b = true → BigStep c1 s s' → BigStep (.ite b c1 c2) s s'
  | iteF {b : BExp} {c1 c2 : Com} {s s' : State} :
      beval s b = false → BigStep c2 s s' → BigStep (.ite b c1 c2) s s'
  | whileF {b : BExp} {c : Com} {s : State} :
      beval s b = false → BigStep (.while b c) s s
  | whileT {b : BExp} {c : Com} {s s' s'' : State} :
      beval s b = true → BigStep c s s' → BigStep (.while b c) s' s'' → BigStep (.while b c) s s''

/-- What the compiler knows: `some n` is "this variable holds `n`", `none` is "not known". -/
abbrev AEnv := Nat → Option Int

/-- The table is right about the state: every variable with an entry holds that number. -/
def Agree (env : AEnv) (s : State) : Prop := ∀ x n, env x = some n → s x = n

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

/-- Simplify the expressions in a condition; compare constants. -/
def simpB (env : AEnv) : BExp → BExp
  | .tt => .tt
  | .ff => .ff
  | .le a b => match simpA env a, simpA env b with
    | .num m, .num n => if m ≤ n then .tt else .ff
    | a', b' => .le a' b'
  | .not b => .not (simpB env b)
  | .and b1 b2 => .and (simpB env b1) (simpB env b2)

/-- The value of an expression that is a constant already. -/
def constOf : AExp → Option Int
  | .num n => some n
  | _ => none

/-- `env` with the entry of `x` replaced by `o`. -/
def setEnv (env : AEnv) (x : Nat) (o : Option Int) : AEnv := fun y => if y = x then o else env y

/-- The variables that `c` assigns somewhere. -/
def assigned : Com → List Nat
  | .skip => []
  | .assign x _ => [x]
  | .seq c1 c2 => assigned c1 ++ assigned c2
  | .ite _ c1 c2 => assigned c1 ++ assigned c2
  | .while _ c => assigned c

/-- `env` without the entries of the variables in `xs`. -/
def kill (xs : List Nat) (env : AEnv) : AEnv := fun x => if x ∈ xs then none else env x

/-- The entries on which both tables agree. -/
def join (e1 e2 : AEnv) : AEnv := fun x => if e1 x = e2 x then e1 x else none

/-- Constant propagation: the new command, and the table that is known after it. -/
def cpc : AEnv → Com → Com × AEnv
  | env, .skip => (.skip, env)
  | env, .assign x a => (.assign x (simpA env a), setEnv env x (constOf (simpA env a)))
  | env, .seq c1 c2 =>
    (.seq (cpc env c1).1 (cpc (cpc env c1).2 c2).1, (cpc (cpc env c1).2 c2).2)
  | env, .ite b c1 c2 =>
    (.ite (simpB env b) (cpc env c1).1 (cpc env c2).1, join (cpc env c1).2 (cpc env c2).2)
  | env, .while b c =>
    (.while (simpB (kill (assigned c) env) b) (cpc (kill (assigned c) env) c).1,
      kill (assigned c) env)

/-- `x0 := 2; while x1 ≤ x0 + 3 do x1 := x1 + x0; x2 := x0` becomes
`x0 := 2; while x1 ≤ 5 do x1 := x1 + 2; x2 := 2`: the loop assigns `x1`, so only `x0` stays known. -/
theorem cpc_demo : (cpc (fun _ => none) (.seq (.assign 0 (.num 2)) (.seq
      (.while (.le (.var 1) (.plus (.var 0) (.num 3))) (.assign 1 (.plus (.var 1) (.var 0))))
      (.assign 2 (.var 0))))).1 =
    .seq (.assign 0 (.num 2)) (.seq
      (.while (.le (.var 1) (.num 5)) (.assign 1 (.plus (.var 1) (.num 2))))
      (.assign 2 (.num 2))) := rfl
-- END SPEC

/- SKELETON · simp_sound   (milestone 1: used by milestone 2 and by every case of `cpc_sound` with an expression)
  Simplifying does not change a value, in a state that the table is right about.
  1. Prove the half about expressions first and give it a name, `hA`; the conditions need it.   have, R25
     Induction on `a`:                                                          R1
       num:          both sides compute to the same number                      R2
       var:          unfold `simpA`, one goal per answer of `env x`:            R3, R4
                       a known variable: this is where you use `Agree`          R5
                       an unknown one: nothing was replaced                     R2
       plus, times:  unfold `simpA` and `aeval`                                 R3
                     right side: values of `a`, `b` → values of the simplified `a`, `b`   R6
                     one goal per arm of the `match`:                           R7
                       two constants: put them in, then compute                 rw, R2
                       anything else: compute                                   R2
  2. The half about conditions. Induction on `b`:                               R1
       tt, ff:       compute                                                    R2
       le:           as `plus`, but the arm with two constants has an `if` left:   R3, R6, R7, rw
                       R3 with `aeval` makes the goal easier to read (optional).
                       Checkpoint: `⊢ beval s (if m ≤ n then BExp.tt else BExp.ff) = decide (m ≤ n)`
                       one goal per branch, each closed by one lemma:           R8, R9
                       The left sides are `beval s BExp.tt` and `beval s BExp.ff`. They compute to
                       `true` and `false`, so the lemmas of R9 fit without another step.
       not, and:     unfold, then use the induction hypotheses                  R3, rw
-/
-- MILESTONE (optional: change or delete)
theorem simp_sound {env : AEnv} {s : State} (h : Agree env s) :
    (∀ a, aeval s (simpA env a) = aeval s a) ∧ (∀ b, beval s (simpB env b) = beval s b) := by
  have hA : ∀ a, aeval s (simpA env a) = aeval s a := by
    intro a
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
  refine ⟨hA, ?_⟩
  intro b
  induction b with
  | tt => rfl
  | ff => rfl
  | le a b =>
    simp only [simpB, beval]
    rw [← hA a, ← hA b]
    split
    · next m n ha hb =>
      rw [ha, hb]
      simp only [aeval]
      split
      · next hmn => exact (decide_eq_true hmn).symm
      · next hmn => exact (decide_eq_false hmn).symm
    · rfl
  | not b ih =>
    simp only [simpB, beval]
    rw [ih]
  | and b1 b2 ih1 ih2 =>
    simp only [simpB, beval]
    rw [ih1, ih2]

/- SKELETON · agree_set   (milestone 2: used by case assign of `cpc_sound`)
  One assignment `x := a` keeps the table right.
  1. Open `Agree` for one variable `y` and one entry:                           R10
  2. Is `y` the assigned variable?                                              R11
       yes: evaluate the table (in the hypothesis) and the state (in the goal)  R12
            replace the value of `a` by the value of `simpA env a`              R6, with milestone 1 (R25)
            Checkpoint: `hy : constOf (simpA env a) = some n ⊢ aeval s (simpA env a) = n`
            open `constOf` in the hypothesis, one goal per arm:                 R14
              a constant: the entry is that constant                            rw, R15
              not a constant: there is no entry                                 R16
       no:  evaluate both; the old `Agree` answers                              R13, R5
-/
-- MILESTONE (optional: change or delete)
theorem agree_set {env : AEnv} {s : State} (h : Agree env s) (x : Nat) (a : AExp) :
    Agree (setEnv env x (constOf (simpA env a))) (update s x (aeval s a)) := by
  intro y n hy
  by_cases hyx : y = x
  · simp only [setEnv, update, if_pos hyx] at hy ⊢
    rw [← (simp_sound h).1 a]
    unfold constOf at hy
    split at hy
    · next m hm => rw [hm]; exact Option.some.inj hy
    · contradiction
  · simp only [setEnv, update, if_neg hyx] at hy ⊢
    exact h y n hy

/- SKELETON · frame   (milestone 3: used by the loop case of `cpc_sound`)
  A run leaves every variable alone that its command does not assign.
  1. Induction on the run `h`, not on `c`: one case per rule. Then `intro` the variable and `hx`:   R17
  2. skip, whileF:   the state is the same                                      R2
     assign:         what does `hx` say about the assigned variable?            R19
                     then evaluate `update`                                     R13
     seq:            split `hx` into two facts                                  R18
                       Checkpoint: `hx : ¬x ∈ assigned c1✝ ∧ ¬x ∈ assigned c2✝`
                     go from the end state to the middle one, then to the start one   R20
     iteT, iteF:     split `hx`; which half does `ih` need?                     R18, R5
     whileT:         two runs again. `hx` fits both hypotheses as it is, because
                     `assigned (.while b c)` computes to `assigned c`           R20
-/
-- MILESTONE (optional: change or delete)
theorem frame {c : Com} {s t : State} (h : BigStep c s t) :
    ∀ x, x ∉ assigned c → t x = s x := by
  induction h with
  | skip => intro x _; rfl
  | assign =>
    intro x hx
    simp only [assigned, List.mem_singleton] at hx
    simp only [update, if_neg hx]
  | seq _ _ ih1 ih2 =>
    intro x hx
    simp only [assigned, List.mem_append, not_or] at hx
    rw [ih2 x hx.2, ih1 x hx.1]
  | iteT _ _ ih =>
    intro x hx
    simp only [assigned, List.mem_append, not_or] at hx
    exact ih x hx.1
  | iteF _ _ ih =>
    intro x hx
    simp only [assigned, List.mem_append, not_or] at hx
    exact ih x hx.2
  | whileF _ => intro x _; rfl
  | whileT _ _ _ ih1 ih2 =>
    intro x hx
    rw [ih2 x hx, ih1 x hx]

/- SKELETON · agree_kill   (milestone 4: used by both loop cases of `cpc_sound`)
  `env` is right about `s`, and `t` differs from `s` only on variables in `xs`. Then `env` without the entries
  of `xs` is right about `t`.
  1. Open `Agree` for one variable and one entry:                               R10
  2. Was the entry erased? Ask whether `x ∈ xs`:                                R11
       yes: evaluate `kill` in the hypothesis; there is no entry                R12, R16
       no:  evaluate `kill`; go from `t` to `s`; the old `Agree` answers        R13, R20, R5
-/
-- MILESTONE (optional: change or delete)
theorem agree_kill {env : AEnv} {s t : State} {xs : List Nat} (h : Agree env s)
    (hst : ∀ x, x ∉ xs → t x = s x) : Agree (kill xs env) t := by
  intro x n hx
  by_cases hxs : x ∈ xs
  · simp only [kill, if_pos hxs] at hx
    contradiction
  · simp only [kill, if_neg hxs] at hx
    rw [hst x hxs]
    exact h x n hx

/- SKELETON · agree_join   (milestone 5: used by cases iteT and iteF of `cpc_sound`)
  Only one branch has run, so only one of the two tables is known to be right. That is enough.
  1. Open `Agree` for one variable and one entry:                               R10
  2. Do the two tables agree on this variable?                                  R11
       yes: evaluate `join` in the hypothesis                                   R12
            Checkpoint: `hx : e1 x = some n`
            which table is right? One goal for each:                            R21
              `e1`: the entry is there                                          R5
              `e2`: first turn the entry of `e1` into one of `e2`               R22, R5
       no:  evaluate `join`; there is no entry                                  R13, R16
-/
-- MILESTONE (optional: change or delete)
theorem agree_join {e1 e2 : AEnv} {s : State} (h : Agree e1 s ∨ Agree e2 s) :
    Agree (join e1 e2) s := by
  intro x n hx
  by_cases he : e1 x = e2 x
  · simp only [join, if_pos he] at hx
    cases h with
    | inl h1 => exact h1 x n hx
    | inr h2 => rw [he] at hx; exact h2 x n hx
  · simp only [join, if_neg he] at hx
    contradiction

theorem kill_kill (xs : List Nat) (env : AEnv) : kill xs (kill xs env) = kill xs env := by
  funext x
  by_cases hxs : x ∈ xs
  · simp only [kill, if_pos hxs]
  · simp only [kill, if_neg hxs]

/- SKELETON · cpc_sound
  The hole at the end stands for a whole proof term, with no `by` in front of it. Replace `sorry` by `by` and
  write the tactics below it, indented.
  1. Induction on the run `h`. The table changes along the run. What must the induction hypotheses
     be able to speak about?                                                    R24
  2. In every case prove both halves of the `∧`. A run of the new command is built with the rule of
     the same name. Unfold `cpc` first: outside `whileT` this only makes the goal readable.   R3, R26
       skip:   nothing to do
       assign: the table is milestone 2; for the run, first give the goal the value of the
               simplified expression                                            R6, with milestone 1 (R25)
       seq:    first hypothesis at `env`. At which table do you use the second one?   R27
       iteT, iteF:  the hypothesis at `env` gives a run and a table that is right about the end state   R27
                    the run needs a proof about the simplified guard:           milestone 1 (R25)
                    the table is milestone 5, with the branch that ran          R28
  3. Loop cases. Name the variables of the rule (R17); `cpc` works with `kill (assigned c) env`, and
     `Agree` is needed for this table:
       h0 : it is right about the start state `s`                               milestone 4; what is `hst` here?
     whileF: build the run, as in iteF; the final table is h0
     whileT: the body has run once, from `s` to `s'`:
       h1 : the same table is right about `s'`                                  milestones 4 and 3
       the first hypothesis with h0 gives a run of the new body                 R27
       the second hypothesis with h1 speaks about `cpc (kill (assigned c) env) (.while b c)`.
         Unfold it: the entries are erased a second time. The goal erases them once. State and prove a
         lemma of your own, above this theorem, that says why this is the same table   R23, R11, R12, R13
         and use it in the hypotheses while you unfold                          R3 `at`
         Checkpoint, the same loop as in the goal:
           r2 : BigStep (Com.while (simpB (kill (assigned c) env) b) (cpc (kill (assigned c) env) c).fst) s' s''
       build the run from the three parts                                       R26
-/
-- BEGIN SPEC
theorem cpc_sound {c : Com} {s t : State} (env : AEnv) (h : BigStep c s t) (hA : Agree env s) :
    BigStep (cpc env c).1 s t ∧ Agree (cpc env c).2 t :=
-- END SPEC
  by
    induction h generalizing env with
    | skip => exact ⟨.skip, hA⟩
    | @assign s x a =>
      simp only [cpc]
      refine ⟨?_, agree_set hA x a⟩
      rw [← (simp_sound hA).1 a]
      exact .assign
    | seq _ _ ih1 ih2 =>
      simp only [cpc]
      have ⟨r1, a1⟩ := ih1 env hA
      have ⟨r2, a2⟩ := ih2 _ a1
      exact ⟨.seq r1 r2, a2⟩
    | iteT hb _ ih =>
      simp only [cpc]
      have ⟨r, a⟩ := ih env hA
      refine ⟨.iteT ?_ r, agree_join (.inl a)⟩
      rw [(simp_sound hA).2]
      exact hb
    | iteF hb _ ih =>
      simp only [cpc]
      have ⟨r, a⟩ := ih env hA
      refine ⟨.iteF ?_ r, agree_join (.inr a)⟩
      rw [(simp_sound hA).2]
      exact hb
    | @whileF b c s hb =>
      simp only [cpc]
      have h0 : Agree (kill (assigned c) env) s := agree_kill hA (fun _ _ => rfl)
      refine ⟨.whileF ?_, h0⟩
      rw [(simp_sound h0).2]
      exact hb
    -- WHY: `h1` is about the state after the body. The body may change every variable of `assigned c`, and by
    -- `frame` no other one, so the entries left in the table are still right.
    | @whileT b c s s' s'' hb hc _ ih1 ih2 =>
      have h0 : Agree (kill (assigned c) env) s := agree_kill hA (fun _ _ => rfl)
      have h1 : Agree (kill (assigned c) env) s' := agree_kill hA (frame hc)
      have ⟨r2, a2⟩ := ih2 _ h1
      simp only [cpc, kill_kill] at r2 a2 ⊢
      refine ⟨.whileT ?_ (ih1 _ h0).1 r2, a2⟩
      rw [(simp_sound h0).2]
      exact hb

end H122

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Everything is about one relation, `Agree`. Replacing `x` by a constant is safe while the table is right about
    the state. So show, for each kind of command, that the new table is right about the new state. The loop is the
    interesting one: one table has to be right before every round. It is, because it says nothing about
    the variables that a round can change.
H2. `cpc_sound`: `induction h generalizing env with` (R24), because in `seq` the second command starts with the
    table `(cpc env c1).2`. In the case `whileT`, with `hc : BigStep c s s'`:
      `h0 : Agree (kill (assigned c) env) s`    from `agree_kill` with `hst := fun _ _ => rfl`
      `h1 : Agree (kill (assigned c) env) s'`   from `agree_kill` with `hst := frame hc`
    Use the first induction hypothesis with h0 and the second with h1 (R27). The missing lemma is
      `kill_kill (xs : List Nat) (env : AEnv) : kill xs (kill xs env) = kill xs env`               (R23)
    `frame`: `induction h with` (R17); in `seq` and `whileT` use `ih2` first, then `ih1` (R20).
H3. `simp_sound`, `le`, arm with two constants: `next m n ha hb => rw [ha, hb]; simp only [aeval]; split`, then
    `next hmn => exact (decide_eq_true hmn).symm` and `next hmn => exact (decide_eq_false hmn).symm`.
    `kill_kill`: `funext x`, `by_cases hxs : x ∈ xs`, then `simp only [kill, if_pos hxs]` or
    `simp only [kill, if_neg hxs]`.
    `cpc_sound`, `whileT`: `have ⟨r2, a2⟩ := ih2 _ h1`, `simp only [cpc, kill_kill] at r2 a2 ⊢`,
    `refine ⟨.whileT ?_ (ih1 _ h0).1 r2, a2⟩`, and for the guard `rw [(simp_sound h0).2]; exact hb`.
-/
