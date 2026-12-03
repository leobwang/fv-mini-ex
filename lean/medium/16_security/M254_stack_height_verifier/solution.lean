/- M254 | A stack-height verifier for straight-line bytecode | 15-20 min | inductive, Option, Option.bind, induction generalizing, cases, rcases patterns, split at, obtain, subst, bytecode
GOAL
  Bytecode `Instr` (`push n`, `pop`, `add`, `dup`, `swap`) runs on a stack `List Int` (top = head): `i.step s`
  runs one instruction, `exec p s` a program, and `none` means stack underflow. `i.need` is how many entries
  `i` reads, `i.out` how many it leaves in their place. `verify p n` tracks only the height `n`, never the
  values. Prove it exact: `verify_sound` (accepted ⇒ no underflow, final height as predicted) and
  `verify_complete` (a run without underflow ⇒ accepted, with its final height).

GUIDE
  Entries R1–R16: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/

namespace M254

-- BEGIN SPEC
inductive Instr where
  | push (n : Int)
  | pop
  | add
  | dup
  | swap

def Instr.need : Instr → Nat
  | .push _ => 0
  | .pop => 1
  | .add => 2
  | .dup => 1
  | .swap => 2

def Instr.out : Instr → Nat
  | .push _ => 1
  | .pop => 0
  | .add => 1
  | .dup => 2
  | .swap => 2

def Instr.step : Instr → List Int → Option (List Int)
  | .push n, s => some (n :: s)
  | .pop, _ :: s => some s
  | .add, a :: b :: s => some ((a + b) :: s)
  | .dup, a :: s => some (a :: a :: s)
  | .swap, a :: b :: s => some (b :: a :: s)
  | _, _ => none

def exec : List Instr → List Int → Option (List Int)
  | [], s => some s
  | i :: p, s => (i.step s).bind (exec p)

def verify : List Instr → Nat → Option Nat
  | [], n => some n
  | i :: p, n => if i.need ≤ n then verify p (n - i.need + i.out) else none
-- END SPEC

-- MILESTONE (optional: change or delete)
/- SKELETON · step_some   (MILESTONE: prove it first; verify_sound uses it in step 3)
  1. Split on the instruction, then on the stack shape `[]`, `[a]`, `a :: b :: s`
     (no instruction reads more than two entries): 5 × 3 = 15 goals:              R1, R2
  2. Chain those splits with `<;>` into one call that unfolds `step`, `need` and `out`
     in `hn` AND in the goal. Where `hn` is impossible (`pop` on `[]`) it becomes False;
     elsewhere the goal is an `∃` that `simp` fills with the computed stack:         R3
-/
theorem step_some (i : Instr) (s : List Int) (hn : i.need ≤ s.length) :
    ∃ s', i.step s = some s' ∧ s'.length = s.length - i.need + i.out := by
  cases i <;> rcases s with _ | ⟨a, _ | ⟨b, s⟩⟩ <;> simp [Instr.step, Instr.need, Instr.out] at hn ⊢

-- MILESTONE (optional: change or delete)
/- SKELETON · step_length   (MILESTONE: prove it first; verify_complete uses it in step 3)
  1. The same 15-way split as in step_some:                                         R1, R2
  2. Unfold `step` in `h`: the underflow cases close (`h` was `none = some s'`), the
     others leave `h : <new stack> = s'`:                                            R4
  3. Replace `s'` by that stack, then `simp` the goal, unfolding `need` and `out`:    R5, simp [d₁, d₂]
-/
theorem step_length (i : Instr) (s s' : List Int) (h : i.step s = some s') :
    i.need ≤ s.length ∧ s'.length = s.length - i.need + i.out := by
  cases i <;> rcases s with _ | ⟨a, _ | ⟨b, s⟩⟩ <;> simp [Instr.step] at h <;> subst h <;>
    simp [Instr.need, Instr.out]

/- SKELETON · verify_sound
  1. Induct on the program `p`, generalizing the stack `s`: the IH must hold for the stack
     AFTER the first instruction, not for the initial one. `hv` mentions `s`, so it rides
     into the IH as a premise (`ih : ∀ (s : List Int), verify p s.length = some n → …`):  R6
  2. nil: `hv` computes to `s.length = n`; the witness is `s` itself:                R7, R8 → R9
  3. cons i p: unfold `verify` in `hv`, split its `if`, and name the condition `hn`:   R7 → R10
     a. `i.need ≤ s.length`:
          take the next stack `s₁` from step_some:                                   R11
          `hv` is about `verify p (s.length - i.need + i.out)`; make that `s₁.length`:  R12
          feed the IH `s₁` and `hv`, and take its witness `s'` apart:                 R11
          give `s'` and the length fact together, leaving one hole:            refine ⟨x, ?_, h⟩
          the hole is `exec (i :: p) s = some s'`: unfold `exec` in the goal, in the
          same list as the two run facts and R13 (no `if` here):           simp only [f, h₁, R13, h₂]
     b. otherwise `hv : none = some n`:                                              R14
-/
-- BEGIN SPEC
theorem verify_sound (p : List Instr) (s : List Int) (n : Nat)
    (hv : verify p s.length = some n) : ∃ s', exec p s = some s' ∧ s'.length = n :=
-- END SPEC
  by
    induction p generalizing s with
    | nil =>
      simp only [verify, Option.some.injEq] at hv
      exact ⟨s, rfl, hv⟩
    | cons i p ih =>
      simp only [verify] at hv
      split at hv
      next hn =>
        obtain ⟨s₁, h1, hl⟩ := step_some i s hn
        -- WHY: the IH is about `s₁.length`, but `hv` still names that height by its formula.
        rw [← hl] at hv
        obtain ⟨s', h2, h3⟩ := ih s₁ hv
        refine ⟨s', ?_, h3⟩
        simp only [exec, h1, Option.bind_some, h2]
      next hn => contradiction

/- SKELETON · verify_complete
  1. Induct on `p`, generalizing `s`, as in verify_sound:                            R6
  2. nil: `hx` computes to `s = s'`; rewrite the goal with it, and it holds by computation:
                                                                                    R7, R8, rw [hx], rfl
  3. cons i p: unfold `exec` in `hx`: it is a `bind`. Split it into the next stack `s₁`,
     `h1 : i.step s = some s₁` and `h2 : exec p s₁ = some s'`:                        R7 → R15 → R11
     step_length on `h1` gives `hn : i.need ≤ s.length` and the new height `hl`
     (an `∧`, so the pattern is `⟨hn, hl⟩`):                                          R11
     unfold `verify` in the goal and take the `then` branch:                          R16
     turn `s.length - i.need + i.out` back into `s₁.length`, then use the IH at `s₁`: rw [← hl], exact
-/
-- BEGIN SPEC
theorem verify_complete (p : List Instr) (s s' : List Int) (hx : exec p s = some s') :
    verify p s.length = some s'.length :=
-- END SPEC
  by
    induction p generalizing s with
    | nil =>
      simp only [exec, Option.some.injEq] at hx
      rw [hx]
      rfl
    | cons i p ih =>
      simp only [exec] at hx
      rw [Option.bind_eq_some_iff] at hx
      obtain ⟨s₁, h1, h2⟩ := hx
      obtain ⟨hn, hl⟩ := step_length i s s₁ h1
      simp only [verify, if_pos hn]
      rw [← hl]
      exact ih s₁ h2

end M254

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Both theorems are inductions on the program, and both must generalize the stack: after the first
    instruction the stack has changed, so the IH has to be about every stack. Put everything about a
    single instruction into the two milestones; the inductions then never look inside `step`.
H2. Milestones: `cases i <;> rcases s with _ | ⟨a, _ | ⟨b, s⟩⟩`, then `simp` with the definitions;
    in `step_length`, `simp` only `h` first, then `subst h`, then `simp` the goal.
    `verify_sound`: `induction p generalizing s with`; in `cons`, `simp only [verify] at hv`,
    `split at hv`, and `next hn => …` to name the condition. `verify_complete`: in `cons`,
    `simp only [exec] at hx`, `rw [Option.bind_eq_some_iff] at hx`, `obtain ⟨s₁, h1, h2⟩ := hx`.
H3. `step_some`: `cases i <;> rcases s with _ | ⟨a, _ | ⟨b, s⟩⟩ <;> simp [Instr.step, Instr.need, Instr.out] at hn ⊢`.
    `verify_sound`, the `then` branch:
      `obtain ⟨s₁, h1, hl⟩ := step_some i s hn
       rw [← hl] at hv
       obtain ⟨s', h2, h3⟩ := ih s₁ hv
       refine ⟨s', ?_, h3⟩
       simp only [exec, h1, Option.bind_some, h2]`
    `step_length`: `cases i <;> rcases s with _ | ⟨a, _ | ⟨b, s⟩⟩ <;> simp [Instr.step] at h <;> subst h <;>
      simp [Instr.need, Instr.out]`.
    `verify_complete`, `cons`: after `obtain ⟨hn, hl⟩ := step_length i s s₁ h1`,
      `simp only [verify, if_pos hn]; rw [← hl]; exact ih s₁ h2`.
-/
