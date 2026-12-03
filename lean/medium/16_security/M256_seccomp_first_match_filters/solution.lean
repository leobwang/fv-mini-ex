/- M256 | Seccomp filters: when rule order matters | 20 min | structure, List.Perm, induction on an inductive proposition, induction hypothesis with a premise, cases on a Bool term, revert, decide, sandbox
GOAL
  A seccomp-BPF subset: a `Rule` fires on syscall `x` when `hit x` is true and then decides `act` (`allow`
  or `kill`); `firstMatch dflt rules x` is the action of the first rule that fires, else the default `dflt`.
  A `Filter` is a default plus a rule list; stacked filters combine with `Action.meet` (kill wins). BPF
  bytecode, arguments and the errno/trace/log actions are not modelled. `l.Perm l'`: `l'` reorders `l`.
  Prove: reordering rules can change the decision (`order_matters`); it cannot when the rules are
  `ConflictFree` (two rules that fire on the same syscall agree); the order of stacked filters never matters.

BANNED: grind, try?

GUIDE
  Entries R1–R14: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/

namespace M256

-- BEGIN SPEC
inductive Action where
  | allow | kill
  deriving DecidableEq

structure Rule (α : Type) where
  hit : α → Bool
  act : Action

def firstMatch {α : Type} (dflt : Action) : List (Rule α) → α → Action
  | [], _ => dflt
  | r :: rs, x => if r.hit x then r.act else firstMatch dflt rs x

def ConflictFree {α : Type} (rules : List (Rule α)) : Prop :=
  ∀ r₁ ∈ rules, ∀ r₂ ∈ rules, ∀ x, r₁.hit x = true → r₂.hit x = true → r₁.act = r₂.act

def Action.meet : Action → Action → Action
  | .allow, b => b
  | .kill, _ => .kill

structure Filter (α : Type) where
  dflt : Action
  rules : List (Rule α)

def Filter.eval {α : Type} (f : Filter α) (x : α) : Action := firstMatch f.dflt f.rules x

def stack {α : Type} : List (Filter α) → α → Action
  | [], _ => .allow
  | f :: fs, x => (f.eval x).meet (stack fs x)
-- END SPEC

/- SKELETON · order_matters
  1. Assume the `∀` statement, call it `h`; the goal becomes `False`:                  R1
  2. Instantiate `h` at two concrete `Rule Nat`s, written `⟨hit, act⟩`, in both orders:
       a rule that kills only syscall 59 (`execve` on x86-64), and one that allows all;
     the permutation proof for the pair; and the syscall number 59:                  R2, R3
       write both lists out in full: `List.Perm.swap _ _ []` reads its rules off them
  3. Put the instance back in front of the goal and let Lean evaluate it:              R4, decide
       (any tactic that computes `hx` down to `kill = allow` also closes the goal,
        e.g. `simp [firstMatch] at hx`)
-/
-- BEGIN SPEC
theorem order_matters : ¬ ∀ (rules rules' : List (Rule Nat)), rules.Perm rules' →
    ∀ x, firstMatch .allow rules x = firstMatch .allow rules' x :=
-- END SPEC
  by
    intro h
    have hx := h [⟨fun n => n == 59, .kill⟩, ⟨fun _ => true, .allow⟩]
      [⟨fun _ => true, .allow⟩, ⟨fun n => n == 59, .kill⟩] (List.Perm.swap _ _ []) 59
    revert hx
    decide

/- SKELETON · perm_of_conflict_free
  1. Before the induction, prove that `ConflictFree` passes to any list whose members are
     all members of a conflict-free list:                                             have, R5
       mono : ∀ {l₁ l₂ : List (Rule α)}, (∀ r ∈ l₁, r ∈ l₂) → ConflictFree l₂ → ConflictFree l₁
  2. Induct on `hp`, one goal per way of building a permutation. `hc` mentions the list,
     so every IH carries `ConflictFree l₁ →` as a premise. Optional: the `@` forms
     `| @cons r l₁ l₂ hp ih` and `| @trans l₁ l₂ l₃ h₁₂ h₂₃ ih₁ ih₂` name the implicit
     lists, which otherwise print as `l₁✝`; the proof never has to type them:          R8
  3. nil: both sides are `firstMatch dflt [] x`:                                        rfl
  4. cons: unfold one step of `firstMatch` on both sides:                               R9
       rewrite with `ih`, its premise built by `mono` from a membership proof:          R10, R6
  5. swap: unfold `firstMatch` (two `if`s on each side):                                R9
       `hc` is about `b :: a :: l` (R3's order), the goal's left side too
       split on `a.hit x`, then on `b.hit x`, keeping the equations as `ha`, `hb`:      R11
       evaluate the `if`s in all four goals; only the true/true goal survives:          R12
       it is `b.act = a.act`: feed `hc` both rules, their memberships, `x`, `hb`, `ha`: R13
  6. trans: rewrite with `ih₁` (its premise is `hc` itself) and `ih₂`; `ih₂` needs
     `ConflictFree l₂`, which `mono` builds from `hc` and `h₁₂`:                      R10, R7
-/
-- BEGIN SPEC
theorem perm_of_conflict_free {α : Type} (dflt : Action) (rules rules' : List (Rule α))
    (hc : ConflictFree rules) (hp : rules.Perm rules') (x : α) :
    firstMatch dflt rules x = firstMatch dflt rules' x :=
-- END SPEC
  by
    have mono : ∀ {l₁ l₂ : List (Rule α)}, (∀ r ∈ l₁, r ∈ l₂) → ConflictFree l₂ → ConflictFree l₁ := by
      intro l₁ l₂ hsub hc r₁ h₁ r₂ h₂
      exact hc r₁ (hsub r₁ h₁) r₂ (hsub r₂ h₂)
    induction hp with
    | nil => rfl
    | @cons r l₁ l₂ hp ih =>
      simp only [firstMatch]
      rw [ih (mono (fun r' h => List.mem_cons_of_mem r h) hc)]
    | swap a b l =>
      simp only [firstMatch]
      cases ha : a.hit x <;> cases hb : b.hit x
      all_goals simp
      -- WHY: the one goal left is where both rules fire: only there could the order matter.
      exact hc b (by simp) a (by simp) x hb ha
    | @trans l₁ l₂ l₃ h₁₂ h₂₃ ih₁ ih₂ =>
      rw [ih₁ hc, ih₂ (mono (fun r h => h₁₂.mem_iff.mpr h) hc)]

/- SKELETON · stack_comm
  1. Induct on `hp` as in `perm_of_conflict_free` (the `@` names again optional).
     Nothing rides along this time, so the IHs are plain equations:                   R8
  2. nil:                                                                              rfl
  3. cons: unfold `stack`, then rewrite with `ih`:                                      R9, R10
  4. swap: unfold `stack`; the goal is `meet` nested two ways. Split on the two
     filters' decisions (each an `Action`, so two cases each); every case computes:  R9, R14, rfl
  5. trans: rewrite with `ih₁` and `ih₂`:                                               R10
-/
-- BEGIN SPEC
theorem stack_comm {α : Type} (fs fs' : List (Filter α)) (hp : fs.Perm fs') (x : α) :
    stack fs x = stack fs' x :=
-- END SPEC
  by
    induction hp with
    | nil => rfl
    | @cons f l₁ l₂ hp ih =>
      simp only [stack]
      rw [ih]
    | swap f g l =>
      simp only [stack]
      cases f.eval x <;> cases g.eval x <;> rfl
    | @trans l₁ l₂ l₃ h₁₂ h₂₃ ih₁ ih₂ =>
      rw [ih₁, ih₂]

end M256

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. `order_matters` needs one counterexample: a "kill execve" rule and an "allow everything" rule
    decide 59 differently depending on which comes first. The other two theorems are inductions on
    the permutation proof `hp` (R8); the `swap` case is the only one with real content: it is where
    conflict-freedom (or, for `stack`, the shape of `meet`) decides the answer. `cons` and `trans`
    still need `hc`, but only to hand `ConflictFree` of the shorter list to their IHs (via `mono`).
H2. `order_matters`: `intro h`, `have hx := h [r₁, r₂] [r₂, r₁] (List.Perm.swap _ _ []) 59` with
    `r₁ := ⟨fun n => n == 59, .kill⟩`, `r₂ := ⟨fun _ => true, .allow⟩`, then `revert hx; decide`.
    `perm_of_conflict_free`: prove `mono` by `intro`s and feeding `hc`; then `induction hp with`.
    `stack_comm`: the same induction, with `cases f.eval x <;> cases g.eval x` in the swap case.
H3. The swap case of `perm_of_conflict_free`:
      `simp only [firstMatch]
       cases ha : a.hit x <;> cases hb : b.hit x
       all_goals simp
       exact hc b (by simp) a (by simp) x hb ha`
    In `cons` the IH's premise is `mono (fun r' h => List.mem_cons_of_mem r h) hc`; in `trans`,
    `ih₂`'s premise is `mono` applied to `fun r h => h₁₂.mem_iff.mpr h` and `hc`.
-/
