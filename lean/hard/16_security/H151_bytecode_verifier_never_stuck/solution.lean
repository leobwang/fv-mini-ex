/- H151 | Bytecode verifier never stuck | 1.5-2 h | bytecode, type safety, progress and preservation, inductive relations, Option, split at, cases, rcases patterns, List.all, induction on a relation
GOAL
  A named subset of the JVM's type-checking verifier: an operand stack of values `Val` (`int n`,
  `bool b`) with types `Ty`, and `Instr` = `pushI n | pushB b | add | lt | pop | jmp t | jz t | halt`
  (`jz t` pops a Bool and jumps to `t` when it is false); no locals, exceptions or subroutines.
  `step p s` runs the instruction at `s.pc`; `none` means stuck (pc out of range, too few operands,
  wrong operand type) or halted. A stack map `ann : Nat → List Ty` gives the stack types expected at
  every pc (a simplified StackMapTable: a frame at every pc, not only at branch targets, compared by
  exact equality), and `check p ann` checks every instruction against it. Prove `never_stuck`: every
  state reachable from `⟨0, []⟩` in a checked program is halted or can step. `check_accepts` (proved)
  and `unchecked_sticks` show that neither `check` nor `step` is vacuous.

GUIDE
  Entries R1–R24: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/

namespace H151

-- BEGIN SPEC
inductive Val where
  | int (n : Int)
  | bool (b : Bool)
  deriving DecidableEq

inductive Ty where
  | int
  | bool
  deriving DecidableEq

def Val.ty : Val → Ty
  | .int _ => .int
  | .bool _ => .bool

inductive Instr where
  | pushI (n : Int)
  | pushB (b : Bool)
  | add
  | lt
  | pop
  | jmp (t : Nat)
  | jz (t : Nat)
  | halt
  deriving DecidableEq

structure State where
  pc : Nat
  stack : List Val

/-- One instruction at program counter `pc` on stack `st` (top = head); `none` = stuck. -/
def Instr.exec : Instr → Nat → List Val → Option State
  | .pushI n, pc, st => some ⟨pc + 1, .int n :: st⟩
  | .pushB b, pc, st => some ⟨pc + 1, .bool b :: st⟩
  | .add, pc, .int a :: .int b :: st => some ⟨pc + 1, .int (b + a) :: st⟩
  | .lt, pc, .int a :: .int b :: st => some ⟨pc + 1, .bool (decide (b < a)) :: st⟩
  | .pop, pc, _ :: st => some ⟨pc + 1, st⟩
  | .jmp t, _, st => some ⟨t, st⟩
  | .jz t, pc, .bool b :: st => some ⟨if b then pc + 1 else t, st⟩
  | _, _, _ => none

def step (p : List Instr) (s : State) : Option State :=
  match p[s.pc]? with
  | some i => i.exec s.pc s.stack
  | none => none

def halted (p : List Instr) (s : State) : Prop :=
  p[s.pc]? = some .halt

/-- The states reachable from `s₀` in zero or more steps. -/
inductive Reach (p : List Instr) (s₀ : State) : State → Prop where
  | refl : Reach p s₀ s₀
  | tail {t u : State} : Reach p s₀ t → step p t = some u → Reach p s₀ u

/-- The verifier's transfer function: stack types before → stack types after. -/
def Instr.transfer : Instr → List Ty → Option (List Ty)
  | .pushI _, ts => some (.int :: ts)
  | .pushB _, ts => some (.bool :: ts)
  | .add, .int :: .int :: ts => some (.int :: ts)
  | .lt, .int :: .int :: ts => some (.bool :: ts)
  | .pop, _ :: ts => some ts
  | .jmp _, ts => some ts
  | .jz _, .bool :: ts => some ts
  | .halt, ts => some ts
  | _, _ => none

/-- The program counters control can reach next. -/
def Instr.succs : Instr → Nat → List Nat
  | .jmp t, _ => [t]
  | .jz t, pc => [pc + 1, t]
  | .halt, _ => []
  | _, pc => [pc + 1]

def checkAt (p : List Instr) (ann : Nat → List Ty) (pc : Nat) : Bool :=
  match p[pc]? with
  | none => false
  | some i =>
    match i.transfer (ann pc) with
    | none => false
    | some out => (i.succs pc).all fun q => decide (q < p.length) && decide (ann q = out)

def check (p : List Instr) (ann : Nat → List Ty) : Bool :=
  decide (0 < p.length) && decide (ann 0 = []) && (List.range p.length).all (checkAt p ann)

/-- A loop with a backward `jmp` and a `jz`. -/
def demo : List Instr :=
  [.pushI 1, .pushI 2, .lt, .jz 7, .pushB false, .pop, .jmp 0, .halt]

def demoAnn : Nat → List Ty
  | 1 => [.int]
  | 2 => [.int, .int]
  | 3 => [.bool]
  | 5 => [.bool]
  | _ => []

theorem check_accepts : check demo demoAnn = true := by decide

/-- Adds a Bool to an Int. -/
def bad : List Instr := [.pushB true, .pushI 1, .add, .halt]
-- END SPEC

/- SKELETON · unchecked_sticks
  The statement ends in `:=`, so the proof is a term: start it with `by` to write tactics.
  1. Give the stuck state as the witness (run `bad` by hand for two steps: its pc and its
     stack, top first) and split the three conjuncts:                               R1
  2. Reach: build the derivation from the constructors, the LAST step outermost. Each
     `step bad … = some …` premise is a computation, so `rfl` proves it:            R2
  3. Not halted: unfold `halted` and `bad`; the instruction there is `add`:          R3
  4. Stuck: a computation:                                                          rfl
-/
-- BEGIN SPEC
theorem unchecked_sticks : ∃ s, Reach bad ⟨0, []⟩ s ∧ ¬ halted bad s ∧ step bad s = none :=
-- END SPEC
  by
    refine ⟨⟨2, [.int 1, .bool true]⟩, ?_, ?_, ?_⟩
    · exact .tail (.tail .refl rfl) rfl
    · simp [halted, bad]
    · rfl

/- SKELETON · wf   (MILESTONE: the invariant; every milestone below is about it)
  A conjunction of two facts about the state:
    - one says the pc names a real instruction of `p` (so `step` finds one);
    - one ties the run-time stack to the stack map: its values have exactly the types that
      `ann` lists for this pc.
-/
-- MILESTONE (optional: change or delete; preservation uses wf)
def wf (p : List Instr) (ann : Nat → List Ty) (s : State) : Prop :=
  s.pc < p.length ∧ s.stack.map Val.ty = ann s.pc

/- SKELETON · check_at   (MILESTONE: used in preservation and in never_stuck)
  1. Turn `hc` from Bool into Prop: unfold `check`, then one `simp only … at hc` that splits
     the `&&`s, drops the `decide`s and turns `List.all` over `List.range` into a
     `∀ x, x < length → …`:                                                         R4, R5 → R6 → R7 → R8
  2. Take `hc` apart, apply its `∀` to `pc` and `hpc`, and unfold `checkAt` in the
     result:                                                                        R11, R4
  3. Split its outer `match` (on `p[pc]?`), naming the instruction and its equation in the
     `some` branch; the `none` branch has `h : false = true`:                        R9, R10, R13
  4. The same for the inner `match` (on `transfer`):                                 R9, R10, R13
  5. Turn the last `List.all` into a `∀ q ∈ …` (R7, R5, R6 again), then build the
     `∃ ∧` with the anonymous constructor, witnesses first:                         R11 (build)
-/
-- MILESTONE (optional: change or delete)
theorem check_at (p : List Instr) (ann : Nat → List Ty) (pc : Nat)
    (hc : check p ann = true) (hpc : pc < p.length) :
    ∃ i out, p[pc]? = some i ∧ i.transfer (ann pc) = some out ∧
      ∀ q ∈ i.succs pc, q < p.length ∧ ann q = out := by
  unfold check at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hc
  obtain ⟨-, hall⟩ := hc
  have h := hall pc hpc
  unfold checkAt at h
  split at h
  next => cases h
  next i hi =>
    split at h
    next => cases h
    next out ho =>
      simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨i, out, hi, ho, h⟩

/- SKELETON · exec_typed   (MILESTONE: preservation for one instruction; used in preservation)
  1. Unfold `Instr.exec` in `he` and split its `match`: one goal per arm of `exec`, and in
     each the stack has that arm's shape:                                           R12, R9
  2. `he` is now `some ⟨…⟩ = some s'` (or `none = some s'` in the catch-all arm, which
     closes): replace `s'` by the computed state:                                   R13
  3. `transfer` now sees a concrete stack shape: compute it in `ht` (with `Val.ty`), which
     leaves an equation `… = out`; substitute `out`:                                R14, R15
  4. Only the `jz` goal has an `if` (the jump target). Split it, and nothing else:   R16, R17
  5. Close every goal with `simp` and `Instr.succs`, `Val.ty`:                       R14
  Steps 1–3 chain with `<;>` (TACTIC_STATES).
-/
-- MILESTONE (optional: change or delete)
theorem exec_typed (i : Instr) (pc : Nat) (st : List Val) (s' : State) (out : List Ty)
    (he : i.exec pc st = some s') (ht : i.transfer (st.map Val.ty) = some out) :
    s'.pc ∈ i.succs pc ∧ s'.stack.map Val.ty = out := by
  unfold Instr.exec at he
  split at he <;> cases he <;> simp [Instr.transfer, Val.ty] at ht <;> subst ht
  -- WHY: without the split, `simp` turns the `jz` target `(if b then pc + 1 else t) ∈ [pc + 1, t]`
  -- into `(b = false → t = pc + 1) ∨ (b = true → pc + 1 = t)` and stops.
  all_goals (try split) <;> simp [Instr.succs, Val.ty]

/- SKELETON · exec_progress   (MILESTONE: progress for one instruction; used in never_stuck)
  1. Split on the instruction, then on the stack shape: empty, one value, two or more. No
     instruction reads more than two values, and each value is `int` or `bool`, so split
     those two values too:                                                          R18, R19
  2. In every goal one `simp` with `Instr.transfer`, `Instr.exec`, `Val.ty` at `ht`, `hi` and
     the goal: a type mismatch turns `ht` into False, `halt` turns `hi` into False, and
     otherwise the goal is an `∃` that `simp` fills with the computed state:         R14
-/
-- MILESTONE (optional: change or delete)
theorem exec_progress (i : Instr) (pc : Nat) (st : List Val) (out : List Ty)
    (hi : i ≠ .halt) (ht : i.transfer (st.map Val.ty) = some out) :
    ∃ s', i.exec pc st = some s' := by
  cases i <;> rcases st with _ | ⟨_ | _, _ | ⟨_ | _, st⟩⟩ <;>
    simp [Instr.transfer, Instr.exec, Val.ty] at ht hi ⊢

/- SKELETON · preservation   (MILESTONE: one step keeps `wf`; used in never_stuck)
  Prove check_at and exec_typed first.
  1. Take `hw` apart into its two facts:                                            R11
  2. check_at at `s.pc` gives the instruction `i`, its output types `out` and the
     successor facts:                                                               R11
  3. Unfold `step` in `h` together with `p[s.pc]? = some i`: the `match` reduces, and `h`
     is about `i.exec`:                                                             R20
  4. The `transfer` fact is about the stack map at `s.pc`; rewrite it into the stack's
     types:                                                                         R21
  5. exec_typed gives the new pc's membership in `succs` and the new stack's types; the
     successor facts at that pc give both halves of `wf`:                            R11, rw [h]
-/
-- MILESTONE (optional: change or delete)
theorem preservation (p : List Instr) (ann : Nat → List Ty) (s s' : State)
    (hc : check p ann = true) (hw : wf p ann s) (h : step p s = some s') : wf p ann s' := by
  obtain ⟨hpc, hst⟩ := hw
  obtain ⟨i, out, hi, ht, hq⟩ := check_at p ann s.pc hc hpc
  simp only [step, hi] at h
  rw [← hst] at ht
  obtain ⟨hmem, hs'⟩ := exec_typed i s.pc s.stack s' out h ht
  obtain ⟨hlt, hann⟩ := hq s'.pc hmem
  exact ⟨hlt, by rw [hs', hann]⟩

/- SKELETON · never_stuck
  Prove the milestones first. The statement ends in `:=`: start the proof with `by`.
  1. `have hw : wf p ann s`, by induction on `hr`:                                   R22
       refl: the initial state. Get `0 < p.length` and `ann 0 = []` out of `hc` as in
             check_at step 1; `&&` groups to the left, so the two facts come out as a
             nested pair. Then build `wf` (`.symm` flips an equation):              R4, R5 → R6, R11
             (Changing `hc` here does not touch the `tail` case: each case has its
             own copy.)
       tail: preservation, with the IH and the step:                                exact
  2. Take `hw` apart, and get the instruction `i` at `s.pc` from check_at:           R11
  3. Is `i` the `halt` instruction?                                                 R23
       yes: the left disjunct; unfold `halted` and rewrite:                         R24, R4, rw [h]
       no:  the right disjunct; as in preservation, rewrite the `transfer` fact into
            the stack's types, reduce the `match` in the goal, and use
            exec_progress:                                                          R24, R21, R20
-/
-- BEGIN SPEC
theorem never_stuck (p : List Instr) (ann : Nat → List Ty) (s : State)
    (hc : check p ann = true) (hr : Reach p ⟨0, []⟩ s) :
    halted p s ∨ ∃ s', step p s = some s' :=
-- END SPEC
  by
    have hw : wf p ann s := by
      induction hr with
      | refl =>
        unfold check at hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨⟨h0, ha⟩, -⟩ := hc
        exact ⟨h0, ha.symm⟩
      | tail _ hs ih => exact preservation p ann _ _ hc ih hs
    obtain ⟨hpc, hst⟩ := hw
    obtain ⟨i, out, hi, ht, -⟩ := check_at p ann s.pc hc hpc
    by_cases hh : i = .halt
    · left
      unfold halted
      rw [hi, hh]
    · right
      rw [← hst] at ht
      simp only [step, hi]
      exact exec_progress i s.pc s.stack out hh ht

end H151

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. This is type safety for a small-step machine: find an invariant `wf` that holds initially, is kept
    by every step (preservation), and lets every state step unless it is halted (progress). The stack
    map is the invariant's content: a reachable state is at a real pc, with a stack whose types are
    `ann pc`. Push everything about one instruction into exec_typed and exec_progress, which never
    mention `p`, `ann` or `check`.
H2. `wf p ann s := s.pc < p.length ∧ s.stack.map Val.ty = ann s.pc`. check_at: `unfold check at hc`,
    `simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hc`, then
    `split at h` twice with `next i hi => …`. exec_typed: `unfold Instr.exec at he; split at he`.
    exec_progress: `cases i <;> rcases st with _ | ⟨_ | _, _ | ⟨_ | _, st⟩⟩`. never_stuck:
    `induction hr with | refl => … | tail _ hs ih => …` inside a `have`, then `by_cases hh : i = .halt`.
H3. exec_typed: `split at he <;> cases he <;> simp [Instr.transfer, Val.ty] at ht <;> subst ht`, then
    `all_goals (try split) <;> simp [Instr.succs, Val.ty]`.
    preservation: `obtain ⟨hpc, hst⟩ := hw`, `obtain ⟨i, out, hi, ht, hq⟩ := check_at p ann s.pc hc hpc`,
    `simp only [step, hi] at h`, `rw [← hst] at ht`, then exec_typed and `hq s'.pc hmem`.
    never_stuck, `no` branch: `right; rw [← hst] at ht; simp only [step, hi]; exact exec_progress i s.pc s.stack out hh ht`.
-/
