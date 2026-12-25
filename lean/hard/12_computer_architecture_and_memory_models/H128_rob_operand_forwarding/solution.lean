/- H128 | Out-of-order completion with in-order commit is correct | 1.5-2 h | computer architecture, out-of-order execution, reorder buffer, operand forwarding, refinement, inductive relation, Relation.ReflTransGen, invariant, List.take, List.foldl, List.find?, List.set, Function.update, milestones, mathlib
GOAL
  An out-of-order processor computes results in any order that the data allows, but must end with the
  registers of the program run one instruction after the other. Here a program is a list `prog` of
  instructions `dst := f src1 src2` over 4 registers that hold natural numbers; `f` is any function. The
  reorder buffer (ROB) is a queue of the instructions that were issued and are not final yet, oldest first,
  each with its result once it has one. Each step `OStep f prog s s'` is atomic and does one of three things:
      issue      put the next instruction of the program at the back of the ROB, without a result
      complete   compute the result of any one entry, if both its operands are ready; an entry that already
                 has a result may be computed again
      commit     if the oldest entry has a result, write it to its register and remove the entry
  An operand comes from the youngest older entry that writes that register (operand forwarding, `src`), or
  from the committed registers if there is none. Branches, memory and exceptions are not modeled.
  `Relation.ReflTransGen (OStep f prog) a s` says that zero or more steps lead from state `a` to `s`.
  `ref f prog rf0 k` is the reference: the registers after the first `k` instructions, run in order from the
  start registers `rf0`. Prove `rob_correct`: whenever the ROB is empty after some run, the registers are
  exactly those of the reference after the instructions issued so far.
BANNED: bv_decide

GUIDE
  Entries R1–R29: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib.Logic.Relation
import Mathlib.Logic.Function.Basic

namespace H128

-- BEGIN SPEC
abbrev Reg := Fin 4

/-- An instruction: combine the registers `src1` and `src2`, and write the result to register `dst`. -/
structure Instr where
  dst : Reg
  src1 : Reg
  src2 : Reg

/-- Execute one instruction in one go. `f` is what the arithmetic unit computes. -/
def exec (f : Nat → Nat → Nat) (rf : Reg → Nat) (i : Instr) : Reg → Nat :=
  Function.update rf i.dst (f (rf i.src1) (rf i.src2))

/-- The in-order reference: the registers after the first `k` instructions, one after the other. -/
def ref (f : Nat → Nat → Nat) (prog : List Instr) (rf0 : Reg → Nat) (k : Nat) : Reg → Nat :=
  (prog.take k).foldl (exec f) rf0

/-- A buffer entry: an instruction and its result, which is `none` until the instruction completes. -/
structure Entry where
  ins : Instr
  val : Option Nat

/-- The machine: the committed registers, the reorder buffer (oldest entry first), and the index in the
program of the next instruction to issue. -/
structure OState where
  rf : Reg → Nat
  rob : List Entry
  next : Nat

/-- Operand forwarding: what an instruction reads from register `r` when `older` are the entries before it.
The youngest of them that writes `r` supplies its result, and `none` means "not ready". If none of them
writes `r`, the committed register does. -/
def src (older : List Entry) (rf : Reg → Nat) (r : Reg) : Option Nat :=
  match older.reverse.find? (fun e => e.ins.dst = r) with
  | some e => e.val
  | none => some (rf r)

/-- `OStep f prog s s'`: one step leads from `s` to `s'`. A guard `h…` says when the step is allowed. -/
inductive OStep (f : Nat → Nat → Nat) (prog : List Instr) (s : OState) : OState → Prop
  -- the next instruction of the program enters at the back, without a result
  | issue (i : Instr) (h : prog[s.next]? = some i) :
      OStep f prog s { s with rob := s.rob ++ [⟨i, none⟩], next := s.next + 1 }
  -- any entry `k` whose two operands are ready gets its result; it need not be the oldest, and it may
  -- already have a result (there is no guard `e.val = none`)
  | complete (k : Nat) (e : Entry) (a b : Nat) (he : s.rob[k]? = some e)
      (ha : src (s.rob.take k) s.rf e.ins.src1 = some a)
      (hb : src (s.rob.take k) s.rf e.ins.src2 = some b) :
      OStep f prog s { s with rob := s.rob.set k ⟨e.ins, some (f a b)⟩ }
  -- the oldest entry leaves the buffer and writes its register, but only when it has a result
  | commit (e : Entry) (v : Nat) (rest : List Entry) (h : s.rob = e :: rest) (hv : e.val = some v) :
      OStep f prog s { s with rf := Function.update s.rf e.ins.dst v, rob := rest }
-- END SPEC

/- SKELETON · ref_succ   (milestone 1: used by `src_ok` and `inv_step`)
  The reference after `k + 1` instructions is one `exec` applied to the reference after `k`.
  1. Unfold `ref`; both sides are now folds:                                       R1
  2. Split the last instruction off the prefix, and use `h`:                       R2 → R3
       Checkpoint: ⊢ List.foldl (exec f) rf0 (List.take k prog ++ [i]) =
                       exec f (List.foldl (exec f) rf0 (List.take k prog)) i
  3. Fold the two parts one after the other:                                       R4 → R5
  Model: guide W1.
-/
-- MILESTONE (optional: change or delete)
theorem ref_succ (f : Nat → Nat → Nat) (prog : List Instr) (rf0 : Reg → Nat) (k : Nat) (i : Instr)
    (h : prog[k]? = some i) : ref f prog rf0 (k + 1) = exec f (ref f prog rf0 k) i := by
  unfold ref
  rw [List.take_add_one, h, Option.toList_some, List.foldl_append, List.foldl_cons, List.foldl_nil]

/- SKELETON · src_concat   (milestone 2: used by `src_ok`)
  If the youngest entry `e` writes `r`, it supplies the operand. Otherwise the entries before it decide.
  1. Unfold `src`, and bring `e` to the front of the reversed list:                R1 → R6
  2. Search one element; the goal has a `match` on the test of `e`:                R7
  3. Two cases, `e` writes `r` or not; `simp` decides every test:                  R8
  Model: guide W2.
-/
-- MILESTONE (optional: change or delete)
theorem src_concat (older : List Entry) (e : Entry) (rf : Reg → Nat) (r : Reg) :
    src (older ++ [e]) rf r = if e.ins.dst = r then e.val else src older rf r := by
  unfold src
  rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.find?_cons]
  by_cases hr : e.ins.dst = r
  · simp [hr]
  · simp [hr]

/- SKELETON · Inv   (milestone 3: the invariant; you write it)
  `rob_correct` speaks only about an empty buffer, so it says nothing about the states in between. `Inv`
  must hold in the start state, survive every step, and give `rob_correct` when the buffer is empty.
  Every issued instruction is either committed or in the buffer, so the number of committed ones is
  `s.next - s.rob.length`. Say, as an `∧` of three parts:
  1. counting: a bound that keeps this `Nat` subtraction from being cut off at 0;
  2. the committed registers: which state of the reference they are;
  3. for every position `j` and entry `e` with `s.rob[j]? = some e`: which instruction of the program it
     is, and, if it has a result, which value that is, in terms of the reference. (What must an entry
     that has no result yet satisfy?)
  The skeletons below call the parts `hlen`, `hrf` and `hrob`. If a step in `inv_step` cannot be proved,
  come back here: the invariant may be too weak, or false. Model: `Good` in the guide.
-/
-- MILESTONE (optional: change or delete; src_ok and inv_step use Inv)
def Inv (f : Nat → Nat → Nat) (prog : List Instr) (rf0 : Reg → Nat) (s : OState) : Prop :=
  s.rob.length ≤ s.next ∧
  s.rf = ref f prog rf0 (s.next - s.rob.length) ∧
  ∀ j e, s.rob[j]? = some e →
    prog[s.next - s.rob.length + j]? = some e.ins ∧
    ∀ v, e.val = some v →
      v = f (ref f prog rf0 (s.next - s.rob.length + j) e.ins.src1)
        (ref f prog rf0 (s.next - s.rob.length + j) e.ins.src2)

/- SKELETON · src_ok   (milestone 4: used by `inv_step`, case `complete`)
  Forwarding is right: a ready operand of the entry at position `j` is what the reference has in `r` just
  before that instruction. Write c for `s.next - s.rob.length`.
  1. Take `Inv` apart, then induct on `j`, the number of older entries:            R9, induction j with
  2. j = 0: no older entry, so `hv` says `some (s.rf r) = some v` by computation:  R11
       the goal is part 2 of `Inv` at `r`:                                         Nat.add_zero, rw [← hrf]
  3. j + 1: name the entry at position `j`, and get part 3 of `Inv` for it:        R16 → R10
       hget : s.rob[j]? = some s.rob[j]
     In `hv`, split this entry off the prefix and use milestone 2:                 R2 → R3, src_concat
       Checkpoint:  hv : (if s.rob[j].ins.dst = r then s.rob[j].val
                           else src (List.take j s.rob) s.rf r) = some v
  4. In the goal, use milestone 1 at c + j, and unfold `exec`:                     ← Nat.add_assoc, ref_succ, R1
       Checkpoint:  the goal is `v = Function.update (…) s.rob[j].ins.dst (f … …) r`
  5. Split `hv` and name the condition:                                            R13
       the entry writes `r`: read the new value; part 3 of `Inv` gives it:         rw [← hd], R14
       it does not: read the old value; then `ih`:                                 R15
-/
-- MILESTONE (optional: change or delete)
theorem src_ok (f : Nat → Nat → Nat) (prog : List Instr) (rf0 : Reg → Nat) (s : OState)
    (hs : Inv f prog rf0 s) (r : Reg) (j : Nat) (hj : j ≤ s.rob.length) (v : Nat)
    (hv : src (s.rob.take j) s.rf r = some v) :
    v = ref f prog rf0 (s.next - s.rob.length + j) r := by
  obtain ⟨hlen, hrf, hrob⟩ := hs
  induction j with
  | zero =>
    rw [Nat.add_zero, ← hrf]
    exact (Option.some.inj hv).symm
  | succ j ih =>
    have hget := List.getElem?_eq_getElem (show j < s.rob.length by omega)
    obtain ⟨hins, hval⟩ := hrob j _ hget
    rw [List.take_add_one, hget, Option.toList_some, src_concat] at hv
    rw [← Nat.add_assoc, ref_succ f prog rf0 _ _ hins]
    unfold exec
    split at hv
    · next hd =>
      rw [← hd, Function.update_self]
      exact hval v hv
    · next hd =>
      rw [Function.update_of_ne (Ne.symm hd)]
      exact ih (by omega) hv

/- SKELETON · inv_step   (milestone 5: used by `rob_correct`)
  Write c for `s.next - s.rob.length`.
  1. Save milestone 4 for `s` before you take `Inv` apart; then one goal per rule: R9 → R25
       have hsrc := src_ok f prog rf0 s hs
  In each case show how c changes, then unfold `Inv` in the goal, evaluate the fields of the new state,
  and rewrite with what you showed:                                                R1 → R26
  2. issue: c stays the same.
       hc : s.next + 1 - (s.rob ++ [(⟨i, none⟩ : Entry)]).length = c               R22 → R23
     Parts 1 and 2 are short. Part 3: position `j` is an old entry or the new one: R18 → R13
       old: `hrob`.   new: R19 → R13 → R12; then c + j = s.next, and it has no result:  R23, R12
     Model: guide W3.
  3. complete: the length, and so c, stays the same:                               R22
     Parts 1 and 2 do not change. Part 3: position `j` is `k` or not. Get
     `hk : k < s.rob.length` from `he` first, so that one split is enough:         R17, R20 → R13
       j = k: the same instruction; its result is `f a b`, and `hsrc` says
       what `a` and `b` are:                                                       R21, R12, rw [← …] twice
         Checkpoint, before the two rewrites (after R12 on the equation for the result):
         the goal is `f a b = f (ref f prog rf0 (c + k) …) (ref f prog rf0 (c + k) …)`
       j ≠ k: `hrob`.
  4. commit: one more instruction is committed. Put the guard into the three parts: R27, R22
       hc : s.next - rest.length = s.next - (e :: rest).length + 1                 R22 → R23
     Part 3 of the old `Inv` at position 0 is about the head `e`:                  R10 with `rfl`
     Part 2: milestone 1, then the head's result, then `hrf`:                      ref_succ, rfl
     Part 3: position `j` in `rest` was position `j + 1`:                          R24
     Model: guide W4.
-/
-- MILESTONE (optional: change or delete)
theorem inv_step (f : Nat → Nat → Nat) (prog : List Instr) (rf0 : Reg → Nat) (s s' : OState)
    (hs : Inv f prog rf0 s) (hstep : OStep f prog s s') : Inv f prog rf0 s' := by
  have hsrc := src_ok f prog rf0 s hs
  obtain ⟨hlen, hrf, hrob⟩ := hs
  cases hstep with
  | issue i h =>
    have hc : s.next + 1 - (s.rob ++ [(⟨i, none⟩ : Entry)]).length = s.next - s.rob.length := by
      rw [List.length_append, List.length_singleton]
      omega
    unfold Inv
    dsimp only
    rw [hc]
    refine ⟨?_, hrf, ?_⟩
    · rw [List.length_append, List.length_singleton]
      omega
    · intro j e hj
      rw [List.getElem?_append] at hj
      split at hj
      · exact hrob j e hj
      · next hge =>
        rw [List.getElem?_singleton] at hj
        split at hj
        · next h0 =>
          cases hj
          have hn : s.next - s.rob.length + j = s.next := by omega
          rw [hn]
          exact ⟨h, fun v hv => nomatch hv⟩
        · cases hj
  | complete k e a b he ha hb =>
    -- WHY: with `hk` in the context, the `split` below also decides the inner `if` of `getElem?_set`.
    have hk : k < s.rob.length := (List.getElem?_eq_some_iff.mp he).1
    unfold Inv
    dsimp only
    rw [List.length_set]
    refine ⟨hlen, hrf, ?_⟩
    intro j e' hj
    rw [List.getElem?_set] at hj
    split at hj
    · next hkj =>
      subst hkj
      cases hj
      refine ⟨(hrob k e he).1, ?_⟩
      intro v hv
      cases hv
      rw [← hsrc _ k (by omega) a ha, ← hsrc _ k (by omega) b hb]
    · exact hrob j e' hj
  | commit e v rest h hv =>
    rw [h] at hlen hrf hrob
    rw [List.length_cons] at hlen
    have hc : s.next - rest.length = s.next - (e :: rest).length + 1 := by
      rw [List.length_cons]
      omega
    obtain ⟨hins, hval⟩ := hrob 0 e rfl
    unfold Inv
    dsimp only
    rw [hc]
    refine ⟨by omega, ?_, ?_⟩
    · rw [ref_succ f prog rf0 _ _ hins, hval v hv, hrf]
      rfl
    · intro j e' hj
      rw [Nat.add_assoc, Nat.add_comm 1 j]
      exact hrob (j + 1) e' hj

/- SKELETON · rob_correct
  Prove milestones 1, 2, 4 and 5 for your `Inv` first.
  1. `have hinv : Inv f prog rf0 s`, by induction over the run. Drop `hempty` first,
     inside this `have`: it is about the last state only:                          R28 → R29
       zero steps: an empty buffer and no instruction, so all three parts compute: rfl, R12
       one more step: milestone 5 with `ih`
  2. Take `hinv` apart. With `hempty`, the number of committed instructions is all
     of `s.next`:                                                                  R9 → R27
       Checkpoint:  hrf : s.rf = ref f prog rf0 (s.next - [].length)
     This is the goal, up to computation.
  Model: guide W5.
-/
-- BEGIN SPEC
theorem rob_correct (f : Nat → Nat → Nat) (prog : List Instr) (rf0 : Reg → Nat) {s : OState}
    (hrun : Relation.ReflTransGen (OStep f prog) ⟨rf0, [], 0⟩ s) (hempty : s.rob = []) :
    s.rf = ref f prog rf0 s.next :=
-- END SPEC
  by
    have hinv : Inv f prog rf0 s := by
      -- WHY: otherwise `ih` holds only if the buffer was empty before the last step too.
      clear hempty
      induction hrun with
      | refl => exact ⟨Nat.le_refl 0, rfl, fun j e h => nomatch h⟩
      | tail _ hs ih => exact inv_step f prog rf0 _ _ ih hs
    obtain ⟨hlen, hrf, hrob⟩ := hinv
    rw [hempty] at hrf
    exact hrf

end H128

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Run `r1 := f r0 r0`, `r2 := f r1 r1`, `r1 := f r3 r3` on paper: issue all three, complete the third, then
    the first, then the second. After each step, write down which prefix of the program the committed
    registers correspond to, and compare each result in the buffer with the in-order run. The registers
    always lag behind by exactly the length of the buffer, and every result that is there is already right.
H2. `Inv` says just that: the registers are `ref` after the committed instructions, and the entry at position
    `j` is instruction number committed + `j`, with (if it has a result) the value the in-order run computes
    for it. `src_ok` is an induction on the number of older entries (R16, R10, R13): either the entry just
    before writes `r`, or it leaves `r` alone in the reference too (R14, R15). `inv_step` has one case per
    rule (R25). First prove how `s.next - s.rob.length` changes: not at all for issue and complete, by one
    for commit (R22, R23). Then only the changed position needs work (R18, R20, R24).
H3. `Inv`, with c written for `s.next - s.rob.length` (write it out):
      s.rob.length ≤ s.next ∧ s.rf = ref f prog rf0 c ∧ ∀ j e, s.rob[j]? = some e →
        prog[c + j]? = some e.ins ∧ ∀ v, e.val = some v →
          v = f (ref f prog rf0 (c + j) e.ins.src1) (ref f prog rf0 (c + j) e.ins.src2)
    `src_ok`, j + 1: `have hget := List.getElem?_eq_getElem (show j < s.rob.length by omega)`,
    `obtain ⟨hins, hval⟩ := hrob j _ hget`,
    `rw [List.take_add_one, hget, Option.toList_some, src_concat] at hv`,
    `rw [← Nat.add_assoc, ref_succ f prog rf0 _ _ hins]`, `unfold exec`, `split at hv`.
    `inv_step`, complete, j = k: `rw [← hsrc _ k (by omega) a ha, ← hsrc _ k (by omega) b hb]`.
    commit: `rw [h] at hlen hrf hrob`, `obtain ⟨hins, hval⟩ := hrob 0 e rfl`; part 2 is
    `rw [ref_succ f prog rf0 _ _ hins, hval v hv, hrf]; rfl`, and part 3 is
    `rw [Nat.add_assoc, Nat.add_comm 1 j]; exact hrob (j + 1) e' hj`.
-/
