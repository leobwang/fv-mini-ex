/- M209 | A reorder buffer commits in program order | 10-15 min | out-of-order execution, reorder buffer, inductive relation, Relation.ReflTransGen, induction, List.map, List.range, existential witness, mathlib
GOAL
  An out-of-order processor may finish instructions in any order, but its results must become final in
  program order. The reorder buffer (ROB) does this. It is a queue of the instructions that have been
  issued and are not final yet, the oldest at the head. In this model an instruction is only its tag: the
  `n`-th instruction issued (counted from 0) has tag `n`. An entry `(tag, done)` records whether the
  instruction has finished executing. Each step `RStep s s'` is atomic and does one of three things:
      issue      put the next instruction at the back of the queue, not done
      complete   mark any one waiting entry done, wherever it is in the queue
      commit     if the entry at the head is done, take it off and make it final
  Registers, values and branches are not modeled. `Relation.ReflTransGen RStep init s` says that zero or
  more steps lead from the empty start state `init` to `s`. Prove, for every such `s`:
  `committed ++ (tags in the ROB)` is `0, 1, …, issued - 1`; so `committed` is `0, 1, 2, …` without gaps.
  Also show a run in which instruction 1 is done while instruction 0 is not.
BANNED: bv_decide

GUIDE
  Entries R1–R20: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib.Logic.Relation

namespace M209

-- BEGIN SPEC
-- `issued`: how many instructions have been issued so far. `rob`: the buffer, a list of (tag, done),
-- oldest first. `committed`: the tags that have become final, in the order in which they did.
structure ROB where
  issued : Nat
  rob : List (Nat × Bool)
  committed : List Nat

def init : ROB := { issued := 0, rob := [], committed := [] }

-- Mark the entry `e` done if its tag is `t`; leave it alone otherwise.
def finish (t : Nat) (e : Nat × Bool) : Nat × Bool :=
  if e.1 = t then (e.1, true) else e

-- `RStep s s'`: one step leads from `s` to `s'`. A guard `h` says when the step is allowed.
inductive RStep (s : ROB) : ROB → Prop
  -- the next instruction gets the tag `s.issued` and enters at the back
  | issue : RStep s { s with issued := s.issued + 1, rob := s.rob ++ [(s.issued, false)] }
  -- some instruction `t` that is not done finishes; it need not be the oldest
  | complete (t : Nat) (h : (t, false) ∈ s.rob) : RStep s { s with rob := s.rob.map (finish t) }
  -- the oldest instruction leaves the buffer, but only when it is done
  | commit (t : Nat) (rest : List (Nat × Bool)) (h : s.rob = (t, true) :: rest) :
      RStep s { s with rob := rest, committed := s.committed ++ [t] }
-- END SPEC

/- SKELETON · rob_order
  1. Induct over the run. Zero steps: both sides are the empty list, by computation         R1, rfl
  2. One more step: one goal per rule of `RStep`. In each, evaluate the fields of the
     new state                                                                              R2, R3
     `b✝` is the state before the step, and `ih` is the statement for `b✝`.
  3. issue: split `map` over `++`, regroup so that the left side of `ih` appears, use it    R4 → R6, rw [ih]
     Checkpoint:
       ⊢ List.range b✝.issued ++ List.map Prod.fst [(b✝.issued, false)] = List.range (b✝.issued + 1)
     Evaluate the one-element `map`, and split the last number off the range                R5 → R7
  4. complete: marking an entry changes no tag. Prove that about the functions first:
       hf : Prod.fst ∘ finish t = Prod.fst         proof: R9 → R10 → R11, then rfl twice
     Join the two `map`s into one, use `hf`, and the goal is `ih`                           R8, rw [hf]
  5. commit: the guard `h` says what the buffer was. Use it in `ih`, not in the goal        R12
     Optional, only to read `ih` more easily: evaluate its `map` one step                   R5 at ih
     Checkpoint (with the optional step):
       ih : b✝.committed ++ (t, true).fst :: List.map Prod.fst rest = List.range b✝.issued
     Regroup the goal; then it is `ih` up to computation                                    R6
     Optional, only to make the goal look like `ih`: join `[t] ++ …`                        R13
-/
-- BEGIN SPEC
theorem rob_order {s : ROB} (hrun : Relation.ReflTransGen RStep init s) :
    s.committed ++ s.rob.map Prod.fst = List.range s.issued :=
-- END SPEC
  by
    induction hrun with
    | refl => rfl
    | tail _ hs ih =>
      cases hs with
      | issue =>
        dsimp only
        rw [List.map_append, ← List.append_assoc, ih]
        rw [List.map_cons, List.map_nil, List.range_succ]
      | complete t h =>
        dsimp only
        -- WHY: the entries are inside `map`, so state the fact about the functions, not about one entry.
        have hf : Prod.fst ∘ finish t = Prod.fst := by
          funext e
          rw [Function.comp_apply]
          unfold finish
          split
          · rfl
          · rfl
        rw [List.map_map, hf]
        exact ih
      | commit t rest h =>
        dsimp only
        -- `List.map_cons` and `List.singleton_append` are optional: they only make the states readable.
        rw [h, List.map_cons] at ih
        rw [List.append_assoc, List.singleton_append]
        exact ih

/- SKELETON · committed_in_order
  1. Get the equation for `s` from the first theorem:   have ho := rob_order hrun
  2. The library lemma about `range = xs ++ ys` exists only for `List.range'`, so
     change `List.range` into it, in `ho`                                                   R14 at ho
  3. Split `ho`: the first part of a range is itself a range, of some length `k`            R15
     Checkpoint:  h1 : s.committed = List.range' 0 k
  4. Rewrite the goal with `h1`, evaluate the length, and use R14 a second time             R16, R14
-/
-- BEGIN SPEC
theorem committed_in_order {s : ROB} (hrun : Relation.ReflTransGen RStep init s) :
    s.committed = List.range s.committed.length :=
-- END SPEC
  by
    have ho := rob_order hrun
    rw [List.range_eq_range'] at ho
    obtain ⟨k, hk, h1, h2⟩ := List.range'_eq_append_iff.mp ho.symm
    rw [h1, List.length_range', List.range_eq_range']

/- SKELETON · ooo_possible
  1. On paper: which steps lead to a buffer that holds `(0, false)` and `(1, true)`? Write down all
     three fields of the state after them.
  2. Give that state as the witness; `simp` proves the two memberships                      R17
     Checkpoint: one goal, `Relation.ReflTransGen RStep init { issued := …, … }`.
  3. Take the steps one at a time, and evaluate each new state so that you can read it      R18 with R19, R3
  4. Zero steps are left                                                                    R20
-/
-- BEGIN SPEC
theorem ooo_possible :
    ∃ s, Relation.ReflTransGen RStep init s ∧ (1, true) ∈ s.rob ∧ (0, false) ∈ s.rob :=
-- END SPEC
  by
    refine ⟨{ issued := 2, rob := [(0, false), (1, true)], committed := [] }, ?_, by simp, by simp⟩
    refine .head .issue ?_
    dsimp only [init]
    refine .head .issue ?_
    dsimp only
    refine .head (.complete 1 (by simp)) ?_
    dsimp only
    exact .refl

end M209

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The first statement is an invariant: it holds in `init`, and each of the three steps keeps it. So
    induct over the run and look at one step at a time. No step changes the order of the tags, and only
    `issue` adds one, at the back.
H2. `induction hrun with | refl => … | tail _ hs ih => …`, then `cases hs with …` (R1, R2). `issue` needs
    `List.map_append` and `← List.append_assoc` before `rw [ih]` (R4, R6), then `List.range_succ` (R7).
    `complete` needs `List.map_map` and the fact `Prod.fst ∘ finish t = Prod.fst` (R8–R11). `commit`
    needs `rw [h] at ih` (R12), then `List.append_assoc` (R6). The second theorem is
    `List.range'_eq_append_iff` (R15) applied to the first. The run for the third is: issue, issue, complete 1.
H3. rob_order, case `complete`: `have hf : Prod.fst ∘ finish t = Prod.fst`. To prove it, take one entry
    `e` and look at both branches of the `if` in `finish` (R9, R10, R11).
    committed_in_order: `obtain ⟨k, hk, h1, h2⟩ := List.range'_eq_append_iff.mp ho.symm` (R15), after
    R14 at `ho`.
    ooo_possible: nothing commits in this run, so the final state has `issued := 2` and
    `committed := []`. Its `rob` is oldest first.
-/
