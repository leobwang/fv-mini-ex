/- M365 | A seqlock reader never accepts a torn snapshot | 20 min | operating systems, concurrency, seqlock, optimistic read, inductive step relation, Relation.ReflTransGen, inductive invariant, induction over a run, counterexample trace, parity, grind, omega, mathlib [R58]
GOAL
  Two shared words `x` and `y` belong together. A reader that copies them one after the other while a writer
  changes them can get a torn snapshot: one word old, the other new. A seqlock prevents this without making
  the writer wait. The writer adds 1 to a counter `seq` before it changes the words and again after, so `seq` is
  odd during a change. The reader notes `seq`, copies both words, looks at `seq` again, and accepts its copy only
  if `seq` has not moved and is even. Otherwise it starts over.
  Version `n` of the data is the pair `(a + n, a + n)`; it is published when `seq` reaches `2 * n`. Prove that
  every accepted copy is a published version. Then show that a reader that skips the parity check can accept a
  torn copy.
  Modeled subset of the Linux seqlock: one writer, one reader, two data words. One step is one access to one
  shared variable, and the steps of the two threads interleave in any order. Left out: memory reordering and
  barriers, several writers and the lock between them, counter overflow.
  One difference: a Linux reader waits at its first look until `seq` is even, so its last check only compares. Here
  the first look takes any value, and the last check tests the parity. The buggy reader does neither.

GUIDE
  Entries R1–R13: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each hole below has a SKELETON: the order in which those entries are used. Replace the `sorry` after
  `-- END SPEC` by `by` and an indented block of tactics.
-/
import Mathlib.Data.Int.Notation
import Mathlib.Data.Nat.Notation
import Mathlib.Logic.Relation

namespace M365

-- BEGIN SPEC
/-- `seq`, `x`, `y` are shared. `wpc`, `rpc` (program counters) say how far the writer and the reader are.
`s1`, `rx`, `ry` are private to the reader: its copies of `seq`, `x`, `y`. -/
structure St where
  seq : ℕ
  x : ℤ
  y : ℤ
  wpc : ℕ
  rpc : ℕ
  s1 : ℕ
  rx : ℤ
  ry : ℤ

/-- At the start both words hold `a`: version 0 is published. -/
def init (a : ℤ) : St :=
  { seq := 0, x := a, y := a, wpc := 0, rpc := 0, s1 := 0, rx := 0, ry := 0 }

/-- The seqlock. The writer (`w…`) loops through `wpc` 0, 1, 2, 3. The reader (`r…`) goes through `rpc`
0, 1, 2, 3; its last look at `seq` leads to 4, accepted, or back to 0. -/
inductive Step (s : St) : St → Prop
  | wBegin (h : s.wpc = 0) : Step s { s with wpc := 1, seq := s.seq + 1 }
  | wX (h : s.wpc = 1) : Step s { s with wpc := 2, x := s.x + 1 }
  | wY (h : s.wpc = 2) : Step s { s with wpc := 3, y := s.y + 1 }
  | wEnd (h : s.wpc = 3) : Step s { s with wpc := 0, seq := s.seq + 1 }
  | rSeq (h : s.rpc = 0) : Step s { s with rpc := 1, s1 := s.seq }
  | rX (h : s.rpc = 1) : Step s { s with rpc := 2, rx := s.x }
  | rY (h : s.rpc = 2) : Step s { s with rpc := 3, ry := s.y }
  | rAccept (h : s.rpc = 3) (ok : s.seq = s.s1 ∧ s.s1 % 2 = 0) : Step s { s with rpc := 4 }
  | rRetry (h : s.rpc = 3) (no : ¬(s.seq = s.s1 ∧ s.s1 % 2 = 0)) : Step s { s with rpc := 0 }

/-- The buggy reader: the same steps, but `rAccept` and `rRetry` do not look at the parity of `s1`. -/
inductive BugStep (s : St) : St → Prop
  | wBegin (h : s.wpc = 0) : BugStep s { s with wpc := 1, seq := s.seq + 1 }
  | wX (h : s.wpc = 1) : BugStep s { s with wpc := 2, x := s.x + 1 }
  | wY (h : s.wpc = 2) : BugStep s { s with wpc := 3, y := s.y + 1 }
  | wEnd (h : s.wpc = 3) : BugStep s { s with wpc := 0, seq := s.seq + 1 }
  | rSeq (h : s.rpc = 0) : BugStep s { s with rpc := 1, s1 := s.seq }
  | rX (h : s.rpc = 1) : BugStep s { s with rpc := 2, rx := s.x }
  | rY (h : s.rpc = 2) : BugStep s { s with rpc := 3, ry := s.y }
  | rAccept (h : s.rpc = 3) (ok : s.seq = s.s1) : BugStep s { s with rpc := 4 }
  | rRetry (h : s.rpc = 3) (no : ¬s.seq = s.s1) : BugStep s { s with rpc := 0 }

/-- What the shared words hold in each phase of the writer. `s.seq / 2` rounds down: it is the number of
the last published version. -/
def WriterInv (a : ℤ) (s : St) : Prop :=
  s.wpc ≤ 3 ∧ (s.wpc = 0 ↔ s.seq % 2 = 0) ∧
  (s.wpc ≤ 1 → s.x = a + s.seq / 2) ∧ (2 ≤ s.wpc → s.x = a + s.seq / 2 + 1) ∧
  (s.wpc ≤ 2 → s.y = a + s.seq / 2) ∧ (3 ≤ s.wpc → s.y = a + s.seq / 2 + 1)

/-- The reader can accept (proved here), so `accepted_published` below is not about nothing. -/
theorem reader_can_accept (a : ℤ) : ∃ t, Relation.ReflTransGen Step (init a) t ∧ t.rpc = 4 :=
  ⟨{ init a with rpc := 4, rx := a, ry := a }, .head (.rSeq rfl) (.head (.rX rfl) (.head (.rY rfl)
    (.head (.rAccept rfl ⟨rfl, rfl⟩) .refl))), rfl⟩
-- END SPEC

/- SKELETON · writer_inv
  1. Induction over the run `hr`. Two goals: the start, and one more step `hs` after a run for
     which `ih` holds:                                                                 R1
       ⊢ WriterInv a (init a)
       hs : Step b✝ c✝, ih : WriterInv a b✝ ⊢ WriterInv a c✝
  2. The start: unfold both definitions and close:                                     R3
  3. The step: which of the nine actions was it?                                       R2
     Checkpoint: nine goals; in the first, `h✝ : b✝.wpc = 0` and `c✝` is written out.
  4. Close each of them from `ih`:                                                     R3
-/
-- BEGIN SPEC
theorem writer_inv {a : ℤ} {s : St} (hr : Relation.ReflTransGen Step (init a) s) : WriterInv a s :=
-- END SPEC
  by
    induction hr with
    | refl => grind [WriterInv, init]
    | tail _ hs ih => cases hs <;> grind [WriterInv]

/- SKELETON · ReaderInv   (milestone: YOU choose the invariant of the reader)
  "Accepted copies are published versions" speaks only about `rpc = 4`, so it says nothing about the copy while
  it is being made. Write a conjunction with four roles, in terms of `s.seq`, `s.s1`, `s.rpc`, `s.rx`, `s.ry`, `a`:
  1. how the noted value `s.s1` compares with `s.seq`, at all times;
  2. once `x` is copied: what `rx` is, PROVIDED the last check would still succeed if made right now;
  3. once `y` is copied: the same for `ry`;
  4. once the copy is accepted: what `rx` and `ry` are, whatever the writer has done since.
-/
-- MILESTONE (optional: change or delete; reader_inv uses ReaderInv)
def ReaderInv (a : ℤ) (s : St) : Prop :=
  -- WHY: `seq` can move only away from `s1`. Without this clause, `wEnd` could make them equal again.
  s.s1 ≤ s.seq ∧
  (2 ≤ s.rpc → s.s1 % 2 = 0 → s.seq = s.s1 → s.rx = a + s.s1 / 2) ∧
  (3 ≤ s.rpc → s.s1 % 2 = 0 → s.seq = s.s1 → s.ry = a + s.s1 / 2) ∧
  (s.rpc = 4 → s.rx = a + s.s1 / 2 ∧ s.ry = a + s.s1 / 2)

/- SKELETON · reader_inv   (milestone)
  1. Induction over the run, the start, and the case split, as in writer_inv:          R1, R3, R2
     Before the case split, get the writer's invariant for the state before the step:  R6
       hw : WriterInv a b✝
  2. Close each case with both definitions:                                            R3
     If cases stay open, `ReaderInv` is too weak (or wrong). See which actions are left: R5
     Unfold the definitions there to read what is missing:                             R4
-/
-- MILESTONE (optional: change or delete)
theorem reader_inv {a : ℤ} {s : St} (hr : Relation.ReflTransGen Step (init a) s) : ReaderInv a s := by
  induction hr with
  | refl => grind [ReaderInv, init]
  | tail hr hs ih =>
    have hw := writer_inv hr
    cases hs <;> grind [ReaderInv, WriterInv]

/- SKELETON · accepted_published
  1. Get `reader_inv` for this run and unfold it:                                      R6, R4
  2. Which version was accepted? Name `n` as a number computed from `s`:               R7
     Checkpoint: three goals, `2 * … ≤ s.seq`, `s.rx = a + …`, `s.ry = a + …`, with your number for `…`.
  3. Each is arithmetic:                                                               R8
-/
-- BEGIN SPEC
theorem accepted_published {a : ℤ} {s : St} (hr : Relation.ReflTransGen Step (init a) s) (h : s.rpc = 4) :
    ∃ n : ℕ, 2 * n ≤ s.seq ∧ s.rx = a + n ∧ s.ry = a + n :=
-- END SPEC
  by
    have hi := reader_inv hr
    simp only [ReaderInv] at hi
    refine ⟨s.s1 / 2, ?_, ?_, ?_⟩ <;> omega

/- SKELETON · bug_accepts_torn
  1. On paper: find an order of steps in which both looks at `seq` see the same ODD number, while only one of
     the two words has changed. Write down the last state, all eight fields.
  2. Give that state. Two goals stay, the run and `… ≠ …`:                             R9
  3. The run: one R10 per step, each with an action from R11; then R12.
     Name the state after every step (second form of R10). Otherwise each update is printed inside the next
     one, and after six steps the goal is over 700 lines long: do not try to read it.
     Checkpoint: before R12, the goal is `Relation.ReflTransGen BugStep _ _` with your last state twice.
  4. The two copies differ:                                                            R13, then R8
-/
-- BEGIN SPEC
theorem bug_accepts_torn (a : ℤ) :
    ∃ t, Relation.ReflTransGen BugStep (init a) t ∧ t.rpc = 4 ∧ t.rx ≠ t.ry :=
-- END SPEC
  by
    refine ⟨⟨1, a + 1, a, 2, 4, 1, a + 1, a⟩, ?_, rfl, ?_⟩
    · refine .head (b := ⟨1, a, a, 1, 0, 0, 0, 0⟩) (.wBegin rfl) ?_
      refine .head (b := ⟨1, a + 1, a, 2, 0, 0, 0, 0⟩) (.wX rfl) ?_
      refine .head (b := ⟨1, a + 1, a, 2, 1, 1, 0, 0⟩) (.rSeq rfl) ?_
      refine .head (b := ⟨1, a + 1, a, 2, 2, 1, a + 1, 0⟩) (.rX rfl) ?_
      refine .head (b := ⟨1, a + 1, a, 2, 3, 1, a + 1, a⟩) (.rY rfl) ?_
      refine .head (b := ⟨1, a + 1, a, 2, 4, 1, a + 1, a⟩) (.rAccept rfl rfl) ?_
      exact .refl
    · simp only [ne_eq]
      omega

end M365

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The reader's copy can be useless while it is being made, and that is fine: the last check throws it away.
    So `ReaderInv` should claim something about `rx` only under the condition "`s.s1` is even and
    `s.seq = s.s1`". For the bug, let the writer stop halfway and the reader run from start to end.
H2. `seq` never goes down, so `s.s1 ≤ s.seq` always holds. Without this clause the case `wEnd` stays open: `seq`
    could rise from `s1 - 1` back to `s1` (R5 shows it). While the check would succeed, the copy is version
    `s.s1 / 2`, which is also the witness `n` (R7). The bug: `wBegin`, `wX`, then the four reader steps (R10, R11).
H3. Clause 2 is `(2 ≤ s.rpc → s.s1 % 2 = 0 → s.seq = s.s1 → s.rx = a + s.s1 / 2)`; clause 3 has `3 ≤ s.rpc` and
    `ry`; clause 4 is `(s.rpc = 4 → s.rx = a + s.s1 / 2 ∧ s.ry = a + s.s1 / 2)`. The step case of
    `reader_inv`: `have hw := writer_inv hr`, then `cases hs <;> grind [ReaderInv, WriterInv]`. The last state of
    the bug: `⟨1, a + 1, a, 2, 4, 1, a + 1, a⟩`.
-/
