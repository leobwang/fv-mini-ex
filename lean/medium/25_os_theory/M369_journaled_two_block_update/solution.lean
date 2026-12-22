/- M369 | Write-ahead journaling makes a two-block update atomic | 10-15 min | operating systems, crash consistency, write-ahead journal, commit record, recovery, List.take, List.foldl, by_cases, interval_cases, List.take_of_length_le, omega, mathlib
GOAL
  A disk block is the unit that a disk writes in one piece. A file system wants to change two data blocks `d0`,
  `d1` to `a`, `b` together, but a crash (power loss) can fall between two writes, and only what is on the disk
  survives. A write-ahead journal first writes `a`, `b` to two log blocks `l0`, `l1`, then sets a flag `commit`,
  and only then touches the data. After a crash, `recover` copies the log to the data if the flag is set, and
  clears it. `ws.take k`, the first `k` elements of a list `ws` of writes, is what reached the disk before a crash.
  Prove: (1) in place, without a journal, some crash leaves a torn state `(a, d.d1)`, neither old nor new, if the
  flag is clear and `a`, `b` both differ from the old values; (2) with the journal, starting with the flag clear,
  for every `k` the data after recovery is all old if `k < 3` (the flag was not yet set) and all new otherwise;
  (3) for every disk and every `j`, a crash after `j` writes of `recover` does no harm if `recover` runs again.
  Modeled subset of ext3-style journaling: one update at a time, writes reach the disk in program order. Left
  out: reordering by the disk cache, half-written blocks, checksums, several transactions in one log.

GUIDE
  Entries R1–R13: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used. Replace the `sorry` after
  `-- END SPEC` by `by` and an indented block of tactics.
-/
import Mathlib.Data.Int.Notation
import Mathlib.Data.Nat.Notation
import Mathlib.Tactic.IntervalCases

namespace M369

-- BEGIN SPEC
/-- The disk: data blocks `d0`, `d1`, log blocks `l0`, `l1`, and the commit flag, a block of its own. -/
structure Disk where
  d0 : ℤ
  d1 : ℤ
  l0 : ℤ
  l1 : ℤ
  commit : Bool

/-- One block write: which block, and the new content. -/
inductive W
  | d0 (v : ℤ)
  | d1 (v : ℤ)
  | l0 (v : ℤ)
  | l1 (v : ℤ)
  | commit (c : Bool)

/-- The disk after one write. -/
def apply1 (d : Disk) (w : W) : Disk :=
  match w with
  | .d0 v => { d with d0 := v }
  | .d1 v => { d with d1 := v }
  | .l0 v => { d with l0 := v }
  | .l1 v => { d with l1 := v }
  | .commit c => { d with commit := c }

/-- The disk after all writes of the list `ws`, first to last. -/
def applyAll (d : Disk) (ws : List W) : Disk := ws.foldl apply1 d

/-- The update without a journal. -/
def inPlace (a b : ℤ) : List W := [.d0 a, .d1 b]

/-- The journaled update: log, commit, data, clear the flag. -/
def update (a b : ℤ) : List W := [.l0 a, .l1 b, .commit true, .d0 a, .d1 b, .commit false]

/-- The writes that recovery issues when it finds the disk `d`. -/
def replay (d : Disk) : List W :=
  if d.commit then [.d0 d.l0, .d1 d.l1, .commit false] else []

/-- The disk after a complete recovery. -/
def recover (d : Disk) : Disk := applyAll d (replay d)

/-- What a user of the file system sees: the two data blocks. -/
def data (d : Disk) : ℤ × ℤ := (d.d0, d.d1)
-- END SPEC

/- SKELETON · inPlace_tears
  1. On paper: after how many of the two writes must the crash come? Give that number as the witness `k`:
                                                                                   refine ⟨_, ?_⟩
  2. Compute both sides: the writes that arrived, the disk, its recovery, its data. `h` says that recovery
     has nothing to do:                                                            R1, R2, R3, R4, R5
     Checkpoint: `¬a = d.d0 ∧ ¬d.d1 = b`
  3. These are `ha` and `hb`, one of them turned around:                           R6
-/
-- BEGIN SPEC
theorem inPlace_tears (d : Disk) (a b : ℤ) (h : d.commit = false) (ha : a ≠ d.d0) (hb : b ≠ d.d1) :
    ∃ k, data (recover (applyAll d ((inPlace a b).take k))) = (a, d.d1) ∧
      (a, d.d1) ≠ data d ∧ (a, d.d1) ≠ (a, b) :=
-- END SPEC
  by
    -- WHY 1: the crash falls between the two writes.
    refine ⟨1, ?_⟩
    simp [inPlace, applyAll, apply1, recover, replay, data, h]
    exact ⟨ha, hb.symm⟩

/- SKELETON · update_atomic
  1. On paper: which write is number 3, and what does `recover` do before and after it?
  2. `take` can be computed only for a known number. Split: is `k ≤ 6`, or is it past the end?  R7
  3. Case `k ≤ 6`: one goal per crash point:                                       R8
     Checkpoint: seven goals. The one for 3 is
       `data (recover (applyAll d (List.take 3 (update a b)))) = if 3 < 3 then data d else (a, b)`
     Close all seven by the computation of inPlace_tears, with `update` for `inPlace`:   R9 with R1–R5
  4. Case `¬k ≤ 6`: nothing is cut off, so `take k` can go:                        R10
     The lemma needs `(update a b).length ≤ k`:                                    R11, R12
     Checkpoint: `data (recover (applyAll d (update a b))) = if k < 3 then data d else (a, b)`
     Here `k` is still a variable. Say which branch it takes, then compute once more:    R13 with R2–R5
-/
-- BEGIN SPEC
theorem update_atomic (d : Disk) (a b : ℤ) (h : d.commit = false) (k : ℕ) :
    data (recover (applyAll d ((update a b).take k))) = if k < 3 then data d else (a, b) :=
-- END SPEC
  by
    by_cases hk : k ≤ 6
    · interval_cases k <;> simp [update, applyAll, apply1, recover, replay, data, h]
    · rw [List.take_of_length_le (by simp [update]; omega)]
      have h3 : ¬k < 3 := by omega
      simp [update, applyAll, apply1, recover, replay, data, h3]

/- SKELETON · recover_restart
  1. Nothing is known about the flag of `d`, and `replay d` depends on it. Split on it, and keep the
     equation as `h`:                                                              R5
     Checkpoint: two goals, with `h : d.commit = false` and with `h : d.commit = true`.
  2. Flag clear: `replay d` is the empty list, on both sides. Compute:             R1, R2, R5
  3. Flag set: `replay d` is a list of known length. Proceed as in update_atomic. You choose the bound for
     `j`; the computation needs `replay` and `h` to see the list:                  R7, R8, R9, R10, R11, R12
-/
-- BEGIN SPEC
theorem recover_restart (d : Disk) (j : ℕ) :
    recover (applyAll d ((replay d).take j)) = recover d :=
-- END SPEC
  by
    -- WHY `h :`: `replay` reads the flag only after it is unfolded, so the split must leave an equation.
    cases h : d.commit
    · simp [replay, applyAll, h]
    · by_cases hj : j ≤ 3
      · interval_cases j <;> simp [replay, applyAll, apply1, recover, h]
      · rw [List.take_of_length_le (by simp [replay, h]; omega)]
        simp [replay, applyAll, apply1, recover, h]

end M369

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Every list here is short and known. Once the number in `take` is a numeral, `simp` with the names of the
    definitions computes the whole expression (R1–R5). So the work is to get from "every `k`" to finitely many
    numerals (R7, R8), plus one case in which `take` cuts nothing off (R10).
H2. `inPlace_tears`: crash after one write. `update_atomic`: `by_cases hk : k ≤ 6`, then `interval_cases k` and
    one `simp` for all goals (R9); in the other case `rw` with R10 first, and prove its length condition by R11
    and R12. `recover_restart`: `cases h : d.commit` first; then the same with the bound 3.
H3. The key line of `update_atomic`, for `¬k ≤ 6`: `rw [List.take_of_length_le (by simp [update]; omega)]`. The
    `simp` after it needs the fact `¬k < 3` (R13). In `recover_restart` the length is that of `replay d`, so the
    `simp` in the length condition needs `replay` and `h`.
-/
