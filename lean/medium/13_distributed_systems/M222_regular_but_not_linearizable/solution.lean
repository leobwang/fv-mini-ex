/- M222 | A regular register history that is not linearizable | 15 min | distributed, linearizability, regular register, history, List.Perm, List.mem_permutations', List.Pairwise, fin_cases, rintro, simp, mathlib
GOAL
  A *register* holds one natural number, at first 0; clients write it (`wr v`) and read it (`rd v`: the
  read returned `v`). A *history* is a list of finished operations. Each is a record `r : Rec` with a
  distinct number `r.id`, the operation `r.op`, the time `r.inv` at which the client called it, and the
  time `r.res` at which the client got the answer. `precedes a b` says that `a` was answered before `b`
  was called; if neither precedes the other, the two *overlap*. Two promises a register can make:
    `Linearizable h`  all operations can be put in one order that keeps every `precedes` and in which
                      each read returns the last value written before it (`legal 0`: start at 0);
    `Regular h`       each read on its own returns the last value written before the read was called, or
                      the value of a write that overlaps it. Nothing relates two reads to each other.
  In `H` a write of 1 overlaps two reads, one after the other: the first returns 1 (new), the second 0
  (old). `K` is `H` with the two answers swapped. Prove:
  (1) `K` is linearizable;
  (2) `H` is regular but not linearizable.
  So "regular" is weaker: a client can see the new value and then the old one again. A replicated store
  whose reads ask one quorum and do not write the value back can do exactly this.

GUIDE
  Entries R1–R10: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace M222

-- BEGIN SPEC
-- An operation: a write of `v`, or a read that returned `v`.
inductive Op
  | wr (v : ℕ)
  | rd (v : ℕ)

-- One finished operation: its number, what it did, when it was called, when it was answered.
structure Rec where
  id : ℕ
  op : Op
  inv : ℕ
  res : ℕ

-- `a` was answered before `b` was called.
def precedes (a b : Rec) : Prop := a.res < b.inv

-- Run the operations one at a time on a register that holds `x`: does every read return the value
-- that the register holds at that moment?
def legal : ℕ → List Rec → Bool
  | _, [] => true
  | x, r :: rs =>
    match r.op with
    | .wr v => legal v rs
    | .rd v => v == x && legal x rs

-- Some order `σ` of the operations of `h` never puts `a` before `b` when `b` precedes `a`, and is
-- legal from the initial value 0. (`σ.Perm h`: `σ` is a reordering of `h`.)
def Linearizable (h : List Rec) : Prop :=
  ∃ σ : List Rec, σ.Perm h ∧ σ.Pairwise (fun a b => ¬ precedes b a) ∧ legal 0 σ = true

-- `r` is a write.
def IsWrite (r : Rec) : Prop := ∃ v, r.op = .wr v

-- For a history with one writer. Each read `r` that returned `v` either got `v` from a write `w` that
-- was not called after `r` was answered, with no write entirely between `w` and `r`; or it got the
-- initial value 0, and no write precedes `r`.
def Regular (h : List Rec) : Prop :=
  ∀ r ∈ h, ∀ v, r.op = .rd v →
    (∃ w ∈ h, w.op = .wr v ∧ ¬ precedes r w ∧
      ∀ w' ∈ h, IsWrite w' → ¬ (precedes w w' ∧ precedes w' r)) ∨
    (v = 0 ∧ ∀ w ∈ h, IsWrite w → ¬ precedes w r)

-- time       0   1   2   3   4       10
-- wr 1       |------------------------|
-- 1st read       |---|
-- 2nd read               |---|
-- `H`: the first read returns the new value 1, the second the old value 0.
def H : List Rec := [⟨0, .wr 1, 0, 10⟩, ⟨1, .rd 1, 1, 2⟩, ⟨2, .rd 0, 3, 4⟩]

-- `K`: the same three operations, but the first read returns 0 and the second 1.
def K : List Rec := [⟨0, .wr 1, 0, 10⟩, ⟨1, .rd 0, 1, 2⟩, ⟨2, .rd 1, 3, 4⟩]
-- END SPEC

/- SKELETON · swapped_linearizable
  1. On paper: in which order do the three operations of `K` make every read legal?
  2. Give that order as the witness `σ`, a list of three records copied from `K`              R1
     Checkpoint: three goals, about your list `σ`: `σ.Perm K`, then
     `List.Pairwise (fun a b => ¬precedes b a) σ`, then `legal 0 σ = true`.
  3. First goal: your list is `K` with its first two records exchanged                       R2
  4. Second goal: evaluate `Pairwise` and `precedes`                                         R3
  5. Third goal: run the register                                                            R4
-/
-- BEGIN SPEC
theorem swapped_linearizable : Linearizable K :=
-- END SPEC
  by
    refine ⟨[⟨1, .rd 0, 1, 2⟩, ⟨0, .wr 1, 0, 10⟩, ⟨2, .rd 1, 3, 4⟩], ?_, ?_, ?_⟩
    · exact List.Perm.swap _ _ _
    · simp [precedes]
    · simp [legal]

/- SKELETON · inversion_regular_not_linearizable
  1. Split the `∧`                                                                `refine ⟨?_, ?_⟩`
  2. `Regular H` is a finite check: every quantifier runs over the three records of `H`.
     Unfold every definition it uses, and simplify                                           R5, R6
  3. `¬Linearizable H`: assume an order `σ` with its three properties                        R7
     Checkpoint:
     hperm : σ.Perm H
     hord : List.Pairwise (fun a b => ¬precedes b a) σ
     hleg : legal 0 σ = true
     ⊢ False
  4. `σ` is one of finitely many lists: turn `hperm` into a membership, then split it         R8 → R9
     Checkpoint: six goals `⊢ False`, `case «0»` to `case «5»`, one per order of the three
     records. `hperm` is gone, and `hord` and `hleg` speak about a concrete list.
  5. In each of the six, `hord` or `hleg` is false: evaluate both                            R10
-/
-- BEGIN SPEC
theorem inversion_regular_not_linearizable : Regular H ∧ ¬ Linearizable H :=
-- END SPEC
  by
    refine ⟨?_, ?_⟩
    · simp [Regular, H, precedes, IsWrite]
    · rintro ⟨σ, hperm, hord, hleg⟩
      rw [← List.mem_permutations'] at hperm
      fin_cases hperm
      -- WHY: only `case «4»` (read 0, write 1, read 1) is legal, and there `hord` is false.
      all_goals simp [precedes, legal] at hord hleg

end M222

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. (1) A read of 0 must come before the write, and a read of 1 after it.
    (2) The same two rules leave one legal order of `H`, and it puts the second read before the first.
    But the first read was answered (time 2) before the second was called (time 3). In Lean you need
    not find this order yourself: three records have only six orders, so check them all.
H2. (1) `refine ⟨[…], ?_, ?_, ?_⟩` (R1), `List.Perm.swap` (R2), then `simp` with `precedes` (R3) and
    with `legal` (R4).
    (2) `simp` with the names `Regular`, `H`, `precedes`, `IsWrite` (R5, R6). Then `rintro` (R7),
    `List.mem_permutations'` from right to left (R8), `fin_cases` (R9), `simp … at hord hleg` (R10).
H3. (1) The witness is `[⟨1, .rd 0, 1, 2⟩, ⟨0, .wr 1, 0, 10⟩, ⟨2, .rd 1, 3, 4⟩]`, and
    `exact List.Perm.swap _ _ _` proves the first goal.
    (2) After `rintro ⟨σ, hperm, hord, hleg⟩`: `rw [← List.mem_permutations'] at hperm`,
    `fin_cases hperm`, and for all six goals `simp [precedes, legal] at hord hleg`.
-/
