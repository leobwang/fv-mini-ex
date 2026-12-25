/- H214 | Copy-on-write fork refines eager copying | 1-1.5 h | operating systems, virtual memory, copy-on-write, refinement, abstraction function, invariant, structure, Function.update, decidable exists, split_ifs, list induction, generalizing, milestones, mathlib [R57]
GOAL
  A process sees its memory as pages: `m p v : ℤ` is the content of page `v` of process `p`, here one integer. A
  fork gives a child process `q` the memory of its parent `p`. In the abstract model it copies every page
  (`astep`). A real kernel avoids that. Its data lie in frames, numbered blocks `frames : ℕ → ℤ`, and the page
  table `pt : P → Pg → ℕ` says which frame holds which page. (`P` is the type of processes, `Pg` the type of page
  numbers; both are finite.) A fork copies only the page table, so parent and child share frames. A frame is
  shared when two or more pages are mapped to it. The first write to a page in a shared frame puts the page into
  a new frame; this is copy-on-write. `view c` is the memory that the processes see in the kernel state `c`.
  Prove for every state that the kernel reaches from `init`:
  1. `view_crun`: the processes see exactly the abstract memory (refinement).
  2. `view_cwrite_other`: a write by `p` does not change what another process `q` sees.
  3. `fresh_second_cwrite`: a second write to the same page, directly after the first, takes no new frame.
  Model: each operation is atomic, and `q` may be any process: a fork overwrites its memory. A write asks the
  page tables whether a frame is shared; real kernels keep a reference count per frame. Left out: freeing
  frames, page faults and permission bits, running out of memory, offsets inside a page (so a write replaces
  the whole page, and the new frame needs no copy of the old content).

GUIDE
  Entries R1–R17: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each hole below has a SKELETON: the order in which those entries are used.
  To start on a theorem that ends in `:=`, replace its `sorry` by `by` and an indented tactic block.
-/
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Int.Notation
import Mathlib.Data.Nat.Notation
import Mathlib.Logic.Function.Basic

namespace H214

-- BEGIN SPEC
variable {P Pg : Type} [Fintype P] [Fintype Pg] [DecidableEq P] [DecidableEq Pg]

/-- An operation: process `p` writes `x` to its page `v`, or `p` forks and `q` is the child. -/
inductive Op (P Pg : Type)
  | write (p : P) (v : Pg) (x : ℤ)
  | fork (p q : P)

/-- One operation on the abstract memory `m`, where every process owns its pages. A fork copies them all. -/
def astep (m : P → Pg → ℤ) : Op P Pg → P → Pg → ℤ
  | .write p v x => Function.update m p (Function.update (m p) v x)
  | .fork p q => Function.update m q (m p)

/-- The abstract memory after a list of operations, first one first. -/
def arun (m : P → Pg → ℤ) : List (Op P Pg) → P → Pg → ℤ
  | [] => m
  | op :: ops => arun (astep m op) ops

/-- The kernel's state: one page table per process, the frames, and the next frame to hand out. -/
structure St (P Pg : Type) where
  pt : P → Pg → ℕ
  frames : ℕ → ℤ
  fresh : ℕ

/-- At the start every page of every process is mapped to frame 0, which holds 0. -/
def init : St P Pg := ⟨fun _ _ => 0, fun _ => 0, 1⟩

/-- A write. If another page is mapped to the same frame, `x` goes to a new frame, and only page `v` of `p`
is mapped to it. Otherwise `x` goes to the old frame. -/
def cwrite (c : St P Pg) (p : P) (v : Pg) (x : ℤ) : St P Pg :=
  if ∃ q w, ¬(q = p ∧ w = v) ∧ c.pt q w = c.pt p v then
    ⟨Function.update c.pt p (Function.update (c.pt p) v c.fresh), Function.update c.frames c.fresh x, c.fresh + 1⟩
  else { c with frames := Function.update c.frames (c.pt p v) x }

/-- A fork: the child `q` gets a copy of the page table of `p`. No frame is copied. -/
def cfork (c : St P Pg) (p q : P) : St P Pg := { c with pt := Function.update c.pt q (c.pt p) }

/-- One operation of the kernel. -/
def cstep (c : St P Pg) : Op P Pg → St P Pg
  | .write p v x => cwrite c p v x
  | .fork p q => cfork c p q

/-- The state after a list of operations, first one first. -/
def crun (c : St P Pg) : List (Op P Pg) → St P Pg
  | [] => c
  | op :: ops => crun (cstep c op) ops

/-- The abstraction function: what process `p` reads in its page `v`. -/
def view (c : St P Pg) : P → Pg → ℤ := fun p v => c.frames (c.pt p v)
-- END SPEC

/- SKELETON · Inv   (milestone 1: the invariant, a property of every reachable state)
  One clause about `c.pt` and `c.fresh` is enough. Its role: a write may put data into frame `c.fresh` without
  damage to any page. Test your clause on three questions before you go on:
    - does it hold in `init`?
    - does it say that no page is mapped to `c.fresh`?
    - does it still hold after a copying write, where `c.fresh` grows by 1? The next frame must be unused too.
-/
-- MILESTONE (optional: change or delete; view_cwrite, inv_cstep and crun_of_inv use Inv)
def Inv (c : St P Pg) : Prop :=
  -- WHY `<`, not `≠`: from "no page is mapped to fresh" nothing follows about frame `fresh + 1`.
  ∀ p v, c.pt p v < c.fresh

/- SKELETON · update_page   (milestone 2: read a table after page `v` of row `p` was changed)
  1. Is it the changed row, `q = p`? If so, replace `p` by `q`:                     R1, R2
  2. Yes: the outer update gives the new row; the inner one becomes an `if`:        R3, R4
     Checkpoint: `(if w = v then x else f q w) = if True ∧ w = v then x else f q w`
     The condition on the right simplifies:                                         `simp only [true_and]`
  3. No: the outer update is skipped, and the `if` on the right is false:           R3, R5
-/
-- MILESTONE (optional: change or delete)
theorem update_page {A B C : Type} [DecidableEq A] [DecidableEq B] (f : A → B → C) (p q : A) (v w : B)
    (x : C) : Function.update f p (Function.update (f p) v x) q w = if q = p ∧ w = v then x else f q w := by
  by_cases hq : q = p
  · subst hq
    rw [Function.update_self]
    simp only [Function.update_apply]
    simp only [true_and]
  · rw [Function.update_of_ne hq, if_neg (fun h => hq h.1)]

/- SKELETON · view_cwrite   (milestone 3: one write, seen through `view`)
  1. Compare at one page `w` of one process `q`; the right side is milestone 2:     R6
  2. Unfold `cwrite` and `view`. Split both `if`s, with the names `h hqw hqw`:      R7, R8
     Checkpoint: four goals. Each has `h : ∃ q w, …` (the frame is shared) or `h : ¬∃ q w, …`, and
     `hqw : q = p ∧ w = v` or `hqw : ¬(q = p ∧ w = v)`.
  3. Shared, the written page. Clean up, then read the table, then the frame:       R9, milestone 2, R5, R3
     Checkpoint, after R9:
       `Function.update c.frames c.fresh x (Function.update c.pt p (Function.update (c.pt p) v c.fresh) q w) = x`
  4. Shared, another page: it keeps its old frame, and that is not `c.fresh`.
     This is what `hc` is for:                                                      as step 3, and R10
  5. Not shared, the written page:                                                  R11, R9, R3
  6. Not shared, another page: it is in another frame, or `h` would be false:       R12, R9, R3
-/
-- MILESTONE (optional: change or delete)
theorem view_cwrite (c : St P Pg) (hc : Inv c) (p : P) (v : Pg) (x : ℤ) :
    view (cwrite c p v x) = Function.update (view c) p (Function.update (view c p) v x) := by
  funext q w
  rw [update_page]
  unfold cwrite view
  split_ifs with h hqw hqw
  · dsimp only
    rw [update_page, if_pos hqw, Function.update_self]
  · dsimp only
    rw [update_page, if_neg hqw, Function.update_of_ne (Nat.ne_of_lt (hc q w))]
  · obtain ⟨rfl, rfl⟩ := hqw
    dsimp only
    rw [Function.update_self]
  · have hne : c.pt q w ≠ c.pt p v := fun e => h ⟨q, w, hqw, e⟩
    dsimp only
    rw [Function.update_of_ne hne]

/- SKELETON · inv_cstep   (milestone 4: one operation keeps the invariant)
  1. Take one page of one process, if your `Inv` starts with `∀`. Which operation?  `intro`, R13
  2. Write: unfold, and split on "shared":                                          R4, R8
       shared: put `hc` at this page into the context, for `omega`; milestone 2
       gives the new table entry; one goal per branch                               R4, R8, R14
       not shared: neither the table nor `fresh` changed                            `hc`
  3. Fork: the row of `q` is now the row of `p`; one goal per branch:               R4, R8, `hc`
-/
-- MILESTONE (optional: change or delete)
theorem inv_cstep (c : St P Pg) (hc : Inv c) (op : Op P Pg) : Inv (cstep c op) := by
  intro r w
  cases op with
  | write p v x =>
    simp only [cstep, cwrite]
    split_ifs with h
    · have hr := hc r w
      simp only [update_page]
      split_ifs <;> omega
    · exact hc r w
  | fork p q =>
    simp only [cstep, cfork, Function.update_apply]
    split_ifs
    · exact hc p w
    · exact hc r w

/- SKELETON · crun_of_inv   (milestone 5: a whole run, from any state with the invariant)
  1. Induction on `ops`. After the first operation the state is no longer `c`:      R15
  2. No operation: both parts hold already:                                         `rfl`, `hc`
  3. `op :: ops`: first the fact about one operation (name it `hs`)
       hs : view (cstep c op) = astep (view c) op
     write: milestone 3. fork: at one page, unfold, one goal per branch:            R13, R6, R4, R8
     In both goals the sides are equal by the definition of `view`:                 `rfl`
  4. Unfold one step of both runs, and write the abstract state as a `view`:        R4, `rw [← hs]`
     Checkpoint:
       `view (crun (cstep c op) ops) = arun (view (cstep c op)) ops ∧ Inv (crun (cstep c op) ops)`
  5. This is `ih` at the state `cstep c op`, which has the invariant (milestone 4): R15
-/
-- MILESTONE (optional: change or delete)
theorem crun_of_inv (ops : List (Op P Pg)) (c : St P Pg) (hc : Inv c) :
    view (crun c ops) = arun (view c) ops ∧ Inv (crun c ops) := by
  induction ops generalizing c with
  | nil => exact ⟨rfl, hc⟩
  | cons op ops ih =>
    have hs : view (cstep c op) = astep (view c) op := by
      cases op with
      | write p v x => exact view_cwrite c hc p v x
      | fork p q =>
        funext r w
        simp only [cstep, cfork, astep, view, Function.update_apply]
        split_ifs <;> rfl
    simp only [crun, arun]
    rw [← hs]
    exact ih (cstep c op) (inv_cstep c hc op)

/- SKELETON · view_crun
  1. The invariant holds at the start. Name this `h0 : Inv (init : St P Pg)`:       `simp [Inv, init]`
  2. The first part of milestone 5, from `init`: `view init` is `fun _ _ => 0` by definition.
-/
-- BEGIN SPEC
/-- Refinement: after any operations, the processes see the abstract memory. It starts with 0 in every page. -/
theorem view_crun (ops : List (Op P Pg)) :
    view (crun (init : St P Pg) ops) = arun (fun _ _ => 0) ops :=
-- END SPEC
  by
    have h0 : Inv (init : St P Pg) := by simp [Inv, init]
    exact (crun_of_inv ops init h0).1

/- SKELETON · view_cwrite_other
  1. The invariant holds in the state `crun init ops` (name it `hc`):               `h0`, milestone 5
  2. The write as an update of the view:                                            milestone 3
     Checkpoint:
       `Function.update (view (crun init ops)) p (Function.update (view (crun init ops) p) v x) q =
          view (crun init ops) q`
  3. The update is at `p`, the read at `q`:                                         R3
-/
-- BEGIN SPEC
/-- Isolation: a write by `p` changes nothing in the memory of another process `q`. -/
theorem view_cwrite_other (ops : List (Op P Pg)) (p q : P) (h : q ≠ p) (v : Pg) (x : ℤ) :
    view (cwrite (crun init ops) p v x) q = view (crun init ops) q :=
-- END SPEC
  by
    have h0 : Inv (init : St P Pg) := by simp [Inv, init]
    have hc := (crun_of_inv ops init h0).2
    rw [view_cwrite _ hc, Function.update_of_ne h]

/- SKELETON · fresh_second_cwrite
  1. `hc` as in view_cwrite_other. The operations do not matter any more:           R16
     Checkpoint: `hc : Inv c`, and the goal
       `(cwrite (cwrite c p v x) p v y).fresh = (cwrite c p v x).fresh`
  2. The main fact, `hp`: after the first write, no other page is mapped to the frame of page `v` of `p`.
     State it as `¬∃ q w, …`, word for word the condition in `cwrite`, for the state `cwrite c p v x`.
     Take such a page and get a contradiction. In the equation `e` of the two frames, unfold the first
     write and split:                                                               R17, R7, R8
       it copied: read both table entries. An old page would be in the new frame    R9, milestone 2, R5, R10
       it did not copy: then the page was shared before                             R12
  3. Unfold only the second write. By `hp` it takes the `else` branch:              R7, R5
-/
-- BEGIN SPEC
/-- No needless copy: a second write to the same page, directly after the first, takes no new frame. (If `p` forks
in between, the page is shared again, and the second write copies it again.) -/
theorem fresh_second_cwrite (ops : List (Op P Pg)) (p : P) (v : Pg) (x y : ℤ) :
    (cwrite (cwrite (crun init ops) p v x) p v y).fresh = (cwrite (crun init ops) p v x).fresh :=
-- END SPEC
  by
    have h0 : Inv (init : St P Pg) := by simp [Inv, init]
    have hc := (crun_of_inv ops init h0).2
    generalize crun init ops = c at hc ⊢
    have hp : ¬∃ q w, ¬(q = p ∧ w = v) ∧ (cwrite c p v x).pt q w = (cwrite c p v x).pt p v := by
      rintro ⟨q, w, hqw, e⟩
      unfold cwrite at e
      split_ifs at e with h
      · dsimp only at e
        rw [update_page, update_page, if_neg hqw, if_pos ⟨rfl, rfl⟩] at e
        exact Nat.ne_of_lt (hc q w) e
      · exact h ⟨q, w, hqw, e⟩
    rw [cwrite, if_neg hp]

/-- A run with 2 processes of 2 pages. Process 0 writes 7 to its page 0 and forks process 1, which then writes 8 to
that page. Each sees its own value, and 2 new frames were used (`fresh` started at 1). -/
example :
    let c := crun (init : St (Fin 2) (Fin 2)) [.write 0 0 7, .fork 0 1, .write 1 0 8]
    view c 0 0 = 7 ∧ view c 1 0 = 8 ∧ c.fresh = 3 := by decide

end H214

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Draw `init`, one write, a fork and one more write as arrows from pages to frames. A frame that is written must
    have no arrow into it from another page. In the shared case that is a fact about `c.fresh`; in the other case
    it is the `else` condition itself. The first fact is your invariant.
H2. `Inv`: every frame number in a page table is below `fresh`. In `view_cwrite`, `split_ifs` (R8) gives four
    goals; the two about another page use `hc` with R10, and `h` with R12. `view_crun` starts from `init`, but
    the induction must start from any state with `Inv` (R15). In `fresh_second_cwrite`, `hp` is a proof by
    contradiction (R17) with the same two cases.
H3. `Inv c` is `∀ p v, c.pt p v < c.fresh`. In `view_cwrite`, for another page: if shared,
    `rw [update_page, if_neg hqw, Function.update_of_ne (Nat.ne_of_lt (hc q w))]`; if not, first
    `have hne : c.pt q w ≠ c.pt p v := fun e => h ⟨q, w, hqw, e⟩`, then `dsimp only` and
    `rw [Function.update_of_ne hne]`. The last theorem ends with
    `rw [cwrite, if_neg hp]`, where
    `hp : ¬∃ q w, ¬(q = p ∧ w = v) ∧ (cwrite c p v x).pt q w = (cwrite c p v x).pt p v`.
-/
