/- E168 | FIFO's Belady anomaly | 2-3 min | decide, computable simulator, structural recursion, push Not, paging, mathlib
GOAL
  A fully associative cache holds at most `k` pages; a page is any type with decidable equality.
  FIFO keeps them in a queue `q`, oldest first. A request `x` is a hit if `x ∈ q` (the queue is
  unchanged: FIFO ignores hits) and a miss otherwise: `x` is appended, and when the queue already
  holds `k` pages the oldest one (`q.head`) is dropped first. That is `fifoStep k q x`.
  `fifoMisses k q σ` serves the request list `σ` head first from queue `q` and counts the misses
  (a miss costs 1, a hit 0). On Belady's sequence `σ₀ = [1,2,3,4,1,2,5,1,2,3,4,5]`, prove that
  FIFO with 3 frames misses 9 times and with 4 frames 10 times, and hence that FIFO's miss count is
  not monotone in the cache size: more frames can mean more misses (Belady's anomaly).

GUIDE
  Entries R1–R3: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/
import Mathlib

namespace E168

-- BEGIN SPEC
/-- One FIFO step on request `x`: hit → unchanged; miss → append `x`, dropping the oldest page
first when the queue already holds `k` pages. -/
def fifoStep {α : Type} [DecidableEq α] (k : ℕ) (q : List α) (x : α) : List α :=
  if x ∈ q then q else if q.length < k then q ++ [x] else q.tail ++ [x]

/-- Misses of FIFO with `k` frames on the request list `σ`, starting from the queue `q`. -/
def fifoMisses {α : Type} [DecidableEq α] (k : ℕ) : List α → List α → ℕ
  | _, [] => 0
  | q, x :: σ => (if x ∈ q then 0 else 1) + fifoMisses k (fifoStep k q x) σ

/-- Belady's request sequence `σ₀`. -/
def beladySeq : List ℕ := [1, 2, 3, 4, 1, 2, 5, 1, 2, 3, 4, 5]
-- END SPEC

/- SKELETON · fifo_belady_counts
  1. Both sides are concrete: `fifoMisses` is computable on a fixed list, so let Lean run
     the simulator on both conjuncts at once (look at the numbers first with R1)            R2
-/
-- BEGIN SPEC
theorem fifo_belady_counts :
    fifoMisses 3 [] beladySeq = 9 ∧ fifoMisses 4 [] beladySeq = 10 :=
-- END SPEC
  by
  decide

/- SKELETON · fifo_not_monotone
  1. Push the `¬` through `∀` and `≤`; the goal becomes
       ⊢ ∃ σ, fifoMisses 3 [] σ < fifoMisses 4 [] σ                                          R3
  2. Give the witness:                                                         refine ⟨_, ?_⟩
  3. The goal is now concrete: run the simulator                                             R2
-/
-- BEGIN SPEC
theorem fifo_not_monotone : ¬ ∀ σ : List ℕ, fifoMisses 4 [] σ ≤ fifoMisses 3 [] σ :=
-- END SPEC
  by
  -- WHY: `decide` cannot check a statement about every list; an `∃` needs only one witness.
  push Not
  refine ⟨beladySeq, ?_⟩
  decide

end E168

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Nothing here is symbolic: every number is fixed, so the statements can be computed. Try
    `#eval fifoMisses 3 [] beladySeq` to see the counts.
H2. `decide` evaluates a decidable statement about concrete values, a whole `∧` at once. It cannot
    decide `¬ ∀ σ : List ℕ, …` (infinitely many lists): turn that into an `∃` first.
H3. Counts: `decide`. Anomaly: `push Not`, then `refine ⟨beladySeq, ?_⟩`, then `decide`.
-/
