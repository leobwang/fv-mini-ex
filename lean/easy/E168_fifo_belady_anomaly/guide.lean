/- Guide for E168 (FIFO's Belady anomaly).
Part R: one reference entry per tactic or library lemma the exercise needs, stated with typed
placeholders. Put the cursor before and after the step to see the proof state change in the infoview.
`P` stands for "the rest of your goal": the step changes only the part shown inside `P (…)`. A
hypothesis `h` in an entry is only there to finish the example; it shows what the goal became.
Part W: worked combinations on objects that are NOT the exercise's.
Assumed: Lean basics (E001–E033) and `push Not` (E041).
-/
import Mathlib

namespace E168Guide

/-! # Part R · Reference entries
`decide` cannot run on symbols, so R1 and R2 use a small simulator of their own: the misses of a
cache with unlimited room. Only the first request of each page misses (a compulsory miss). -/

/-- Misses of an unbounded cache: `seen` is what it holds, `σ` the requests still to serve. -/
def coldMisses : List ℕ → List ℕ → ℕ
  | _, [] => 0
  | seen, x :: σ => (if x ∈ seen then 0 else 1) + coldMisses (x :: seen) σ

/-! ## Running a simulator -/

/-! ### R1. `#eval e` · no proof state: prints the value of `e`
A command, not a tactic: write it between declarations and read the result in the infoview. -/
#eval coldMisses [] [1, 2, 1, 3, 2]

/-! ### R2. `decide` · goal list: a statement about concrete values → no goals
It evaluates the statement to `true` (here both conjuncts at once) and fails if it is `false`. -/
example : coldMisses [] [1, 2, 1, 3, 2] = 3 ∧ coldMisses [] [4, 4, 4] = 1 := by
  decide

/-! ## Negations → witnesses -/

/-! ### R3. `push Not` · goal: `¬ ∀ x, f x ≤ g x` → `∃ x, g x < f x`
It moves `¬` inward: `¬ ∀` becomes `∃ ¬`, and `¬ (a ≤ b)` becomes `b < a`. -/
example {α : Type} (f g : α → ℕ) (h : ∃ x, g x < f x) : ¬ ∀ x, f x ≤ g x := by
  push Not
  exact h

/-! # Part W · Worked combinations (not the exercise's objects) -/

/-! ### W1. "The unbounded cache does not always miss at most twice": R3, a witness, then R2 -/
example : ¬ ∀ σ : List ℕ, coldMisses [] σ ≤ 2 := by
  push Not
  refine ⟨[1, 2, 3], ?_⟩
  decide

/-! ### W2. The contrast: LRU on the same twelve requests has no anomaly
LRU keeps its pages most recent first: a request moves to the front, and only the first `k`
are kept. With 3 frames it misses 10 times, with 4 frames 8 times. -/

/-- One LRU step: `x` to the front, then keep the `k` most recent pages. -/
def lruStep {β : Type} [DecidableEq β] (k : ℕ) (c : List β) (x : β) : List β :=
  (x :: c.erase x).take k

/-- Misses of LRU with `k` frames on `σ`, starting from the recency list `c`. -/
def lruMisses {β : Type} [DecidableEq β] (k : ℕ) : List β → List β → ℕ
  | _, [] => 0
  | c, x :: σ => (if x ∈ c then 0 else 1) + lruMisses k (lruStep k c x) σ

example : lruMisses 3 [] [1, 2, 3, 4, 1, 2, 5, 1, 2, 3, 4, 5] = 10 ∧
    lruMisses 4 [] [1, 2, 3, 4, 1, 2, 5, 1, 2, 3, 4, 5] = 8 := by
  decide

end E168Guide
